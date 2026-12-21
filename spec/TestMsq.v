(* Tests calculés (vm_compute) de la file de Michael-Scott : exécutions explicites, puis exploration exhaustive des entrelacements
   bornés.  L'exploration vérifie, à chaque pas de chaque état atteignable, l'invariant (version calculable de [Inv]) et la
   correction du pas (point de linéarisation = pas de la file séquentielle ; autres pas : file fantôme, tête et chaîne inchangées). *)
From Stdlib Require Import List Arith Bool.
Import ListNotations.
From AizelinLockfree Require Import Msq.

Fixpoint exec (c : cfg) (s : list (tid * op)) : list lab * cfg :=
  match s with
  | [] => ([], c)
  | (t, i) :: r => match stepI c t i with
                   | Some (l, c') => let (ls, cf) := exec c' r in (l :: ls, cf)
                   | None => exec c r
                   end
  end.

Fixpoint lins (ls : list lab) : list (op * res) :=
  match ls with [] => [] | LLin _ o r :: t => (o, r) :: lins t | _ :: t => lins t end.

Definition nxtof (h : heap) (a : addr) : addr := match h a with Some (_, x) => x | None => 0 end.
Fixpoint nodes (h : heap) (a : addr) (fuel : nat) : list addr :=
  match fuel with
  | 0 => []
  | S f => if Nat.eqb a 0 then [] else a :: nodes h (nxtof h a) f
  end.

(* 1. séquentiel : enq 1, enq 2, deq, deq, deq (fil 0) *)
Definition run1 := exec init (repeat (0, Enq 1) 7 ++ repeat (0, Enq 2) 7 ++ repeat (0, Deq) 6 ++ repeat (0, Deq) 6 ++ repeat (0, Deq) 4).
Example t1 : lins (fst run1) = [(Enq 1, Ack); (Enq 2, Ack); (Deq, Val 1); (Deq, Val 2); (Deq, Empty)].
Proof. vm_compute. reflexivity. Qed.

(* 2. aide : le fil 0 enchaîne son nœud (CAS du suivant) puis s'arrête avant d'avancer la queue ; le fil 1 voit la queue en
   retard, l'aide, puis enchaîne le sien *)
Definition sch2 : list (tid * op) := repeat (0, Enq 10) 5 ++ repeat (1, Enq 20) 11 ++ repeat (0, Enq 10) 2.
Definition run2 := exec init sch2.
Example t2 : nodes (hp (snd run2)) 1 10 = ns (snd run2) /\ ab (snd run2) = [10; 20].
Proof. vm_compute. split; reflexivity. Qed.

(* 3. un CAS de tête échoue : les fils 0 et 1 défilent, le fil 0 gagne, le fil 1 retente et trouve la file vide *)
Definition sch3 : list (tid * op) :=
  repeat (2, Enq 5) 7 ++ repeat (0, Deq) 4 ++ repeat (1, Deq) 4 ++ repeat (0, Deq) 2 ++ repeat (1, Deq) 4.
Definition run3 := exec init sch3.
Example t3 : lins (fst run3) = [(Enq 5, Ack); (Deq, Val 5); (Deq, Empty)] /\ ab (snd run3) = [].
Proof. vm_compute. split; reflexivity. Qed.

(* ---------- Exploration exhaustive ---------- *)
Fixpoint list_eqb (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: r, y :: s => Nat.eqb x y && list_eqb r s | _, _ => false end.
Definition mem_nat (x : nat) (l : list nat) : bool := existsb (Nat.eqb x) l.
Fixpoint nodupb (l : list nat) : bool := match l with [] => true | x :: r => negb (mem_nat x r) && nodupb r end.
Definition valb (h : heap) (a : addr) : nat := match h a with Some (v, _) => v | None => 0 end.
Definition cell (h : heap) (a v x : nat) : bool := match h a with Some (v', x') => Nat.eqb v v' && Nat.eqb x x' | None => false end.
Definition hasv (h : heap) (a v : nat) : bool := match h a with Some (v', _) => Nat.eqb v v' | None => false end.
Definition hasn (h : heap) (a x : nat) : bool := match h a with Some (_, x') => Nat.eqb x x' | None => false end.

(* les nœuds après [x] dans [l] ; None si [x] n'y est pas *)
Fixpoint after (x : nat) (l : list nat) : option (list nat) :=
  match l with [] => None | a :: r => if Nat.eqb a x then Some r else after x r end.
Fixpoint upto (x : nat) (l : list nat) : list nat :=
  match l with [] => [] | a :: r => if Nat.eqb a x then [a] else a :: upto x r end.

Definition tinv_b (c : cfg) (s : tstate) : bool :=
  let h := hp c in
  match s with
  | Idle | Rt _ _ | Run (Enq _) EnAlloc | Run Deq DqH => true
  | Run (Enq v) (EnT n) => cell h n v 0 && negb (mem_nat n (ns c))
  | Run (Enq v) (EnN n u) | Run (Enq v) (EnC n u) => cell h n v 0 && negb (mem_nat n (ns c)) && mem_nat u (ns c)
  | Run (Enq v) (EnH n _ x) => cell h n v 0 && negb (mem_nat n (ns c)) && mem_nat x (ns c)
  | Sw (Enq _) n _ => mem_nat n (ns c)
  | Run Deq (DqN g) => mem_nat g (upto (hd c) (ns c))
  | Run Deq (DqV g x) => mem_nat g (upto (hd c) (ns c)) && negb (Nat.eqb x 0) && hasn h g x && (match h x with Some _ => true | None => false end)
  | Run Deq (DqC g x v) => mem_nat g (upto (hd c) (ns c)) && negb (Nat.eqb x 0) && hasn h g x && hasv h x v
  | _ => false
  end.

Definition privb (s : tstate) : option addr :=
  match s with
  | Run _ (EnT n) | Run _ (EnN n _) | Run _ (EnC n _) | Run _ (EnH n _ _) => Some n
  | _ => None
  end.

Fixpoint privs (c : cfg) (ts : list tid) : list nat :=
  match ts with [] => [] | t :: r => match privb (th c t) with Some n => n :: privs c r | None => privs c r end end.

Definition inv_b (nb : nat) (c : cfg) : bool :=
  let ts := seq 0 nb in
  list_eqb (nodes (hp c) 1 (nxt c)) (ns c) && nodupb (ns c)
  && (match after (hd c) (ns c) with Some post => list_eqb (ab c) (map (valb (hp c)) post) | None => false end)
  && mem_nat (tl c) (ns c)
  && (match hp c 0 with None => true | _ => false end)
  && forallb (fun d => match hp c (nxt c + d) with None => true | _ => false end) (seq 0 3)
  && (1 <=? nxt c)
  && forallb (fun t => tinv_b c (th c t)) ts
  && nodupb (privs c ts).

(* monotonie du tas sur les adresses allouées : valeurs figées, suivant non nul figé *)
Definition hmono_b (c c' : cfg) : bool :=
  forallb (fun a => match hp c a with
                    | None => true
                    | Some (v, y) => match hp c' a with
                                     | Some (v', y') => Nat.eqb v v' && (Nat.eqb y 0 || Nat.eqb y y')
                                     | None => false end
                    end) (seq 0 (nxt c)).

Definition check (nb : nat) (c : cfg) (l : lab) (c' : cfg) : bool :=
  inv_b nb c' && hmono_b c c' &&
  match l with
  | LLin _ o r => let (r', a') := qapply o (ab c) in res_eqb r r' && list_eqb a' (ab c')
  | _ => list_eqb (ab c') (ab c) && Nat.eqb (hd c') (hd c) && list_eqb (ns c') (ns c)
  end.

(* état exploré : configuration + scripts restant à appeler par fil *)
Record st := mkst { sc : cfg; scr : list (list op) }.

Fixpoint setn {A} (l : list A) (n : nat) (x : A) : list A :=
  match l, n with [], _ => [] | _ :: r, 0 => x :: r | y :: r, S m => y :: setn r m x end.

(* opération à appeler si le fil est au repos ; None : rien à faire *)
Definition mv (s : st) (t : tid) : option (op * list (list op)) :=
  match th (sc s) t with
  | Idle => match nth t (scr s) [] with i :: r => Some (i, setn (scr s) t r) | [] => None end
  | _ => Some (Deq, scr s)
  end.

(* None : un pas manque ou un contrôle échoue ; Some None : le fil n'a rien à faire *)
Definition succ (nb : nat) (s : st) (t : tid) : option (option st) :=
  match mv s t with
  | None => Some None
  | Some (i, sr) =>
      match stepI (sc s) t i with
      | Some (l, c') => if check nb (sc s) l c' then Some (Some (mkst c' sr)) else None
      | None => None
      end
  end.

Fixpoint succs (nb : nat) (s : st) (ts : list tid) : option (list st) :=
  match ts with
  | [] => Some []
  | t :: r => match succ nb s t, succs nb s r with
              | Some a, Some b => Some (match a with Some x => x :: b | None => b end)
              | _, _ => None
              end
  end.

(* clé d'un état : tout ce qui détermine le comportement futur *)
Definition enc_pc (p : pc) : list nat :=
  match p with
  | EnAlloc => [0] | EnT n => [1; n] | EnN n t => [2; n; t] | EnC n t => [3; n; t] | EnH n t x => [4; n; t; x]
  | DqH => [5] | DqN h => [6; h] | DqV h x => [7; h; x] | DqC h x v => [8; h; x; v]
  end.
Definition enc_op (o : op) : list nat := match o with Enq v => [0; v] | Deq => [1] end.
Definition enc_res (r : res) : list nat := match r with Ack => [0] | Val v => [1; v] | Empty => [2] end.
Definition enc_ts (s : tstate) : list nat :=
  match s with
  | Idle => [0] | Run o p => 1 :: enc_op o ++ enc_pc p | Sw o n t => 2 :: enc_op o ++ [n; t] | Rt o r => 3 :: enc_op o ++ enc_res r
  end.
Definition enc_cell (h : heap) (a : addr) : list nat := match h a with Some (v, x) => [v; x] | None => [0; 0] end.

Definition key (nb : nat) (s : st) : list nat :=
  let c := sc s in
  [hd c; tl c; nxt c] ++ flat_map (enc_cell (hp c)) (seq 1 (nxt c - 1)) ++ flat_map (fun t => enc_ts (th c t)) (seq 0 nb)
  ++ (length (ns c) :: ns c) ++ (length (ab c) :: ab c)
  ++ flat_map (fun l => length l :: flat_map enc_op l) (scr s).

(* ensemble des clés vues : arbre préfixe *)
Set Warnings "-register-all,-abstract-large-number".
Inductive trie := Node (here : bool) (kids : list (nat * trie)).
Definition empty : trie := Node false [].

Fixpoint kmem (x : nat) (l : list (nat * trie)) : option trie :=
  match l with [] => None | (y, t) :: r => if Nat.eqb x y then Some t else kmem x r end.
Fixpoint kset (x : nat) (t : trie) (l : list (nat * trie)) : list (nat * trie) :=
  match l with [] => [(x, t)] | (y, u) :: r => if Nat.eqb x y then (x, t) :: r else (y, u) :: kset x t r end.

Fixpoint tmem (T : trie) (k : list nat) : bool :=
  match T, k with
  | Node b _, [] => b
  | Node _ ks, x :: r => match kmem x ks with Some u => tmem u r | None => false end
  end.
Fixpoint tadd (T : trie) (k : list nat) : trie :=
  match T, k with
  | Node _ ks, [] => Node true ks
  | Node b ks, x :: r => Node b (kset x (tadd (match kmem x ks with Some u => u | None => empty end) r) ks)
  end.

Fixpoint ins (nb : nat) (l : list st) (T : trie) (next : list st) (cnt : nat) : trie * list st * nat :=
  match l with
  | [] => (T, next, cnt)
  | s' :: l' => if tmem T (key nb s') then ins nb l' T next cnt else ins nb l' (tadd T (key nb s')) (s' :: next) (S cnt)
  end.

Fixpoint expand (nb : nat) (front : list st) (T : trie) (next : list st) (cnt : nat) : option (trie * list st * nat) :=
  match front with
  | [] => Some (T, next, cnt)
  | s :: r =>
      match succs nb s (seq 0 nb) with
      | None => None
      | Some l => let '(T', next', cnt') := ins nb l T next cnt in expand nb r T' next' cnt'
      end
  end.

(* renvoie (nombre d'états atteignables, exploration terminée) *)
Fixpoint bfs (nb fuel : nat) (front : list st) (T : trie) (cnt : nat) : option (nat * bool) :=
  match fuel with
  | 0 => Some (cnt, match front with [] => true | _ => false end)
  | S f => match front with
           | [] => Some (cnt, true)
           | _ => match expand nb front T [] cnt with None => None | Some (T', next, cnt') => bfs nb f next T' cnt' end
           end
  end.

Definition explore (nb : nat) (scripts : list (list op)) : option (nat * bool) :=
  let s0 := mkst init scripts in
  if inv_b nb init then bfs nb 200 [s0] (tadd empty (key nb s0)) 1 else None.

(* e1 : deux enfileurs ; e2 : deux enfileurs et un défileur ; e3 : trois fils à deux opérations ; e4 : deux enfileurs et deux défileurs ;
   e5 : deux fils à trois opérations ; e6 : quatre fils.  Le nombre est celui des états distincts atteignables. *)
Example e1 : explore 2 [[Enq 1]; [Enq 2]] = Some (158, true).
Proof. vm_compute. reflexivity. Qed.
Example e2 : explore 3 [[Enq 1]; [Enq 2]; [Deq]] = Some (1286, true).
Proof. vm_compute. reflexivity. Qed.
Example e3 : explore 3 [[Enq 1; Enq 3]; [Enq 2; Deq]; [Deq; Deq]] = Some (25071, true).
Proof. vm_compute. reflexivity. Qed.
Example e4 : explore 4 [[Enq 1]; [Enq 2]; [Deq]; [Deq]] = Some (11310, true).
Proof. vm_compute. reflexivity. Qed.
Example e5 : explore 2 [[Enq 1; Enq 3; Deq]; [Enq 2; Deq; Deq]] = Some (2743, true).
Proof. vm_compute. reflexivity. Qed.
Example e6 : explore 3 [[Enq 1; Deq]; [Enq 2; Deq]; [Deq]] = Some (7418, true).
Proof. vm_compute. reflexivity. Qed.
