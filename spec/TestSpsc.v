(* Tests calculés (vm_compute) pour la file SPSC : exécutions explicites, puis exploration exhaustive de tous les
   entrelacements d'un producteur et d'un consommateur à scripts bornés.  L'exploration est une recherche en largeur
   avec ensemble d'états vus ; à chaque transition elle vérifie l'invariant en clair (compteurs, fenêtre de l'anneau
   égale à la file fantôme, états des fils) et que chaque point de linéarisation est un pas de la file séquentielle. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
From AizelinLockfree Require Import Spsc ProgressSpsc.

(* ---------- 1. exécutions explicites ---------- *)
Fixpoint exec (N : nat) (c : cfg) (s : list (role * nat)) : list lab * cfg :=
  match s with
  | [] => ([], c)
  | (t, i) :: r => match stepI N c t i with
                   | Some (l, c') => let (ls, cf) := exec N c' r in (l :: ls, cf)
                   | None => exec N c r
                   end
  end.

(* chaque opération prend au plus 6 pas ; les pas en trop sont ignorés (fil au repos sans appel : [stepI] refait un appel,
   on ne répète donc que le nombre de pas utile) *)
Definition sched (l : list (role * nat)) : list (role * nat) := flat_map (fun x => repeat x 6) l.

(* anneau de capacité 1 : le deuxième enfilage voit la file pleine *)
Definition run1 := exec 1 init (sched [(Producer, 1)] ++ [(Producer, 2); (Producer, 2); (Producer, 2); (Producer, 2); (Producer, 2)]
                                ++ sched [(Consumer, 0)] ++ sched [(Consumer, 0)]).
Example t1 : lins (fst run1) = [(Enq 1, Ack); (Enq 2, Full); (Deq, Val 1); (Deq, Empty)].
Proof. vm_compute. reflexivity. Qed.

(* anneau de capacité 2 : les indices dépassent N et la case [i mod N] est réutilisée ; ordre FIFO conservé *)
Definition run2 := exec 2 init
  (sched [(Producer, 1)] ++ sched [(Producer, 2)] ++ sched [(Consumer, 0)] ++ sched [(Producer, 3)]
   ++ sched [(Consumer, 0)] ++ sched [(Consumer, 0)] ++ sched [(Consumer, 0)]).
Example t2 : lins (fst run2) = [(Enq 1, Ack); (Enq 2, Ack); (Deq, Val 1); (Enq 3, Ack); (Deq, Val 2); (Deq, Val 3); (Deq, Empty)]
  /\ rd (snd run2) = 3 /\ wr (snd run2) = 3 /\ ab (snd run2) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* entrelacement : le consommateur lit [wr] pendant que le producteur est entre l'écriture de la case et la publication ;
   il voit la file vide (le défilage est linéarisé avant l'enfilage), puis l'enfilage aboutit *)
Definition sch3 : list (role * nat) :=
  [(Producer, 7); (Producer, 7); (Producer, 7); (Producer, 7);    (* appel, lecture de wr, lecture de rd, écriture de la case *)
   (Consumer, 0); (Consumer, 0); (Consumer, 0); (Consumer, 0);    (* appel, lecture de rd, lecture de wr : vide, retour *)
   (Producer, 7); (Producer, 7)].                                  (* publication, retour *)
Definition run3 := exec 2 init sch3.
Example t3 : lins (fst run3) = [(Deq, Empty); (Enq 7, Ack)] /\ ab (snd run3) = [7] /\ wr (snd run3) = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* les bornes de [ProgressSpsc] sont atteintes : un fil fait 5 pas, appel compris, sans retourner, et le 6e retourne.
   Ici le producteur s'est arrêté entre l'écriture de la case et la publication de son second enfilage *)
Example t4 :
  let (ls, c) := exec 2 init (sched [(Producer, 1)] ++ repeat (Producer, 2) 4 ++ repeat (Consumer, 0) 5) in
  th c Producer = Run (Enq 2) (EnP 1) /\ count_who Consumer ls = 5 /\ existsb (retof Consumer) ls = false
  /\ fst (exec 2 c [(Consumer, 0)]) = [LRet Consumer (Val 1)].
Proof. vm_compute. repeat split; reflexivity. Qed.
Example t5 :
  let (ls, c) := exec 2 init (repeat (Producer, 1) 5) in
  count_who Producer ls = 5 /\ existsb (retof Producer) ls = false
  /\ fst (exec 2 c [(Producer, 1)]) = [LRet Producer Ack].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* contre-épreuve de [capacity] : le même programme où le producteur enfile sans tester si la file est pleine *)
Definition stepI_nofull (N : nat) (c : cfg) (t : role) (i : nat) : option (lab * cfg) :=
  match th c t with
  | Run (Enq v) (EnH w) => Some (LTau t, setth c t (Run (Enq v) (EnW w)))
  | _ => stepI N c t i
  end.
Definition exec_nofull (N : nat) (c : cfg) (s : list (role * nat)) : cfg :=
  fold_left (fun c x => match stepI_nofull N c (fst x) (snd x) with Some (_, c') => c' | None => c end) s c.

(* anneau de capacité 1, deux enfilages sans défilage : la conclusion de [capacity] est fausse ([wr - rd = 2]) et la valeur 1
   est écrasée, alors que la file fantôme reste de longueur 1 *)
Example t_sans_test_plein :
  let c := exec_nofull 1 init (sched [(Producer, 1)] ++ sched [(Producer, 2)]) in
  rd c = 0 /\ wr c = 2 /\ buf c 0 = 2 /\ ab c = [1] /\ ~ (rd c <= wr c /\ wr c - rd c <= 1).
Proof. vm_compute. repeat split. intros [_ H]. lia. Qed.

(* ---------- 2. exploration exhaustive ---------- *)
Definition list_eqb (a b : list nat) : bool := if list_eq_dec Nat.eq_dec a b then true else false.

Definition window_ok (N : nat) (c : cfg) : bool :=
  forallb (fun i => match nth_error (ab c) i with Some x => Nat.eqb x (buf c ((rd c + i) mod N)) | None => false end)
          (seq 0 (length (ab c))).

Definition pok (N : nat) (c : cfg) (s : tstate) : bool :=
  match s with
  | Run (Enq _) EnT => true
  | Run (Enq _) (EnH w) => Nat.eqb w (wr c)
  | Run (Enq _) (EnW w) => Nat.eqb w (wr c) && (w - rd c <? N)
  | Run (Enq v) (EnP w) => Nat.eqb w (wr c) && (w - rd c <? N) && Nat.eqb (buf c (w mod N)) v
  | Run _ _ => false
  | _ => true
  end.

Definition cok (c : cfg) (s : tstate) : bool :=
  match s with
  | Run Deq DqH => true
  | Run Deq (DqT h) => Nat.eqb h (rd c)
  | Run Deq (DqB h) => Nat.eqb h (rd c) && (h <? wr c)
  | Run Deq (DqW h v) => Nat.eqb h (rd c) && (match ab c with x :: _ => Nat.eqb x v | [] => false end)
  | Run _ _ => false
  | _ => true
  end.

Definition inv_b (N : nat) (c : cfg) : bool :=
  (rd c <=? wr c) && Nat.eqb (length (ab c)) (wr c - rd c) && (wr c - rd c <=? N) && window_ok N c
  && pok N c (th c Producer) && cok c (th c Consumer).

(* un pas est correct : invariant conservé ; un point de linéarisation est un pas de la file séquentielle,
   tout autre pas laisse la file fantôme inchangée *)
Definition check (N : nat) (c : cfg) (l : lab) (c' : cfg) : bool :=
  inv_b N c' &&
  match l with
  | LLin _ o r => let (r', a') := qapply N o (ab c) in qres_eqb r r' && list_eqb a' (ab c')
  | _ => list_eqb (ab c') (ab c)
  end.

(* état exploré : configuration, valeurs restant à enfiler, nombre de défilages restant à appeler *)
Record st := mkst { sc : cfg; spv : list nat; sdq : nat }.

Definition mv (s : st) (t : role) : option (nat * list nat * nat) :=
  match th (sc s) t with
  | Idle => match t with
            | Producer => match spv s with i :: r => Some (i, r, sdq s) | [] => None end
            | Consumer => match sdq s with S k => Some (0, spv s, k) | 0 => None end
            end
  | _ => Some (0, spv s, sdq s)
  end.

(* None : un pas manque ou un contrôle échoue ; Some None : le fil n'a rien à faire *)
Definition succ (N : nat) (s : st) (t : role) : option (option st) :=
  match mv s t with
  | None => Some None
  | Some (i, pv, nd) =>
      match stepI N (sc s) t i with
      | Some (l, c') => if check N (sc s) l c' then Some (Some (mkst c' pv nd)) else None
      | None => None
      end
  end.

Definition succs (N : nat) (s : st) : option (list st) :=
  match succ N s Producer, succ N s Consumer with
  | Some a, Some b => Some (match a with Some x => [x] | None => [] end ++ match b with Some x => [x] | None => [] end)
  | _, _ => None
  end.

Definition enc_pc (p : pc) : list nat :=
  match p with
  | EnT => [0] | EnH w => [1; w] | EnW w => [2; w] | EnP w => [3; w]
  | DqH => [4] | DqT h => [5; h] | DqB h => [6; h] | DqW h v => [7; h; v]
  end.
Definition enc_op (o : qop) : list nat := match o with Enq v => [0; v] | Deq => [1] end.
Definition enc_res (r : qres) : list nat := match r with Ack => [0] | Full => [1] | Val v => [2; v] | Empty => [3] end.
Definition enc_ts (s : tstate) : list nat :=
  match s with Idle => [0] | Run o p => 1 :: enc_op o ++ enc_pc p | Rt o r => 2 :: enc_op o ++ enc_res r end.

Definition key (N : nat) (s : st) : list nat :=
  let c := sc s in
  [rd c; wr c] ++ map (buf c) (seq 0 N) ++ enc_ts (th c Producer) ++ enc_ts (th c Consumer)
  ++ (length (ab c) :: ab c) ++ (length (spv s) :: spv s) ++ [sdq s].

(* ensemble des clés vues : table de hachage à 127 seaux *)
Definition hash (k : list nat) : nat := fold_left (fun a x => (a * 31 + x) mod 127) k 0.
Definition table := list (list (list nat)).
Fixpoint modnth {A} (l : list A) (n : nat) (f : A -> A) : list A :=
  match l, n with [], _ => [] | x :: r, 0 => f x :: r | x :: r, S m => x :: modnth r m f end.
Definition mem (T : table) (k : list nat) : bool := existsb (list_eqb k) (nth (hash k) T []).
Definition add (T : table) (k : list nat) : table := modnth T (hash k) (fun b => k :: b).

Fixpoint expand (N : nat) (front : list st) (T : table) (next : list st) (cnt : nat) : option (table * list st * nat) :=
  match front with
  | [] => Some (T, next, cnt)
  | s :: r =>
      match succs N s with
      | None => None
      | Some l =>
          let fix ins (l : list st) (T : table) (next : list st) (cnt : nat) :=
              match l with
              | [] => (T, next, cnt)
              | s' :: l' => if mem T (key N s') then ins l' T next cnt else ins l' (add T (key N s')) (s' :: next) (S cnt)
              end in
          let '(T', next', cnt') := ins l T next cnt in expand N r T' next' cnt'
      end
  end.

(* renvoie (nombre d'états atteignables, exploration terminée) *)
Fixpoint bfs (N fuel : nat) (front : list st) (T : table) (cnt : nat) : option (nat * bool) :=
  match fuel with
  | 0 => Some (cnt, match front with [] => true | _ => false end)
  | S f => match front with
           | [] => Some (cnt, true)
           | _ => match expand N front T [] cnt with None => None | Some (T', next, cnt') => bfs N f next T' cnt' end
           end
  end.

Definition explore (N : nat) (pv : list nat) (nd : nat) : option (nat * bool) :=
  let s0 := mkst init pv nd in
  if inv_b N init then bfs N 100 [s0] (add (repeat [] 127) (key N s0)) 1 else None.

Example e1 : explore 1 [1; 2; 3] 3 = Some (643, true).
Proof. vm_compute. reflexivity. Qed.
Example e2 : explore 2 [1; 2; 3] 3 = Some (599, true).
Proof. vm_compute. reflexivity. Qed.
Example e3 : explore 3 [1; 2; 3; 4] 4 = Some (1305, true).
Proof. vm_compute. reflexivity. Qed.
