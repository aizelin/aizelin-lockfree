(* File de Michael-Scott sans verrou : modèle d'entrelacements à consistance séquentielle.
   Bibliothèque standard seule, aucun axiome.

   Modèle : mémoire partagée = tas de nœuds (valeur, suivant) + deux pointeurs [hd] (tête, nœud factice déjà consommé) et
   [tl] (queue, éventuellement en retard d'un nœud).  Un nœud est alloué une fois avec suivant nul ; son champ suivant passe
   une seule fois de 0 à une adresse (CAS de l'enfilage) ; sa valeur ne change jamais ; aucun nœud n'est libéré ni réutilisé
   (pas de problème ABA).  L'enfilage aide : un fil qui voit [tl] en retard le fait avancer (CAS sur [tl]) avant de réessayer.
   Le défilage ne touche pas à [tl] (la queue peut donc rester en arrière de la tête : sans libération, c'est sans danger).
   Fantômes : [ns] = liste des nœuds chaînés depuis le nœud factice initial, dans l'ordre ; [ab] = file abstraite.
   Points de linéarisation : enfilage = réussite du CAS sur le suivant du dernier nœud ; défilage vide = lecture d'un
   suivant nul ; défilage réussi = réussite du CAS sur [hd]. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

Definition tid := nat.
Definition addr := nat.   (* 0 = pointeur nul *)

Inductive op := Enq (v : nat) | Deq.
Inductive res := Ack | Val (v : nat) | Empty.

Definition qapply (o : op) (s : list nat) : res * list nat :=
  match o, s with
  | Enq v, _ => (Ack, s ++ [v])
  | Deq, [] => (Empty, [])
  | Deq, v :: r => (Val v, r)
  end.

Definition op_eqb (a b : op) : bool :=
  match a, b with Enq x, Enq y => Nat.eqb x y | Deq, Deq => true | _, _ => false end.
Definition res_eqb (a b : res) : bool :=
  match a, b with
  | Ack, Ack => true | Empty, Empty => true | Val x, Val y => Nat.eqb x y | _, _ => false end.
Lemma op_eqb_refl o : op_eqb o o = true.
Proof. destruct o; simpl; auto using Nat.eqb_refl. Qed.
Lemma res_eqb_refl r : res_eqb r r = true.
Proof. destruct r; simpl; auto using Nat.eqb_refl. Qed.

Fixpoint qrun (l : list (op * res)) (s : list nat) : option (list nat) :=
  match l with
  | [] => Some s
  | (o, r) :: t => let (r', s') := qapply o s in if res_eqb r r' then qrun t s' else None
  end.

(* ---------- Mémoire et programme ---------- *)
Definition heap := addr -> option (nat * addr).   (* adresse -> (valeur, suivant) *)
Definition upd {A} (f : nat -> A) (t : nat) (x : A) : nat -> A := fun u => if Nat.eqb t u then x else f u.
Definition hset (h : heap) (a : addr) (x : nat * addr) : heap := fun b => if Nat.eqb a b then Some x else h b.

Inductive pc :=
(* enfilage de v *)
| EnAlloc                          (* allouer le nœud (v, 0) *)
| EnT (n : addr)                   (* nœud n alloué : lire la queue *)
| EnN (n t : addr)                 (* queue lue t : lire le suivant de t *)
| EnC (n t : addr)                 (* suivant de t lu nul : CAS(suivant de t, 0, n) *)
| EnH (n t x : addr)               (* suivant de t lu x <> 0 : aider, CAS(queue, t, x), puis réessayer *)
(* défilage *)
| DqH                              (* lire la tête *)
| DqN (h : addr)                   (* tête lue h : lire le suivant de h ; nul => file vide *)
| DqV (h x : addr)                 (* suivant x <> 0 : lire la valeur de x *)
| DqC (h x : addr) (v : nat).      (* CAS(tête, h, x), renvoie v *)

Inductive tstate :=
| Idle
| Run (o : op) (p : pc)
| Sw (o : op) (n t : addr)         (* enfilage linéarisé (nœud n chaîné après t) : avancer la queue *)
| Rt (o : op) (r : res).           (* opération linéarisée, résultat à rendre *)

Record cfg := mk { hd : addr; tl : addr; hp : heap; nxt : addr; th : tid -> tstate;
                   ns : list addr (* fantôme *); ab : list nat (* fantôme *) }.

Definition init : cfg :=
  mk 1 1 (fun a => if Nat.eqb a 1 then Some (0, 0) else None) 2 (fun _ => Idle) [1] [].

Inductive lab :=
| LCall (t : tid) (o : op)
| LLin (t : tid) (o : op) (r : res)   (* point de linéarisation (fantôme) *)
| LRet (t : tid) (r : res)
| LTau (t : tid).

Definition setth (c : cfg) t s := mk (hd c) (tl c) (hp c) (nxt c) (upd (th c) t s) (ns c) (ab c).
Definition start (o : op) : pc := match o with Enq _ => EnAlloc | Deq => DqH end.

(* un pas du fil [t] ; [i] est l'opération appelée si le fil est au repos *)
Definition stepI (c : cfg) (t : tid) (i : op) : option (lab * cfg) :=
  match th c t with
  | Idle => Some (LCall t i, setth c t (Run i (start i)))
  | Run (Enq v) EnAlloc =>
      Some (LTau t, mk (hd c) (tl c) (hset (hp c) (nxt c) (v, 0)) (S (nxt c))
                       (upd (th c) t (Run (Enq v) (EnT (nxt c)))) (ns c) (ab c))
  | Run (Enq v) (EnT n) => Some (LTau t, setth c t (Run (Enq v) (EnN n (tl c))))
  | Run (Enq v) (EnN n u) =>
      match hp c u with
      | Some (_, x) => Some (LTau t, setth c t (Run (Enq v) (if Nat.eqb x 0 then EnC n u else EnH n u x)))
      | None => None
      end
  | Run (Enq v) (EnC n u) =>
      match hp c u with
      | Some (w, x) =>
          if Nat.eqb x 0
          then Some (LLin t (Enq v) Ack,
                     mk (hd c) (tl c) (hset (hp c) u (w, n)) (nxt c) (upd (th c) t (Sw (Enq v) n u)) (ns c ++ [n]) (ab c ++ [v]))
          else Some (LTau t, setth c t (Run (Enq v) (EnT n)))
      | None => None
      end
  | Run (Enq v) (EnH n u x) =>
      Some (LTau t, mk (hd c) (if Nat.eqb (tl c) u then x else tl c) (hp c) (nxt c)
                       (upd (th c) t (Run (Enq v) (EnT n))) (ns c) (ab c))
  | Sw o n u =>
      Some (LTau t, mk (hd c) (if Nat.eqb (tl c) u then n else tl c) (hp c) (nxt c)
                       (upd (th c) t (Rt o Ack)) (ns c) (ab c))
  | Run Deq DqH => Some (LTau t, setth c t (Run Deq (DqN (hd c))))
  | Run Deq (DqN h) =>
      match hp c h with
      | Some (_, x) =>
          if Nat.eqb x 0
          then Some (LLin t Deq Empty, mk (hd c) (tl c) (hp c) (nxt c) (upd (th c) t (Rt Deq Empty)) (ns c) (snd (qapply Deq (ab c))))
          else Some (LTau t, setth c t (Run Deq (DqV h x)))
      | None => None
      end
  | Run Deq (DqV h x) =>
      match hp c x with
      | Some (v, _) => Some (LTau t, setth c t (Run Deq (DqC h x v)))
      | None => None
      end
  | Run Deq (DqC h x v) =>
      if Nat.eqb (hd c) h
      then Some (LLin t Deq (Val v), mk x (tl c) (hp c) (nxt c) (upd (th c) t (Rt Deq (Val v))) (ns c) (snd (qapply Deq (ab c))))
      else Some (LTau t, setth c t (Run Deq DqH))
  | Rt _ r => Some (LRet t r, setth c t Idle)
  | Run _ _ => None
  end.

Definition step (c : cfg) (l : lab) (c' : cfg) : Prop := exists t i, stepI c t i = Some (l, c').

Inductive run : list lab -> cfg -> Prop :=
| run_init : run [] init
| run_step ls c l c' : run ls c -> step c l c' -> run (ls ++ [l]) c'.

(* ---------- Invariant (énoncé) ---------- *)
Definition val (h : heap) (a : addr) : nat := match h a with Some (v, _) => v | None => 0 end.

(* [Linked h l] : l est la chaîne des nœuds depuis le factice ; le dernier a un suivant nul *)
Fixpoint Linked (h : heap) (l : list addr) : Prop :=
  match l with
  | [] => False
  | [a] => exists v, h a = Some (v, 0)
  | a :: ((b :: _) as r) => (exists v, h a = Some (v, b)) /\ b <> 0 /\ Linked h r
  end.

(* évolution du tas : valeurs figées ; un suivant non nul ne change plus *)
Definition hmono (h h' : heap) : Prop :=
  forall a v y, h a = Some (v, y) -> exists y', h' a = Some (v, y') /\ (y <> 0 -> y' = y).

(* [Before c h] : h est la tête courante ou un nœud déjà dépassé par la tête *)
Definition Before (c : cfg) (h : addr) : Prop :=
  exists pre post, ns c = pre ++ hd c :: post /\ In h (pre ++ [hd c]).

(* nœud alloué mais pas encore chaîné d'un fil *)
Definition privn (s : tstate) : option addr :=
  match s with
  | Run _ (EnT n) | Run _ (EnN n _) | Run _ (EnC n _) | Run _ (EnH n _ _) => Some n
  | _ => None
  end.

Definition tinv (c : cfg) (s : tstate) : Prop :=
  match s with
  | Idle => True
  | Rt _ _ => True
  | Run (Enq v) EnAlloc => True
  | Run (Enq v) (EnT n) => hp c n = Some (v, 0) /\ ~ In n (ns c)
  | Run (Enq v) (EnN n u) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In u (ns c)
  | Run (Enq v) (EnC n u) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In u (ns c)
  | Run (Enq v) (EnH n u x) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In x (ns c)
  | Sw (Enq v) n u => In n (ns c)
  | Run Deq DqH => True
  | Run Deq (DqN h) => Before c h
  | Run Deq (DqV h x) => Before c h /\ x <> 0 /\ (exists w, hp c h = Some (w, x)) /\ (exists y, hp c x = Some (val (hp c) x, y))
  | Run Deq (DqC h x v) => Before c h /\ x <> 0 /\ (exists w, hp c h = Some (w, x)) /\ (exists y, hp c x = Some (v, y))
  | _ => False
  end.

Record Inv (c : cfg) : Prop := {
  i_ns : Linked (hp c) (ns c);
  i_nodup : NoDup (ns c);
  i_hd : exists pre post, ns c = pre ++ hd c :: post /\ ab c = map (val (hp c)) post;
  i_tl : In (tl c) (ns c);
  i_null : hp c 0 = None;
  i_fresh : forall a, nxt c <= a -> hp c a = None;
  i_pos : 1 <= nxt c;
  i_th : forall t, tinv c (th c t);
  i_priv : forall t u n m, t <> u -> privn (th c t) = Some n -> privn (th c u) = Some m -> n <> m }.

Lemma inv_init : Inv init.
Proof.
  constructor; simpl.
  - exists 0; reflexivity.
  - constructor; [simpl; auto | constructor].
  - exists [], []; split; reflexivity.
  - left; reflexivity.
  - reflexivity.
  - intros a H; destruct a as [|[|a]]; [reflexivity | lia | reflexivity].
  - lia.
  - intro t; exact Logic.I.
  - intros t u n m _ H; discriminate.
Qed.
