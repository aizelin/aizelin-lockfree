(* Pile de Treiber sans verrou : modèle d'entrelacements à consistance séquentielle, linéarisabilité.
   Bibliothèque standard seule, aucun axiome.

   Modèle : chaque pas d'un fil est une opération atomique sur la mémoire partagée (lecture de [hd], CAS sur [hd],
   allocation d'un nœud, lecture d'un nœud).  Les nœuds sont écrits une fois à l'allocation (la valeur et le suivant),
   jamais modifiés ensuite, jamais libérés : pas de réutilisation d'adresse, donc pas de problème ABA.
   Le fantôme [ab] est la pile séquentielle abstraite, mise à jour au seul point de linéarisation de chaque opération. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

(* ---------- Spécification séquentielle ---------- *)
Definition tid := nat.
Definition addr := nat.   (* 0 = pointeur nul *)

Inductive op := Push (v : nat) | Pop.
Inductive res := Ack | Val (v : nat) | Empty.

Definition seq_apply (o : op) (s : list nat) : res * list nat :=
  match o, s with
  | Push v, _ => (Ack, v :: s)
  | Pop, [] => (Empty, [])
  | Pop, v :: r => (Val v, r)
  end.

Definition op_eqb (a b : op) : bool :=
  match a, b with Push x, Push y => Nat.eqb x y | Pop, Pop => true | _, _ => false end.
Definition res_eqb (a b : res) : bool :=
  match a, b with
  | Ack, Ack => true | Empty, Empty => true | Val x, Val y => Nat.eqb x y | _, _ => false end.
Lemma op_eqb_refl o : op_eqb o o = true.
Proof. destruct o; simpl; auto using Nat.eqb_refl. Qed.
Lemma res_eqb_refl r : res_eqb r r = true.
Proof. destruct r; simpl; auto using Nat.eqb_refl. Qed.

(* exécution séquentielle d'une suite (opération, résultat) : [Some s'] si chaque résultat est celui de la spécification *)
Fixpoint seq_run (l : list (op * res)) (s : list nat) : option (list nat) :=
  match l with
  | [] => Some s
  | (o, r) :: t => let (r', s') := seq_apply o s in if res_eqb r r' then seq_run t s' else None
  end.

(* ---------- Mémoire et programme ---------- *)
Definition heap := addr -> option (nat * addr).   (* adresse -> (valeur, suivant) *)
Definition upd {A} (f : nat -> A) (t : nat) (x : A) : nat -> A := fun u => if Nat.eqb t u then x else f u.
Definition hset (h : heap) (a : addr) (x : nat * addr) : heap := fun b => if Nat.eqb a b then Some x else h b.

Inductive pc :=
| PuLoad                          (* push : lire la tête *)
| PuAlloc (h : addr)              (* tête lue h : allouer le nœud (v, h) *)
| PuCas (n h : addr)              (* nœud n alloué : CAS(tête, h, n) *)
| PoLoad                          (* pop : lire la tête *)
| PoRead (h : addr)               (* tête lue h <> 0 : lire le nœud h *)
| PoCas (h : addr) (v : nat) (nx : addr).   (* CAS(tête, h, nx), renvoie v *)

Inductive tstate :=
| Idle
| Run (o : op) (p : pc)
| Rt (o : op) (r : res).          (* opération linéarisée, résultat à rendre *)

Record cfg := mk { hd : addr; hp : heap; nxt : addr; th : tid -> tstate; ab : list nat (* fantôme *) }.

Definition init : cfg := mk 0 (fun _ => None) 1 (fun _ => Idle) [].

Inductive lab :=
| LCall (t : tid) (o : op)
| LLin (t : tid) (o : op) (r : res)   (* point de linéarisation (fantôme) *)
| LRet (t : tid) (r : res)
| LTau (t : tid).

Definition setth (c : cfg) t s := mk (hd c) (hp c) (nxt c) (upd (th c) t s) (ab c).
(* point de linéarisation : nouvelle tête nh, pile abstraite mise à jour par la spécification *)
Definition linth (c : cfg) t s nh o := mk nh (hp c) (nxt c) (upd (th c) t s) (snd (seq_apply o (ab c))).
Definition start (o : op) : pc := match o with Push _ => PuLoad | Pop => PoLoad end.

(* un pas du fil [t] ; [i] est l'opération appelée si le fil est au repos *)
Definition stepI (c : cfg) (t : tid) (i : op) : option (lab * cfg) :=
  match th c t with
  | Idle => Some (LCall t i, setth c t (Run i (start i)))
  | Run (Push v) PuLoad => Some (LTau t, setth c t (Run (Push v) (PuAlloc (hd c))))
  | Run (Push v) (PuAlloc h) =>
      Some (LTau t, mk (hd c) (hset (hp c) (nxt c) (v, h)) (S (nxt c))
                       (upd (th c) t (Run (Push v) (PuCas (nxt c) h))) (ab c))
  | Run (Push v) (PuCas n h) =>
      if Nat.eqb (hd c) h then Some (LLin t (Push v) Ack, linth c t (Rt (Push v) Ack) n (Push v))
      else Some (LTau t, setth c t (Run (Push v) PuLoad))
  | Run Pop PoLoad =>
      if Nat.eqb (hd c) 0 then Some (LLin t Pop Empty, linth c t (Rt Pop Empty) (hd c) Pop)
      else Some (LTau t, setth c t (Run Pop (PoRead (hd c))))
  | Run Pop (PoRead h) =>
      match hp c h with
      | Some (v, nx) => Some (LTau t, setth c t (Run Pop (PoCas h v nx)))
      | None => None
      end
  | Run Pop (PoCas h v nx) =>
      if Nat.eqb (hd c) h then Some (LLin t Pop (Val v), linth c t (Rt Pop (Val v)) nx Pop)
      else Some (LTau t, setth c t (Run Pop PoLoad))
  | Rt _ r => Some (LRet t r, setth c t Idle)
  | Run _ _ => None
  end.

Definition step (c : cfg) (l : lab) (c' : cfg) : Prop := exists t i, stepI c t i = Some (l, c').

(* exécutions depuis [init], étiquettes en ordre chronologique *)
Inductive run : list lab -> cfg -> Prop :=
| run_init : run [] init
| run_step ls c l c' : run ls c -> step c l c' -> run (ls ++ [l]) c'.

(* ---------- Invariant ---------- *)
(* [Stk h a l] : la liste chaînée depuis [a] contient les valeurs [l] (du sommet vers le fond) *)
Inductive Stk (h : heap) : addr -> list nat -> Prop :=
| StkNil : Stk h 0 []
| StkCons a v nx l : a <> 0 -> h a = Some (v, nx) -> Stk h nx l -> Stk h a (v :: l).

Definition hmono (h h' : heap) : Prop := forall a x, h a = Some x -> h' a = Some x.

Lemma Stk_mono h h' : hmono h h' -> forall a l, Stk h a l -> Stk h' a l.
Proof. intros M a l S; induction S; econstructor; eauto. Qed.

Lemma Stk_zero h l : Stk h 0 l -> l = [].
Proof. intro S; inversion S; subst; [reflexivity | congruence]. Qed.

Definition tinv (h : heap) (s : tstate) : Prop :=
  match s with
  | Idle => True
  | Rt _ _ => True
  | Run (Push v) PuLoad => True
  | Run (Push v) (PuAlloc _) => True
  | Run (Push v) (PuCas n h') => h n = Some (v, h')
  | Run Pop PoLoad => True
  | Run Pop (PoRead _) => True
  | Run Pop (PoCas h' v nx) => h h' = Some (v, nx)
  | Run _ _ => False
  end.

Lemma tinv_mono h h' s : hmono h h' -> tinv h s -> tinv h' s.
Proof. intros M T; destruct s as [|[v|] [|a|n a| |a|a v0 nx]|]; simpl in *; try contradiction; eauto. Qed.

Record Inv (c : cfg) : Prop := {
  i_stk : Stk (hp c) (hd c) (ab c);
  i_null : hp c 0 = None;
  i_fresh : forall a, nxt c <= a -> hp c a = None;
  i_pos : 1 <= nxt c;
  i_th : forall t, tinv (hp c) (th c t) }.

Lemma inv_init : Inv init.
Proof. constructor; simpl; try (intros; reflexivity); try lia; constructor. Qed.

Lemma inv_setth c t s : Inv c -> tinv (hp c) s -> Inv (setth c t s).
Proof.
  intros I T; destruct I; constructor; simpl; auto.
  intro u; unfold upd; destruct (Nat.eqb t u); auto.
Qed.

Lemma eqb_eq' a b : Nat.eqb a b = true -> a = b. Proof. apply Nat.eqb_eq. Qed.

Ltac split4 := refine (conj _ (conj _ (conj _ _))).
Ltac setcase := split4; [apply inv_setth; auto; simpl; auto | intros; discriminate | simpl; split; reflexivity | left; reflexivity].

(* spécification d'un pas : invariant, linéarisation correcte, écritures partagées *)
Lemma stepI_spec c t i l c' : Inv c -> stepI c t i = Some (l, c') ->
  Inv c' /\
  (forall u o r, l = LLin u o r -> seq_apply o (ab c) = (r, ab c')) /\
  (match l with LLin _ _ _ => True | _ => ab c' = ab c /\ hd c' = hd c end) /\
  (hp c' = hp c \/ hp c' = hset (hp c) (nxt c) (match th c t with Run (Push v) (PuAlloc h) => (v, h) | _ => (0, 0) end)).
Proof.
  intros I S. unfold stepI in S.
  destruct (th c t) as [|[v|] [|a|n a| |a|a v0 nx]|o r] eqn:E; try discriminate;
    pose proof (i_th c I t) as T; rewrite E in T; simpl in T.
  - injection S as <- <-. destruct i; setcase.
  - injection S as <- <-. setcase.
  - (* allocation *)
    injection S as <- <-.
    assert (Hn : hp c (nxt c) = None) by (apply (i_fresh c I); lia).
    assert (M : hmono (hp c) (hset (hp c) (nxt c) (v, a))).
    { intros b x H; unfold hset; destruct (Nat.eqb (nxt c) b) eqn:Q; [apply eqb_eq' in Q; subst; congruence | auto]. }
    split4; [ | intros; discriminate | simpl; split; reflexivity | right; simpl; reflexivity].
    constructor; simpl.
    + eapply Stk_mono; [exact M | exact (i_stk c I)].
    + unfold hset; destruct (Nat.eqb (nxt c) 0) eqn:Q; [apply eqb_eq' in Q; pose proof (i_pos c I); lia | exact (i_null c I)].
    + intros b Hb; unfold hset; destruct (Nat.eqb (nxt c) b) eqn:Q; [apply eqb_eq' in Q; lia | apply (i_fresh c I); lia].
    + pose proof (i_pos c I); lia.
    + intro u; unfold upd; destruct (Nat.eqb t u) eqn:Q.
      * simpl; unfold hset; rewrite Nat.eqb_refl; reflexivity.
      * eapply tinv_mono; [exact M | exact (i_th c I u)].
  - (* CAS de push *)
    destruct (Nat.eqb (hd c) a) eqn:Q.
    + injection S as <- <-. apply eqb_eq' in Q.
      assert (n0 : n <> 0) by (intro; subst; rewrite (i_null c I) in T; discriminate).
      split4; [ | | exact Logic.I | left; reflexivity].
      * constructor; simpl.
        -- econstructor; [exact n0 | exact T | rewrite <- Q; exact (i_stk c I)].
        -- apply (i_null c I).
        -- apply (i_fresh c I).
        -- apply (i_pos c I).
        -- intro u; unfold upd; destruct (Nat.eqb t u); simpl; [ try exact Logic.I | exact (i_th c I u) ].
      * intros u o r H; injection H as <- <- <-; reflexivity.
    + injection S as <- <-. setcase.
  - (* lecture de tête, pop *)
    destruct (Nat.eqb (hd c) 0) eqn:Q.
    + injection S as <- <-. apply eqb_eq' in Q.
      pose proof (Stk_zero _ _ (eq_ind _ (fun x => Stk (hp c) x (ab c)) (i_stk c I) 0 Q)) as Hab.
      split4; [ | | exact Logic.I | left; reflexivity].
      * constructor; simpl.
        -- rewrite Hab; simpl; rewrite Q; constructor.
        -- apply (i_null c I).
        -- apply (i_fresh c I).
        -- apply (i_pos c I).
        -- intro u; unfold upd; destruct (Nat.eqb t u); simpl; [ try exact Logic.I | exact (i_th c I u) ].
      * intros u o r H; injection H as <- <- <-; simpl; rewrite Hab; reflexivity.
    + injection S as <- <-. setcase.
  - (* lecture du nœud *)
    destruct (hp c a) as [[v nx]|] eqn:Q; try discriminate. injection S as <- <-. setcase.
  - (* CAS de pop *)
    destruct (Nat.eqb (hd c) a) eqn:Q.
    + injection S as <- <-. apply eqb_eq' in Q.
      pose proof (i_stk c I) as St; rewrite Q in St.
      inversion St as [| a2 v2 nx2 l2 Hne Hlk Hst Ha2 Hl]; subst.
      * rewrite <- H in T; rewrite (i_null c I) in T; discriminate.
      * rewrite T in Hlk; injection Hlk as <- <-.
        split4; [ | | exact Logic.I | left; reflexivity].
        -- constructor; simpl.
           ++ first [rewrite <- Hl | rewrite Hl]; simpl; exact Hst.
           ++ apply (i_null c I).
           ++ apply (i_fresh c I).
           ++ apply (i_pos c I).
           ++ intro u; unfold upd; destruct (Nat.eqb t u); simpl; [ try exact Logic.I | exact (i_th c I u) ].
        -- intros u o r H; injection H as <- <- <-; simpl; first [rewrite <- Hl | rewrite Hl]; reflexivity.
    + injection S as <- <-. setcase.
  - (* retour *)
    injection S as <- <-. setcase.
Qed.

Theorem inv_run ls c : run ls c -> Inv c.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [exact inv_init|].
  destruct St as (t & i & H); exact (proj1 (stepI_spec c t i l c' IH H)).
Qed.

(* ---------- Linéarisabilité ---------- *)
(* 1. Chaque point de linéarisation est un pas de la pile séquentielle, avec le résultat rendu par l'opération. *)
Theorem lin_legal c t o r c' : Inv c -> step c (LLin t o r) c' -> seq_apply o (ab c) = (r, ab c').
Proof.
  intros I (t' & i & H). destruct (stepI_spec c t' i _ c' I H) as (_ & L & _).
  exact (L t o r eq_refl).
Qed.

Fixpoint lins (ls : list lab) : list (op * res) :=
  match ls with [] => [] | LLin _ o r :: t => (o, r) :: lins t | _ :: t => lins t end.

Lemma lins_app a b : lins (a ++ b) = lins a ++ lins b.
Proof. induction a as [|[] ?]; simpl; auto; rewrite IHa; auto. Qed.

Lemma seq_run_app a b s : seq_run (a ++ b) s = match seq_run a s with Some s' => seq_run b s' | None => None end.
Proof.
  revert s; induction a as [|[o r] a IH]; intro s; simpl; auto.
  destruct (seq_apply o s) as [r' s'] eqn:E; destruct (res_eqb r r'); auto.
Qed.

(* Théorème : dans toute exécution, la suite des points de linéarisation est une exécution légale de la pile
   séquentielle depuis la pile vide, et elle aboutit à la pile fantôme courante. *)
Theorem history_legal ls c : run ls c -> seq_run (lins ls) [] = Some (ab c).
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [reflexivity|].
  rewrite lins_app, seq_run_app, IH.
  destruct l as [t o r | t o r | t r | t]; simpl.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
  - rewrite (lin_legal c t o r c' (inv_run _ _ R) St); rewrite res_eqb_refl; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
Qed.

(* 2. La pile fantôme est bien celle de la mémoire : la liste chaînée depuis la tête. *)
Theorem abstraction_correct ls c : run ls c -> Stk (hp c) (hd c) (ab c).
Proof. intro R; exact (i_stk _ (inv_run _ _ R)). Qed.

(* 3. Protocole par fil : Call, puis Lin de la même opération, puis Ret du même résultat, cycliquement.
   Le point de linéarisation d'une opération tombe donc entre son appel et son retour. *)
Inductive pend := PIdle | PCalled (o : op) | PLined (o : op) (r : res).

Definition ev_step (t : tid) (p : pend) (l : lab) : option pend :=
  match l with
  | LCall t' o => if Nat.eqb t t' then match p with PIdle => Some (PCalled o) | _ => None end else Some p
  | LLin t' o r => if Nat.eqb t t' then match p with PCalled o' => if op_eqb o o' then Some (PLined o r) else None | _ => None end else Some p
  | LRet t' r => if Nat.eqb t t' then match p with PLined _ r' => if res_eqb r r' then Some PIdle else None | _ => None end else Some p
  | LTau _ => Some p
  end.

Fixpoint acc (t : tid) (p : pend) (ls : list lab) : option pend :=
  match ls with [] => Some p | l :: r => match ev_step t p l with Some p' => acc t p' r | None => None end end.

Lemma acc_app t p a b : acc t p (a ++ b) = match acc t p a with Some p' => acc t p' b | None => None end.
Proof. revert p; induction a as [|l a IH]; intro p; simpl; auto. destruct (ev_step t p l); auto. Qed.

Definition rel (s : tstate) (p : pend) : Prop :=
  match s, p with
  | Idle, PIdle => True
  | Run o _, PCalled o' => o = o'
  | Rt o r, PLined o' r' => o = o' /\ r = r'
  | _, _ => False
  end.

Lemma upd_same {A} (f : nat -> A) t x : upd f t x t = x.
Proof. unfold upd; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma upd_other {A} (f : nat -> A) t u x : Nat.eqb t u = false -> upd f t x u = f u.
Proof. unfold upd; intro H; rewrite H; reflexivity. Qed.

Ltac prot_case :=
  match goal with
  | |- exists p', ev_step ?t ?p ?l = Some p' /\ rel (th ?c' ?t) p' => idtac
  end.

Lemma stepI_rel c t0 i l c' : stepI c t0 i = Some (l, c') ->
  forall t p, rel (th c t) p -> exists p', ev_step t p l = Some p' /\ rel (th c' t) p'.
Proof.
  intros S t p Hr. unfold stepI in S.
  destruct (th c t0) as [|[v|] [|a|n a| |a|a v0 nx]|o r] eqn:E; try discriminate;
    try (destruct (Nat.eqb (hd c) _) eqn:Q);
    try (destruct (hp c a) as [[? ?]|]);
    try discriminate; injection S as <- <-; unfold setth, linth, ev_step; simpl;
    destruct (Nat.eqb t0 t) eqn:Q2; simpl;
    try (apply eqb_eq' in Q2; subst t0; rewrite E in Hr; rewrite upd_same; rewrite ?Nat.eqb_refl);
    try (rewrite upd_other by exact Q2; try rewrite (Nat.eqb_sym t t0), Q2; simpl);
    try (exists p; split; [reflexivity | exact Hr]);
    try (destruct p; simpl in Hr; try contradiction; try (destruct Hr as [<- <-]); try subst; simpl; rewrite ?Nat.eqb_refl, ?op_eqb_refl, ?res_eqb_refl; eexists; split; [reflexivity | simpl; auto]).
Qed.

Theorem protocol ls c : run ls c -> forall t, exists p, acc t PIdle ls = Some p /\ rel (th c t) p.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; intro t.
  - exists PIdle; simpl; auto.
  - destruct (IH t) as (p & Hp & Hr). rewrite acc_app, Hp; simpl.
    destruct St as (t0 & i & H).
    destruct (stepI_rel c t0 i l c' H t p Hr) as (p' & E & R'). exists p'; rewrite E; auto.
Qed.

(* ---------- Pont vers un modèle mémoire faible (énoncés prouvés ; le passage à C11 lui-même n'est pas fait) ---------- *)
(* Obligations que toute preuve en mémoire faible doit reprendre : (1) les nœuds sont écrits une fois, à l'allocation, jamais modifiés ;
   (2) la seule case partagée modifiée par un CAS est la tête [hd], et uniquement aux points de linéarisation. *)
Theorem nodes_write_once ls c l c' : run ls c -> step c l c' -> hmono (hp c) (hp c').
Proof.
  intros R (t & i & H). destruct (stepI_spec c t i l c' (inv_run _ _ R) H) as (_ & _ & _ & [E | E]).
  - rewrite E; intros a x Hx; exact Hx.
  - rewrite E; intros b x Hx; unfold hset; destruct (Nat.eqb (nxt c) b) eqn:Q.
    + apply eqb_eq' in Q; subst; rewrite (i_fresh c (inv_run _ _ R)) in Hx by lia; discriminate.
    + exact Hx.
Qed.

Theorem head_changes_only_at_lin ls c l c' : run ls c -> step c l c' -> hd c' <> hd c ->
  exists t o r, l = LLin t o r.
Proof.
  intros R (t & i & H) N. destruct (stepI_spec c t i l c' (inv_run _ _ R) H) as (_ & _ & X & _).
  destruct l as [t0 o | t0 o r | t0 r | t0]; simpl in X; try (destruct X as [_ X]; congruence); eauto.
Qed.

Print Assumptions history_legal.
Print Assumptions protocol.
Print Assumptions nodes_write_once.
