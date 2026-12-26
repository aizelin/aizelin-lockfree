(* File SPSC (un producteur, un consommateur) : anneau borné, linéarisabilité par points de linéarisation.
   Bibliothèque standard seule, aucun axiome.

   Modèle (consistance séquentielle, même cadre que Treiber.v) : mémoire partagée = deux compteurs [rd] (écrit par le
   seul consommateur) et [wr] (écrit par le seul producteur), plus l'anneau [buf] de [N] cases (écrit par le seul producteur ;
   case de l'indice i : [i mod N]).  Les compteurs croissent sans borne (le débordement de mots machine n'est pas modélisé).
   Chaque pas d'un fil est une opération atomique : lecture d'un compteur, lecture ou écriture d'une case.
   Le fantôme [ab] est la file séquentielle abstraite, de capacité [N], mise à jour au seul point de linéarisation de chaque
   opération : écriture de [wr] pour un enfilage réussi, lecture de [rd] qui voit la file pleine pour un enfilage refusé,
   lecture de [wr] qui voit la file vide pour un défilage vide, écriture de [rd] pour un défilage réussi. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

(* ---------- Spécification séquentielle : file bornée ---------- *)
Inductive role := Producer | Consumer.
Definition role_eqb (a b : role) : bool :=
  match a, b with Producer, Producer => true | Consumer, Consumer => true | _, _ => false end.
Lemma role_eqb_refl a : role_eqb a a = true.
Proof. destruct a; reflexivity. Qed.
Lemma role_eqb_eq a b : role_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.
Lemma role_eqb_neq a b : a <> b -> role_eqb a b = false.
Proof. destruct a, b; simpl; congruence. Qed.
Lemma role_eqb_sym a b : role_eqb a b = role_eqb b a.
Proof. destruct a, b; reflexivity. Qed.

Inductive qop := Enq (v : nat) | Deq.
Inductive qres := Ack | Full | Val (v : nat) | Empty.

Definition qop_eqb (a b : qop) : bool :=
  match a, b with Enq x, Enq y => Nat.eqb x y | Deq, Deq => true | _, _ => false end.
Definition qres_eqb (a b : qres) : bool :=
  match a, b with
  | Ack, Ack => true | Full, Full => true | Empty, Empty => true | Val x, Val y => Nat.eqb x y | _, _ => false end.
Lemma qop_eqb_refl o : qop_eqb o o = true.
Proof. destruct o; simpl; auto using Nat.eqb_refl. Qed.
Lemma qres_eqb_refl r : qres_eqb r r = true.
Proof. destruct r; simpl; auto using Nat.eqb_refl. Qed.

Definition upd {A} (f : role -> A) (t : role) (x : A) : role -> A := fun u => if role_eqb t u then x else f u.
Definition wset (b : nat -> nat) (i v : nat) : nat -> nat := fun j => if Nat.eqb i j then v else b j.
Lemma upd_same {A} (f : role -> A) t x : upd f t x t = x.
Proof. unfold upd; rewrite role_eqb_refl; reflexivity. Qed.
Lemma upd_other {A} (f : role -> A) t u x : t <> u -> upd f t x u = f u.
Proof. unfold upd; intro H; rewrite (role_eqb_neq _ _ H); reflexivity. Qed.

Section Spsc.
Variable N : nat.   (* capacité de l'anneau *)
Hypothesis HN : 0 < N.
Set Default Proof Using "All".

(* file séquentielle de capacité N : un enfilage sur file pleine rend [Full] sans effet *)
Definition qapply (o : qop) (q : list nat) : qres * list nat :=
  match o, q with
  | Enq v, _ => if length q <? N then (Ack, q ++ [v]) else (Full, q)
  | Deq, [] => (Empty, [])
  | Deq, v :: r => (Val v, r)
  end.

Fixpoint qrun (l : list (qop * qres)) (s : list nat) : option (list nat) :=
  match l with
  | [] => Some s
  | (o, r) :: t => let (r', s') := qapply o s in if qres_eqb r r' then qrun t s' else None
  end.

(* ---------- Mémoire et programme ---------- *)
Inductive pc :=
| EnT                       (* enfiler : lire son propre indice [wr] *)
| EnH (t : nat)             (* [wr] lu = t : lire [rd] ; si t - rd >= N, file pleine *)
| EnW (t : nat)             (* écrire la case [t mod N] *)
| EnP (t : nat)             (* publier : [wr := t + 1] *)
| DqH                       (* défiler : lire son propre indice [rd] *)
| DqT (h : nat)             (* [rd] lu = h : lire [wr] ; si h = wr, file vide *)
| DqB (h : nat)             (* lire la case [h mod N] *)
| DqW (h v : nat).          (* valeur lue v : publier [rd := h + 1], rendre v *)

Inductive tstate :=
| Idle
| Run (o : qop) (p : pc)
| Rt (o : qop) (r : qres).    (* opération linéarisée, résultat à rendre *)

Record cfg := mk { rd : nat; wr : nat; buf : nat -> nat; th : role -> tstate; ab : list nat (* fantôme *) }.

Definition init : cfg := mk 0 0 (fun _ => 0) (fun _ => Idle) [].

Inductive lab :=
| LCall (t : role) (o : qop)
| LLin (t : role) (o : qop) (r : qres)   (* point de linéarisation (fantôme) *)
| LRet (t : role) (r : qres)
| LTau (t : role).

Definition setth (c : cfg) t s := mk (rd c) (wr c) (buf c) (upd (th c) t s) (ab c).
(* point de linéarisation : nouveaux compteurs, file abstraite mise à jour par la spécification *)
Definition linth (c : cfg) t s rd' wr' o := mk rd' wr' (buf c) (upd (th c) t s) (snd (qapply o (ab c))).

(* un pas du fil [t] ; [i] est la valeur enfilée si le producteur est au repos (ignoré sinon) *)
Definition stepI (c : cfg) (t : role) (i : nat) : option (lab * cfg) :=
  match th c t with
  | Idle => match t with
            | Producer => Some (LCall t (Enq i), setth c t (Run (Enq i) EnT))
            | Consumer => Some (LCall t Deq, setth c t (Run Deq DqH))
            end
  | Run (Enq v) EnT => Some (LTau t, setth c t (Run (Enq v) (EnH (wr c))))
  | Run (Enq v) (EnH w) =>
      if N <=? w - rd c then Some (LLin t (Enq v) Full, linth c t (Rt (Enq v) Full) (rd c) (wr c) (Enq v))
      else Some (LTau t, setth c t (Run (Enq v) (EnW w)))
  | Run (Enq v) (EnW w) =>
      Some (LTau t, mk (rd c) (wr c) (wset (buf c) (w mod N) v) (upd (th c) t (Run (Enq v) (EnP w))) (ab c))
  | Run (Enq v) (EnP w) => Some (LLin t (Enq v) Ack, linth c t (Rt (Enq v) Ack) (rd c) (S w) (Enq v))
  | Run Deq DqH => Some (LTau t, setth c t (Run Deq (DqT (rd c))))
  | Run Deq (DqT h) =>
      if Nat.eqb h (wr c) then Some (LLin t Deq Empty, linth c t (Rt Deq Empty) (rd c) (wr c) Deq)
      else Some (LTau t, setth c t (Run Deq (DqB h)))
  | Run Deq (DqB h) => Some (LTau t, setth c t (Run Deq (DqW h (buf c (h mod N)))))
  | Run Deq (DqW h v) => Some (LLin t Deq (Val v), linth c t (Rt Deq (Val v)) (S h) (wr c) Deq)
  | Rt _ r => Some (LRet t r, setth c t Idle)
  | Run _ _ => None
  end.

Definition step (c : cfg) (l : lab) (c' : cfg) : Prop := exists t i, stepI c t i = Some (l, c').

(* exécutions depuis [init], étiquettes en ordre chronologique *)
Inductive run : list lab -> cfg -> Prop :=
| run_init : run [] init
| run_step ls c l c' : run ls c -> step c l c' -> run (ls ++ [l]) c'.

(* ---------- Invariant ---------- *)
(* états du producteur (le consommateur n'exécute que des pas de défilage, et inversement) *)
Definition pinv (c : cfg) (s : tstate) : Prop :=
  match s with
  | Idle => True
  | Rt _ _ => True
  | Run (Enq v) EnT => True
  | Run (Enq v) (EnH w) => w = wr c
  | Run (Enq v) (EnW w) => w = wr c /\ w - rd c < N
  | Run (Enq v) (EnP w) => w = wr c /\ w - rd c < N /\ buf c (w mod N) = v
  | Run _ _ => False
  end.

Definition cinv (c : cfg) (s : tstate) : Prop :=
  match s with
  | Idle => True
  | Rt _ _ => True
  | Run Deq DqH => True
  | Run Deq (DqT h) => h = rd c
  | Run Deq (DqB h) => h = rd c /\ h < wr c
  | Run Deq (DqW h v) => h = rd c /\ exists r, ab c = v :: r
  | Run _ _ => False
  end.

Definition tinv (c : cfg) (t : role) (s : tstate) : Prop :=
  match t with Producer => pinv c s | Consumer => cinv c s end.

Record Inv (c : cfg) : Prop := {
  i_le : rd c <= wr c;
  i_len : length (ab c) = wr c - rd c;
  i_cap : wr c - rd c <= N;
  i_win : forall i, i < length (ab c) -> nth_error (ab c) i = Some (buf c ((rd c + i) mod N));
  i_th : forall t, tinv c t (th c t) }.

Lemma inv_init : Inv init.
Proof.
  constructor; simpl; try lia.
  intro t; destruct t; simpl; exact Logic.I.
Qed.

Lemma tinv_ext c c' t s : rd c' = rd c -> wr c' = wr c -> buf c' = buf c -> ab c' = ab c -> tinv c' t s <-> tinv c t s.
Proof.
  intros E1 E2 E3 E4; unfold tinv, pinv, cinv.
  destruct t; destruct s as [|[v|] p|]; try (destruct p); rewrite ?E1, ?E2, ?E3, ?E4; tauto.
Qed.

(* pas qui ne modifie que l'état d'un fil *)
Lemma inv_setth c t s : Inv c -> tinv c t s -> Inv (setth c t s).
Proof.
  intros I T; destruct I as [A B C D E]; constructor; simpl; auto.
  intro u; destruct (role_eqb t u) eqn:Q.
  - apply role_eqb_eq in Q; subst u; unfold upd; rewrite role_eqb_refl; exact T.
  - unfold upd; rewrite Q; exact (E u).
Qed.

(* écarts modulo : deux indices distincts à moins de N d'écart n'ont pas la même case *)
Lemma mod_neq a b : a < b -> b - a < N -> a mod N <> b mod N.
Proof.
  intros H1 H2 E.
  assert (Hd : b = a + (b - a)) by lia.
  rewrite Hd in E; rewrite <- Nat.Div0.add_mod_idemp_l in E.
  set (k := b - a) in *. set (r := a mod N) in *.
  assert (Hr : r < N) by (subst r; apply Nat.mod_upper_bound; lia).
  destruct (Nat.lt_ge_cases (r + k) N) as [L | L].
  - rewrite Nat.mod_small in E by exact L. lia.
  - assert (Z : (r + k) mod N = r + k - N).
    { assert (Y : r + k = (r + k - N) + 1 * N) by lia.
      rewrite Y at 1. rewrite Nat.Div0.mod_add. apply Nat.mod_small. lia. }
    lia.
Qed.

Lemma qapply_full v q : N <= length q -> qapply (Enq v) q = (Full, q).
Proof. intro H; unfold qapply; destruct (length q <? N) eqn:Q; [apply Nat.ltb_lt in Q; lia | reflexivity]. Qed.

Lemma qapply_ack v q : length q < N -> qapply (Enq v) q = (Ack, q ++ [v]).
Proof. intro H; unfold qapply; destruct (length q <? N) eqn:Q; [reflexivity | apply Nat.ltb_ge in Q; lia]. Qed.

Lemma eqb_eq' a b : Nat.eqb a b = true -> a = b. Proof. apply Nat.eqb_eq. Qed.

(* un pas qui ne change ni compteurs, ni anneau, ni file abstraite, seulement l'état du fil [t] *)
Lemma inv_same c c' : Inv c -> rd c' = rd c -> wr c' = wr c -> buf c' = buf c -> ab c' = ab c ->
  (forall t, tinv c' t (th c' t)) -> Inv c'.
Proof.
  intros I E1 E2 E3 E4 T; destruct I as [A B C D _]; constructor; try rewrite ?E1, ?E2, ?E3, ?E4; auto.
Qed.

Lemma cinv_ext c c' s : rd c' = rd c -> wr c' = wr c -> ab c' = ab c -> cinv c' s <-> cinv c s.
Proof. intros E1 E2 E4; unfold cinv; destruct s as [|[v|] p|]; try destruct p; rewrite ?E1, ?E2, ?E4; tauto. Qed.

(* un pas qui garde compteurs, anneau et file abstraite et ne change que les états des fils *)
Lemma inv_same_th c c' t s : Inv c -> rd c' = rd c -> wr c' = wr c -> buf c' = buf c -> ab c' = ab c ->
  th c' = upd (th c) t s -> tinv c t s -> Inv c'.
Proof.
  intros I E1 E2 E3 E4 Th T. apply (inv_same c c' I E1 E2 E3 E4). intro u. rewrite Th. unfold upd.
  destruct (role_eqb t u) eqn:Q.
  - apply role_eqb_eq in Q; subst u. apply (tinv_ext c c' t s E1 E2 E3 E4); exact T.
  - apply (tinv_ext c c' u (th c u) E1 E2 E3 E4); exact (i_th c I u).
Qed.

(* conclusion de stepI_spec *)
Definition spec (c : cfg) (l : lab) (c' : cfg) : Prop :=
  Inv c' /\
  (forall u o r, l = LLin u o r -> qapply o (ab c) = (r, ab c')) /\
  (match l with LLin _ _ _ => True | _ => ab c' = ab c end) /\
  (rd c' <> rd c -> exists v, l = LLin Consumer Deq (Val v)) /\
  (wr c' <> wr c -> exists v, l = LLin Producer (Enq v) Ack) /\
  (forall j, buf c' j <> buf c j -> l = LTau Producer).

Lemma spec_setth c t s l : Inv c -> tinv c t s -> (forall u o r, l <> LLin u o r) -> spec c l (setth c t s).
Proof.
  intros I T H. unfold spec. split; [exact (inv_setth c t s I T)|]. simpl. repeat split.
  - intros u o r E; exfalso; exact (H u o r E).
  - destruct l; first [exact Logic.I | reflexivity].
  - intro X; exfalso; apply X; reflexivity.
  - intro X; exfalso; apply X; reflexivity.
  - intros j X; exfalso; apply X; reflexivity.
Qed.

Lemma cinv_enq c c' s v : rd c' = rd c -> wr c <= wr c' -> ab c' = ab c ++ [v] -> cinv c s -> cinv c' s.
Proof.
  intros E1 E2 E4 H. destruct s as [|[v0|] p|]; try destruct p; unfold cinv in *; rewrite ?E1, ?E4; try exact H; try contradiction.
  - destruct H as [H1 H2]; split; [exact H1 | lia].
  - destruct H as [H1 [r H2]]; split; [exact H1 | exists (r ++ [v]); rewrite H2; reflexivity].
Qed.

Lemma pinv_deq c c' s : wr c' = wr c -> buf c' = buf c -> rd c <= rd c' -> pinv c s -> pinv c' s.
Proof.
  intros E2 E3 E1 H. destruct s as [|[v0|] p|]; try destruct p; unfold pinv in *; rewrite ?E2, ?E3; try exact H; try contradiction.
  - destruct H as [H1 H2]; split; [exact H1 | lia].
  - destruct H as [H1 [H2 H3]]; split; [exact H1 | split; [lia | exact H3]].
Qed.

Ltac nolin := intros ? ? ? ?; discriminate.

Lemma stepI_spec c t i l c' : Inv c -> stepI c t i = Some (l, c') -> spec c l c'.
Proof.
  intros I S. unfold stepI in S.
  destruct (th c t) as [|[v|] [|w|w|w| |h|h|h v0]|o r] eqn:E; try discriminate;
    pose proof (i_th c I t) as T; rewrite E in T; simpl in T.
  - (* appel *)
    destruct t; (injection S as <- <-; apply spec_setth; [exact I | exact Logic.I | nolin]).
  - (* EnT *)
    destruct t; cbn in T; try contradiction. injection S as <- <-. apply spec_setth; [exact I | reflexivity | nolin].
  - (* EnH *)
    destruct t; cbn in T; try contradiction.
    destruct (N <=? w - rd c) eqn:Q.
    + injection S as <- <-. apply Nat.leb_le in Q.
      pose proof (i_len c I) as Hl.
      assert (Ha : snd (qapply (Enq v) (ab c)) = ab c) by (rewrite qapply_full by lia; reflexivity).
      unfold spec, linth; cbn [ab rd wr buf th]. split.
      * apply (inv_same_th c (linth c Producer (Rt (Enq v) Full) (rd c) (wr c) (Enq v)) Producer (Rt (Enq v) Full) I eq_refl eq_refl eq_refl Ha eq_refl Logic.I).
      * repeat split.
        -- intros u o r H; injection H as <- <- <-; rewrite qapply_full by lia; reflexivity.
        -- intro X; exfalso; apply X; reflexivity.
        -- intro X; exfalso; apply X; reflexivity.
        -- intros j X; exfalso; apply X; reflexivity.
    + injection S as <- <-. apply Nat.leb_gt in Q. apply spec_setth; [exact I | split; assumption | nolin].
  - (* EnW : ecriture de la case *)
    destruct t; cbn in T; try contradiction. injection S as <- <-. destruct T as [T1 T2].
    unfold spec; cbn [ab rd wr buf th]. split.
    + constructor; cbn [ab rd wr buf th].
      * exact (i_le c I).
      * exact (i_len c I).
      * exact (i_cap c I).
      * intros j Hj. unfold wset. destruct (Nat.eqb (w mod N) ((rd c + j) mod N)) eqn:Q.
        -- exfalso. apply Nat.eqb_eq in Q.
           pose proof (i_len c I) as Hl; pose proof (i_le c I) as Hle.
           exact (mod_neq (rd c + j) w ltac:(lia) ltac:(lia) (eq_sym Q)).
        -- exact (i_win c I j Hj).
      * intro u; destruct u.
        -- cbn [th]; rewrite upd_same; unfold tinv, pinv; cbn [rd wr buf]. split; [exact T1 | split; [exact T2 | unfold wset; rewrite Nat.eqb_refl; reflexivity]].
        -- cbn [th]; rewrite upd_other by discriminate. unfold tinv.
           apply (proj2 (cinv_ext c _ _ eq_refl eq_refl eq_refl)). exact (i_th c I Consumer).
    + refine (conj _ (conj _ (conj _ (conj _ _)))).
      * intros u o r H; discriminate H.
      * reflexivity.
      * intro X; exfalso; apply X; reflexivity.
      * intro X; exfalso; apply X; reflexivity.
      * intros j X; reflexivity.
  - (* EnP : publication, point de linearisation *)
    destruct t; cbn in T; try contradiction. injection S as <- <-. destruct T as (T1 & T2 & T3).
    pose proof (i_len c I) as Hl. pose proof (i_le c I) as Hle.
    assert (Ha : snd (qapply (Enq v) (ab c)) = ab c ++ [v]) by (rewrite qapply_ack by lia; reflexivity).
    unfold spec, linth; cbn [ab rd wr buf th]. split.
    + constructor; cbn [ab rd wr buf th]; rewrite ?Ha.
      * lia.
      * rewrite length_app; cbn [length]; lia.
      * pose proof (i_cap c I); lia.
      * intros j Hj. rewrite length_app in Hj; cbn [length] in Hj.
        destruct (Nat.lt_ge_cases j (length (ab c))) as [L | L].
        -- rewrite nth_error_app1 by exact L. exact (i_win c I j L).
        -- assert (Hj' : j = length (ab c)) by lia. subst j.
           rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. simpl. f_equal.
           replace (rd c + length (ab c)) with w by lia. symmetry; exact T3.
      * intro u; destruct u.
        -- cbn [th]; rewrite upd_same; exact Logic.I.
        -- cbn [th]; rewrite upd_other by discriminate. unfold tinv.
           apply (cinv_enq c _ (th c Consumer) v); [reflexivity | cbn [wr]; lia | reflexivity | exact (i_th c I Consumer)].
    + refine (conj _ (conj _ (conj _ (conj _ _)))).
      * intros u o r H; injection H as <- <- <-. rewrite (qapply_ack v (ab c)) by lia. reflexivity.
      * exact Logic.I.
      * intro X; exfalso; apply X; reflexivity.
      * intros _; exists v; reflexivity.
      * intros j X; exfalso; apply X; reflexivity.
  - (* DqH *)
    destruct t; cbn in T; try contradiction. injection S as <- <-.
    apply spec_setth; [exact I | reflexivity | nolin].
  - (* DqT *)
    destruct t; cbn in T; try contradiction.
    destruct (Nat.eqb h (wr c)) eqn:Q.
    + apply Nat.eqb_eq in Q. injection S as <- <-.
      assert (Hab : ab c = []) by (apply length_zero_iff_nil; pose proof (i_len c I); lia).
      assert (Ha : snd (qapply Deq (ab c)) = ab c) by (rewrite Hab; reflexivity).
      unfold spec, linth; cbn [ab rd wr buf th]. split.
      * exact (inv_same_th c (linth c Consumer (Rt Deq Empty) (rd c) (wr c) Deq) Consumer (Rt Deq Empty) I eq_refl eq_refl eq_refl Ha eq_refl Logic.I).
      * refine (conj _ (conj _ (conj _ (conj _ _)))).
        -- intros u o r H; injection H as <- <- <-. rewrite Hab. reflexivity.
        -- exact Logic.I.
        -- intro X; exfalso; apply X; reflexivity.
        -- intro X; exfalso; apply X; reflexivity.
        -- intros j X; exfalso; apply X; reflexivity.
    + injection S as <- <-. apply Nat.eqb_neq in Q. pose proof (i_le c I).
      apply spec_setth; [exact I | split; [exact T | lia] | nolin].
  - (* DqB *)
    destruct t; cbn in T; try contradiction. injection S as <- <-. destruct T as [T1 T2].
    assert (Hx : exists r, ab c = buf c (h mod N) :: r).
    { pose proof (i_win c I 0) as W. pose proof (i_len c I) as Hl.
      destruct (ab c) as [|x r] eqn:Hab; [simpl in Hl; lia|].
      specialize (W (Nat.lt_0_succ _)). simpl in W. injection W as W.
      exists r. rewrite W, Nat.add_0_r, <- T1. reflexivity. }
    destruct Hx as [r Hr].
    apply spec_setth; [exact I | split; [exact T1 | exists r; exact Hr] | nolin].
  - (* DqW *)
    destruct t; cbn in T; try contradiction. injection S as <- <-. destruct T as [T1 [r Hr]].
    pose proof (i_len c I) as Hl. pose proof (i_le c I) as Hle. pose proof (i_cap c I) as Hc.
    assert (Ha : snd (qapply Deq (ab c)) = r) by (rewrite Hr; reflexivity).
    rewrite Hr in Hl; simpl in Hl.
    unfold spec, linth; cbn [ab rd wr buf th]. split.
    + constructor; cbn [ab rd wr buf th]; rewrite ?Ha.
      * lia.
      * lia.
      * lia.
      * intros j Hj. pose proof (i_win c I (S j)) as W. rewrite Hr in W. simpl in W.
        specialize (W ltac:(lia)). replace (S h + j) with (rd c + S j) by lia. exact W.
      * intro u; destruct u.
        -- cbn [th]; rewrite upd_other by discriminate. unfold tinv.
           apply (pinv_deq c _ (th c Producer)); [reflexivity | reflexivity | cbn [rd]; lia | exact (i_th c I Producer)].
        -- cbn [th]; rewrite upd_same; exact Logic.I.
    + refine (conj _ (conj _ (conj _ (conj _ _)))).
      * intros u o r' H; injection H as <- <- <-. rewrite Hr. reflexivity.
      * exact Logic.I.
      * intros _; exists v0; reflexivity.
      * intro X; exfalso; apply X; reflexivity.
      * intros j X; exfalso; apply X; reflexivity.
  - (* retour *)
    injection S as <- <-. apply spec_setth; [exact I | destruct t; exact Logic.I | nolin].
Qed.

Theorem inv_run ls c : run ls c -> Inv c.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [exact inv_init|].
  destruct St as (t & i & H); exact (proj1 (stepI_spec c t i l c' IH H)).
Qed.

(* ---------- Linéarisabilité ---------- *)
(* 1. Chaque point de linéarisation est un pas de la file séquentielle, avec le résultat rendu par l'opération. *)
Theorem lin_legal c t o r c' : Inv c -> step c (LLin t o r) c' -> qapply o (ab c) = (r, ab c').
Proof.
  intros I (t' & i & H). destruct (stepI_spec c t' i _ c' I H) as (_ & L & _).
  exact (L t o r eq_refl).
Qed.

Fixpoint lins (ls : list lab) : list (qop * qres) :=
  match ls with [] => [] | LLin _ o r :: t => (o, r) :: lins t | _ :: t => lins t end.

Lemma lins_app a b : lins (a ++ b) = lins a ++ lins b.
Proof. induction a as [|[] ?]; simpl; auto; rewrite IHa; auto. Qed.

Lemma qrun_app a b s : qrun (a ++ b) s = match qrun a s with Some s' => qrun b s' | None => None end.
Proof.
  revert s; induction a as [|[o r] a IH]; intro s; simpl; auto.
  destruct (qapply o s) as [r' s'] eqn:E; destruct (qres_eqb r r'); auto.
Qed.

(* Théorème : dans toute exécution, la suite des points de linéarisation est une exécution légale de la file
   séquentielle bornée depuis la file vide, et elle aboutit à la file fantôme courante. *)
Theorem history_legal ls c : run ls c -> qrun (lins ls) [] = Some (ab c).
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [reflexivity|].
  rewrite lins_app, qrun_app, IH.
  destruct l as [t o | t o r | t r | t]; simpl.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; rewrite X; reflexivity.
  - rewrite (lin_legal c t o r c' (inv_run _ _ R) St); rewrite qres_eqb_refl; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; rewrite X; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; rewrite X; reflexivity.
Qed.

(* 2. La file fantôme est bien celle de la mémoire : les [wr - rd] cases de l'anneau à partir de [rd] (modulo N). *)
Theorem abstraction_correct ls c : run ls c ->
  length (ab c) = wr c - rd c /\ forall i, i < length (ab c) -> nth_error (ab c) i = Some (buf c ((rd c + i) mod N)).
Proof. intro R; pose proof (inv_run _ _ R) as I; exact (conj (i_len c I) (i_win c I)). Qed.

(* capacité, sur les compteurs de l'anneau : le producteur n'a jamais plus de [N] cases d'avance sur le consommateur, qui ne
   le dépasse jamais.  Sur la file fantôme seule l'énoncé ne dirait rien du programme ([qapply] refuse par construction de
   dépasser [N]) ; contre-épreuve dans TestSpsc.v. *)
Theorem capacity ls c : run ls c -> rd c <= wr c /\ wr c - rd c <= N.
Proof. intro R; pose proof (inv_run _ _ R) as I; exact (conj (i_le c I) (i_cap c I)). Qed.

(* 3. Protocole par fil : Call, puis Lin de la même opération, puis Ret du même résultat, cycliquement. *)
Inductive pend := PIdle | PCalled (o : qop) | PLined (o : qop) (r : qres).

Definition ev_step (t : role) (p : pend) (l : lab) : option pend :=
  match l with
  | LCall t' o => if role_eqb t t' then match p with PIdle => Some (PCalled o) | _ => None end else Some p
  | LLin t' o r => if role_eqb t t' then match p with PCalled o' => if qop_eqb o o' then Some (PLined o r) else None | _ => None end else Some p
  | LRet t' r => if role_eqb t t' then match p with PLined _ r' => if qres_eqb r r' then Some PIdle else None | _ => None end else Some p
  | LTau _ => Some p
  end.

Fixpoint acc (t : role) (p : pend) (ls : list lab) : option pend :=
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

Set Warnings "-unused-intro-pattern".
(* un pas du fil [t0] n'étiquette que [t0] et ne touche que l'état de [t0] *)
Lemma stepI_who c t0 i l c' : stepI c t0 i = Some (l, c') ->
  (match l with LCall u _ | LLin u _ _ | LRet u _ => u = t0 | LTau u => u = t0 end) /\
  (forall t, t0 <> t -> th c' t = th c t).
Proof.
  intro S. unfold stepI in S.
  destruct (th c t0) as [|[v|] [|w|w|w| |h|h|h v0]|o r] eqn:E; try discriminate;
    try (destruct t0);
    try (destruct (N <=? w - rd c) eqn:Q);
    try (destruct (Nat.eqb h (wr c)) eqn:Q);
    injection S as <- <-; (split; [reflexivity|]);
    intros t Hn; unfold setth, linth; cbn [th]; rewrite upd_other by exact Hn; reflexivity.
Qed.

Lemma stepI_rel c t0 i l c' : stepI c t0 i = Some (l, c') ->
  forall t p, rel (th c t) p -> exists p', ev_step t p l = Some p' /\ rel (th c' t) p'.
Proof.
  intros S t p Hr. destruct (stepI_who c t0 i l c' S) as [W1 W2].
  destruct (role_eqb t0 t) eqn:Q.
  - apply role_eqb_eq in Q; subst t0. unfold stepI in S.
    destruct (th c t) as [|[v|] [|w|w|w| |h|h|h v0]|o r] eqn:E; try discriminate; try rewrite E in Hr;
      try (destruct t);
      try (destruct (N <=? w - rd c) eqn:Q);
      try (destruct (Nat.eqb h (wr c)) eqn:Q);
      injection S as <- <-; unfold setth, linth, ev_step; cbn [th];
      rewrite upd_same; rewrite ?role_eqb_refl;
      destruct p; simpl in Hr; try contradiction; try (destruct Hr as [<- <-]); try subst;
      rewrite ?qop_eqb_refl, ?qres_eqb_refl; eexists; (split; [reflexivity | simpl; auto]).
  - assert (Hn : t0 <> t) by (intro H; subst; rewrite role_eqb_refl in Q; discriminate).
    rewrite (W2 t Hn). exists p; split; [|exact Hr].
    destruct l as [u o | u o r | u r | u]; cbn in W1; rewrite W1; unfold ev_step;
      try reflexivity; rewrite (role_eqb_sym t t0); rewrite Q; reflexivity.
Qed.

Set Warnings "unused-intro-pattern".

Theorem protocol ls c : run ls c -> forall t, exists p, acc t PIdle ls = Some p /\ rel (th c t) p.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; intro t.
  - exists PIdle; simpl; destruct t; auto.
  - destruct (IH t) as (p & Hp & Hr). rewrite acc_app, Hp; simpl.
    destruct St as (t0 & i & H).
    destruct (stepI_rel c t0 i l c' H t p Hr) as (p' & E & R'). exists p'; rewrite E; auto.
Qed.

(* ---------- Discipline d'écriture ---------- *)
(* Chaque case partagée a un seul écrivain : [rd] par le consommateur, [wr] et l'anneau par le producteur ;
   et [rd], [wr] ne changent qu'aux points de linéarisation des opérations réussies. *)
Theorem rd_written_by_consumer ls c l c' : run ls c -> step c l c' -> rd c' <> rd c -> exists v, l = LLin Consumer Deq (Val v).
Proof.
  intros R (t & i & H). exact (proj1 (proj2 (proj2 (proj2 (stepI_spec c t i l c' (inv_run _ _ R) H))))).
Qed.

Theorem wr_written_by_producer ls c l c' : run ls c -> step c l c' -> wr c' <> wr c -> exists v, l = LLin Producer (Enq v) Ack.
Proof.
  intros R (t & i & H). exact (proj1 (proj2 (proj2 (proj2 (proj2 (stepI_spec c t i l c' (inv_run _ _ R) H)))))).
Qed.

Theorem ring_written_by_producer ls c l c' : run ls c -> step c l c' -> (exists j, buf c' j <> buf c j) -> l = LTau Producer.
Proof.
  intros R (t & i & H) [j Hj]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (stepI_spec c t i l c' (inv_run _ _ R) H))))) j Hj).
Qed.

End Spsc.

Print Assumptions history_legal.
Print Assumptions protocol.
Print Assumptions capacity.
Print Assumptions rd_written_by_consumer.
Print Assumptions wr_written_by_producer.
Print Assumptions ring_written_by_producer.
