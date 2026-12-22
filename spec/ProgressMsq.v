(* Progression (absence de blocage) de la file de Michael-Scott : potentiel borné, sans axiome.
   La queue [tl] est en retard d'au plus un nœud ([short]) ; chaque avancée de [tl] consomme un enfilage déjà linéarisé.
   Le potentiel [phi] d'un fil borne ses pas sans point de linéarisation : il dépend de la tête, de la queue et de son
   retard.  Dans un segment sans retour d'opération, chaque fil linéarise au plus une fois.
   Résultats, depuis tout état accessible et pour [nb] fils : (a) au plus [nb] points de linéarisation sans retour ;
   (b) un segment sans retour a au plus [7 nb (nb + 1)] pas ; (c) aucun fil n'est jamais bloqué, donc tout
   ordonnancement de plus de [7 nb (nb + 1)] pas voit une opération se terminer. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinLockfree Require Import Msq.
From AizelinLockfree Require Progress.

Definition who (l : lab) : tid := match l with LCall t _ | LLin t _ _ | LRet t _ | LTau t => t end.
Definition islin (l : lab) : bool := match l with LLin _ _ _ => true | _ => false end.
Definition isret (l : lab) : bool := match l with LRet _ _ => true | _ => false end.
(* opération déjà linéarisée, pas encore rendue *)
Definition isdone (s : tstate) : bool := match s with Sw _ _ _ | Rt _ _ => true | _ => false end.

(* ---------- La queue et les queues lues ---------- *)
Definition nx (c : cfg) (u x : addr) : Prop := exists w, hp c u = Some (w, x).

(* [q] est le dernier nœud ou l'avant-dernier *)
Definition short (m : heap) (q : addr) : Prop :=
  exists w x, m q = Some (w, x) /\ (x <> 0 -> exists w', m x = Some (w', 0)).

(* queue lue [u] : tant que son suivant est nul, c'est encore la queue *)
Definition seen (c : cfg) (u : addr) : Prop :=
  exists w x, hp c u = Some (w, x) /\ (x = 0 -> tl c = u).

Definition tinv2 (c : cfg) (s : tstate) : Prop :=
  match s with
  | Run _ (EnN _ u) | Run _ (EnC _ u) => seen c u
  | Run _ (EnH _ u x) => nx c u x /\ x <> 0
  | Sw _ n u => nx c u n /\ n <> 0
  | _ => True
  end.

Record Inv2 (c : cfg) : Prop := {
  j_inv : Inv c;
  j_short : short (hp c) (tl c);
  j_th : forall t, tinv2 c (th c t) }.

(* ---------- Potentiel ---------- *)
Definition lag (m : heap) (q : addr) : nat := match m q with Some (_, x) => if Nat.eqb x 0 then 0 else 1 | None => 0 end.
Definition nxz (m : heap) (u : addr) : bool := match m u with Some (_, x) => Nat.eqb x 0 | None => false end.

(* tête [d], queue [q], tas [m] : nombre maximal de pas du fil sans point de linéarisation ni retour *)
Definition phi (d q : addr) (m : heap) (s : tstate) : nat :=
  match s with
  | Idle => 4 + 3 * lag m q
  | Run _ EnAlloc => 3 + 3 * lag m q
  | Run _ (EnT _) => 2 + 3 * lag m q
  | Run _ (EnN _ u) => if nxz m u then 1 else if Nat.eqb q u then 4 else 4 + 3 * lag m q
  | Run _ (EnC _ u) => if nxz m u then 0 else 3 + 3 * lag m q
  | Run _ (EnH _ u _) => if Nat.eqb q u then 3 else 3 + 3 * lag m q
  | Run _ DqH => 3
  | Run _ (DqN h) => if Nat.eqb d h then 2 else 6
  | Run _ (DqV h _) => if Nat.eqb d h then 1 else 5
  | Run _ (DqC h _ _) => if Nat.eqb d h then 0 else 4
  | Sw _ _ _ => 1
  | Rt _ _ => 0
  end.

Lemma lag_le m q : lag m q <= 1.
Proof. unfold lag. destruct (m q) as [[w x]|]; [destruct (Nat.eqb x 0)|]; lia. Qed.

Lemma phi_le d q m s : phi d q m s <= 7.
Proof.
  pose proof (lag_le m q). destruct s as [|o p|o n u|o r]; [| destruct p | |]; cbn [phi];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

(* ---------- Ce qu'un pas fait à la mémoire partagée ---------- *)
(* sans linéarisation : le tas ne fait que s'étendre, la tête est fixe, la queue avance au plus d'un nœud *)
Definition quiet (c c' : cfg) : Prop :=
  (forall a p, hp c a = Some p -> hp c' a = Some p) /\ hd c' = hd c /\
  (tl c' = tl c \/ exists x, nx c (tl c) x /\ x <> 0 /\ tl c' = x).
(* enfilage linéarisé : nœud [n] chaîné derrière la queue *)
Definition linked (c c' : cfg) : Prop :=
  exists u w n v, hp c u = Some (w, 0) /\ tl c = u /\ hp c' = hset (hp c) u (w, n) /\ n <> 0 /\ n <> u /\
                  hp c n = Some (v, 0) /\ tl c' = tl c.
(* défilage linéarisé : ni le tas ni la queue ne changent *)
Definition still (c c' : cfg) : Prop := hp c' = hp c /\ tl c' = tl c.

Lemma quiet_id c c' : hp c' = hp c -> hd c' = hd c -> tl c' = tl c -> quiet c c'.
Proof. intros A B C. split; [intros a p H; rewrite A; exact H | split; [exact B | left; exact C]]. Qed.

Lemma lag_ext (m m' : heap) q p : m q = Some p -> (forall a p, m a = Some p -> m' a = Some p) -> lag m' q = lag m q.
Proof. intros H M. unfold lag. rewrite H, (M _ _ H). reflexivity. Qed.

(* une avancée de la queue annule son retard : l'enfilage linéarisé est consommé *)
Lemma quiet_lag c c' : quiet c c' -> short (hp c) (tl c) ->
  (tl c' = tl c /\ lag (hp c') (tl c') = lag (hp c) (tl c)) \/ lag (hp c') (tl c') = 0.
Proof.
  intros (M & _ & [Ht | (x & [w Hx] & Nx & Ht)]) (w1 & x1 & Hq & Hs).
  - left. split; [exact Ht | rewrite Ht; exact (lag_ext _ _ _ _ Hq M)].
  - right. rewrite Hx in Hq. injection Hq as <- <-. destruct (Hs Nx) as [w' Hw'].
    unfold lag. rewrite Ht, (M _ _ Hw'). reflexivity.
Qed.

Lemma quiet_pres c c' : quiet c c' -> short (hp c) (tl c) ->
  short (hp c') (tl c') /\ (forall s, tinv2 c s -> tinv2 c' s).
Proof.
  intros (M & _ & Ht) (w1 & x1 & Hq & Hs). split.
  - destruct Ht as [Ht | (x & [w Hx] & Nx & Ht)].
    + exists w1, x1. rewrite Ht. split; [exact (M _ _ Hq)|]. intro N. destruct (Hs N) as [w' Hw']. exists w'. exact (M _ _ Hw').
    + rewrite Hx in Hq. injection Hq as <- <-. destruct (Hs Nx) as [w' Hw']. exists w', 0.
      rewrite Ht. split; [exact (M _ _ Hw') | intro N; contradiction].
  - assert (N : forall u x, nx c u x -> nx c' u x) by (intros u x [w H]; exists w; exact (M _ _ H)).
    assert (S : forall u, seen c u -> seen c' u).
    { intros u (w & x & Hu & He). exists w, x. split; [exact (M _ _ Hu)|]. intro Z.
      destruct Ht as [Ht | (y & [wy Hy] & Ny & _)]; [rewrite Ht; exact (He Z)|].
      rewrite (He Z), Hu in Hy. injection Hy as _ Hy. congruence. }
    intros s T. destruct s as [|o p|o n u|o r]; [exact T | destruct p; cbn [tinv2] in T |- *; try exact T; try (apply S; exact T)
      | cbn [tinv2] in T |- *; destruct T as [A B]; split; [exact (N _ _ A) | exact B] | exact T].
    destruct T as [A B]. split; [exact (N _ _ A) | exact B].
Qed.

Lemma linked_pres c c' : linked c c' ->
  short (hp c') (tl c') /\ (forall s, tinv2 c s -> tinv2 c' s).
Proof.
  intros (u & w & n & v & Hu & Hq & Hh & N0 & Nu & Hn & Ht).
  assert (K : forall a p, a <> u -> hp c a = Some p -> hp c' a = Some p).
  { intros a p Na H. rewrite Hh. unfold hset. destruct (Nat.eqb u a) eqn:Q; [apply Nat.eqb_eq in Q; congruence | exact H]. }
  assert (Hu' : hp c' u = Some (w, n)) by (rewrite Hh; unfold hset; rewrite Nat.eqb_refl; reflexivity).
  split.
  - exists w, n. rewrite Ht, Hq. split; [exact Hu'|]. intros _. exists v. exact (K _ _ Nu Hn).
  - assert (N : forall a x, x <> 0 -> nx c a x -> nx c' a x).
    { intros a x Nx [wa Ha]. exists wa. apply K; [|exact Ha]. intro Z; subst a. rewrite Hu in Ha. injection Ha as _ Ha. congruence. }
    assert (S : forall a, seen c a -> seen c' a).
    { intros a (wa & x & Ha & He). destruct (Nat.eq_dec a u) as [-> | Na].
      - exists w, n. split; [exact Hu' | intro Z; contradiction].
      - exists wa, x. split; [exact (K _ _ Na Ha) | rewrite Ht; exact He]. }
    intros s T. destruct s as [|o p|o a b|o r]; [exact T | destruct p; cbn [tinv2] in T |- *; try exact T; try (apply S; exact T)
      | cbn [tinv2] in T |- *; destruct T as [A B]; split; [exact (N _ _ B A) | exact B] | exact T].
    destruct T as [A B]. split; [exact (N _ _ B A) | exact B].
Qed.

(* un pas sans linéarisation n'augmente le potentiel d'aucun autre fil *)
Lemma phi_quiet c c' s : quiet c c' -> short (hp c) (tl c) -> tinv2 c s ->
  phi (hd c') (tl c') (hp c') s <= phi (hd c) (tl c) (hp c) s.
Proof.
  intros Q Sh T. pose proof (quiet_lag c c' Q Sh) as HL. destruct Q as (M & Hd & _). rewrite Hd.
  destruct s as [|o p|o n u|o r]; [cbn [phi]; destruct HL as [[_ ->] | ->]; lia | | cbn [phi]; lia | cbn [phi]; lia].
  destruct p as [|n|n u|n u|n u x| |h|h x|h x v]; cbn [phi tinv2] in T |- *; try lia.
  - destruct T as (w & x & Hu & _). unfold nxz. rewrite Hu, (M _ _ Hu). destruct (Nat.eqb x 0); [lia|].
    destruct HL as [[Ht ->] | ->]; [rewrite Ht; lia | destruct (Nat.eqb (tl c') u), (Nat.eqb (tl c) u); lia].
  - destruct T as (w & x & Hu & _). unfold nxz. rewrite Hu, (M _ _ Hu). destruct (Nat.eqb x 0); [lia|].
    destruct HL as [[_ ->] | ->]; lia.
  - destruct HL as [[Ht ->] | ->]; [rewrite Ht; lia | destruct (Nat.eqb (tl c') u), (Nat.eqb (tl c) u); lia].
Qed.

(* ---------- Un pas ---------- *)
Definition facts (c : cfg) (t : tid) (l : lab) (c' : cfg) : Prop :=
  who l = t /\ (forall u, u <> t -> th c' u = th c u) /\ tinv2 c' (th c' t) /\
  match l with
  | LLin _ _ _ => isdone (th c t) = false /\ isdone (th c' t) = true /\ (linked c c' \/ still c c')
  | LRet _ _ => quiet c c'
  | _ => quiet c c' /\ isdone (th c' t) = isdone (th c t) /\
         phi (hd c') (tl c') (hp c') (th c' t) < phi (hd c) (tl c) (hp c) (th c t)
  end.

Lemma upd_frame (f : tid -> tstate) t s u : u <> t -> upd f t s u = f u.
Proof. intro N. apply upd_other. apply Nat.eqb_neq. congruence. Qed.

Lemma step_facts c t i l c' : Inv2 c -> stepI c t i = Some (l, c') -> facts c t l c'.
Proof.
  intros J S. pose proof (j_inv c J) as I. pose proof (j_short c J) as Sh.
  pose proof (i_th c I t) as T. pose proof (j_th c J t) as T2.
  unfold facts, stepI in *.
  destruct (th c t) as [|[v|] [|n|n u|n u|n u x| |h|h x|h x v0]|o n u|o r] eqn:E; try discriminate S;
    cbn [tinv tinv2] in T, T2.
  - (* Idle *)
    injection S as <- <-. unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [destruct i; exact Logic.I|]. split; [apply quiet_id; reflexivity|].
    split; [destruct i; reflexivity|]. destruct i; cbn [start phi]; lia.
  - (* EnAlloc *)
    injection S as <- <-. cbn [who th hd tl hp]; rewrite upd_same.
    assert (M : forall a p, hp c a = Some p -> hset (hp c) (nxt c) (v, 0) a = Some p).
    { intros a p H. unfold hset. destruct (Nat.eqb (nxt c) a) eqn:Q; [|exact H].
      apply Nat.eqb_eq in Q. rewrite (i_fresh c I a) in H by lia. discriminate. }
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. split; [split; [exact M | split; [reflexivity | left; reflexivity]]|].
    split; [reflexivity|]. cbn [phi]. destruct Sh as (w & x & Hq & _). rewrite (lag_ext _ _ _ _ Hq M). lia.
  - (* EnT *)
    injection S as <- <-. unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    destruct Sh as (w & x & Hq & _).
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exists w, x; split; [exact Hq | intros _; reflexivity]|]. split; [apply quiet_id; reflexivity|].
    split; [reflexivity|]. cbn [phi]. unfold nxz, lag. rewrite Hq, Nat.eqb_refl. destruct (Nat.eqb x 0); lia.
  - (* EnN *)
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate]. injection S as <- <-.
    unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    destruct (Nat.eqb x 0) eqn:Q.
    + split; [exact T2|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
      cbn [phi]. unfold nxz. rewrite Hu, Q. lia.
    + split; [split; [exists w; exact Hu | apply Nat.eqb_neq; exact Q]|].
      split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
      cbn [phi]. unfold nxz. rewrite Hu, Q. destruct (Nat.eqb (tl c) u); lia.
  - (* EnC *)
    destruct T as (A & B & C).
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q; injection S as <- <-.
    + apply Nat.eqb_eq in Q; subst x. cbn [who th hd tl hp]; rewrite upd_same.
      assert (Hq : tl c = u).
      { destruct T2 as (w' & x' & H' & He). rewrite Hu in H'. injection H' as <- <-. exact (He eq_refl). }
      assert (N0 : n <> 0) by (intro; subst n; rewrite (i_null c I) in A; discriminate).
      assert (Nu : n <> u) by (intro; subst n; exact (B C)).
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [split; [exists w; cbn [hp]; unfold hset; rewrite Nat.eqb_refl; reflexivity | exact N0]|].
      split; [reflexivity|]. split; [reflexivity|].
      left. exists u, w, n, v. cbn [hp tl]. repeat (split; [first [exact Hu | exact Hq | exact N0 | exact Nu | exact A | reflexivity]|]).
      reflexivity.
    + unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [exact Logic.I|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
      cbn [phi]. unfold nxz. rewrite Hu, Q. lia.
  - (* EnH : CAS d'aide sur la queue *)
    injection S as <- <-. cbn [who th hd tl hp]; rewrite upd_same.
    destruct T2 as [[w Hu] Nx].
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. split.
    + split; [intros a p H; exact H|]. split; [reflexivity|]. cbn [tl].
      destruct (Nat.eqb (tl c) u) eqn:Q; [|left; reflexivity].
      apply Nat.eqb_eq in Q. right. exists x. split; [exists w; rewrite Q; exact Hu | split; [exact Nx | reflexivity]].
    + split; [reflexivity|]. cbn [phi]. destruct (Nat.eqb (tl c) u) eqn:Q; [|lia].
      apply Nat.eqb_eq in Q. destruct Sh as (w1 & x1 & Hq & Hs). rewrite Q, Hu in Hq. injection Hq as <- <-.
      destruct (Hs Nx) as [w' Hw']. unfold lag. rewrite Hw'. cbn [Nat.eqb]. lia.
  - (* DqH *)
    injection S as <- <-. unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
    cbn [phi]. rewrite Nat.eqb_refl. lia.
  - (* DqN *)
    destruct (hp c h) as [[w x]|] eqn:Hh; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q; injection S as <- <-.
    + cbn [who th hd tl hp]; rewrite upd_same.
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [exact Logic.I|]. split; [reflexivity|]. split; [reflexivity|]. right. split; reflexivity.
    + unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [exact Logic.I|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
      cbn [phi]. destruct (Nat.eqb (hd c) h); lia.
  - (* DqV *)
    destruct (hp c x) as [[v1 y1]|]; [|discriminate]. injection S as <- <-.
    unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
    cbn [phi]. destruct (Nat.eqb (hd c) h); lia.
  - (* DqC *)
    destruct (Nat.eqb (hd c) h) eqn:Q; injection S as <- <-.
    + cbn [who th hd tl hp]; rewrite upd_same.
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [exact Logic.I|]. split; [reflexivity|]. split; [reflexivity|]. right. split; reflexivity.
    + unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
      split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
      split; [exact Logic.I|]. split; [apply quiet_id; reflexivity|]. split; [reflexivity|].
      cbn [phi]. rewrite Q. lia.
  - (* Sw : le fil avance la queue après son propre enfilage *)
    injection S as <- <-. cbn [who th hd tl hp]; rewrite upd_same.
    destruct T2 as [[w Hu] Nx].
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. split.
    + split; [intros a p H; exact H|]. split; [reflexivity|]. cbn [tl].
      destruct (Nat.eqb (tl c) u) eqn:Q; [|left; reflexivity].
      apply Nat.eqb_eq in Q. right. exists n. split; [exists w; rewrite Q; exact Hu | split; [exact Nx | reflexivity]].
    + split; [reflexivity|]. cbn [phi]. lia.
  - (* Rt *)
    injection S as <- <-. unfold setth; cbn [who th hd tl hp]; rewrite upd_same.
    split; [reflexivity|]. split; [intros; apply upd_frame; assumption|].
    split; [exact Logic.I|]. apply quiet_id; reflexivity.
Qed.

(* ---------- L'invariant de queue sur toute exécution ---------- *)
Lemma inv2_init : Inv2 init.
Proof.
  constructor.
  - exact inv_init.
  - exists 0, 0. split; [reflexivity | intro N; contradiction].
  - intro t; exact Logic.I.
Qed.

Lemma inv2_step c t i l c' : Inv2 c -> stepI c t i = Some (l, c') -> Inv2 c'.
Proof.
  intros J H. pose proof (j_short c J) as Sh.
  destruct (step_facts c t i l c' J H) as (_ & O & T & F).
  assert (P : short (hp c') (tl c') /\ (forall s, tinv2 c s -> tinv2 c' s)).
  { destruct l as [a b | a b d | a b | a].
    - destruct F as [Q _]. exact (quiet_pres _ _ Q Sh).
    - destruct F as (_ & _ & [L | [Hh Ht]]); [exact (linked_pres _ _ L)|].
      split; [rewrite Hh, Ht; exact Sh|].
      intros s Ts. destruct s as [|o p|o n u|o r]; [exact Ts | destruct p | | exact Ts];
        unfold tinv2, seen, nx in Ts |- *; rewrite ?Hh, ?Ht; exact Ts.
    - exact (quiet_pres _ _ F Sh).
    - destruct F as [Q _]. exact (quiet_pres _ _ Q Sh). }
  destruct P as [P1 P2]. constructor.
  - exact (proj1 (stepI_spec c t i l c' (j_inv c J) H)).
  - exact P1.
  - intro u. destruct (Nat.eq_dec u t) as [-> | N]; [exact T | rewrite (O u N); apply P2; exact (j_th c J u)].
Qed.

Theorem inv2_run ls c : run ls c -> Inv2 c.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [exact inv2_init|].
  destruct St as (t & i & H); exact (inv2_step c t i l c' IH H).
Qed.

(* la queue est en retard d'au plus un nœud *)
Theorem tail_lags_at_most_one ls c : run ls c -> short (hp c) (tl c).
Proof. intro R. exact (j_short c (inv2_run ls c R)). Qed.

(* ---------- Segments de [nb] fils ---------- *)
Inductive seg (nb : nat) : cfg -> list lab -> cfg -> Prop :=
| seg_nil c : seg nb c [] c
| seg_cons c l c' ls c'' : (exists t i, t < nb /\ stepI c t i = Some (l, c')) -> seg nb c' ls c'' -> seg nb c (l :: ls) c''.

(* (a) sans retour d'opération, chaque fil linéarise au plus une fois *)
Definition pending (nb : nat) (c : cfg) : nat := Progress.sumf (fun u => if isdone (th c u) then 0 else 1) nb.

Lemma pending_step nb c l c' t i : Inv2 c -> t < nb -> stepI c t i = Some (l, c') -> isret l = false ->
  (if islin l then 1 else 0) + pending nb c' <= pending nb c.
Proof.
  intros J Ht H NR. destruct (step_facts c t i l c' J H) as (_ & O & _ & F). unfold pending.
  destruct l as [a b | a b d | a b | a]; cbn [isret islin] in *; try discriminate NR.
  2: { destruct F as (D1 & D2 & _). rewrite Nat.add_comm.
       apply (Progress.sumf_one (fun u => if isdone (th c u) then 0 else 1)
                (fun u => if isdone (th c' u) then 0 else 1) nb t 1 Ht).
       - intros u _ N. cbn beta. rewrite (O u N). lia.
       - cbn beta. rewrite D1, D2. lia. }
  all: destruct F as (_ & D & _); cbn [Nat.add];
    pose proof (Progress.sumf_mono (fun u => if isdone (th c u) then 0 else 1)
                  (fun u => if isdone (th c' u) then 0 else 1) nb 0) as M;
    rewrite Nat.mul_0_r, Nat.add_0_r in M; apply M; intros u _;
    (destruct (Nat.eq_dec u t) as [-> | N]; [rewrite D | rewrite (O u N)]); lia.
Qed.

Theorem lin_bound nb c ls c' : Inv2 c -> seg nb c ls c' -> existsb isret ls = false -> length (filter islin ls) <= nb.
Proof.
  intros J S NR.
  assert (B : length (filter islin ls) + pending nb c' <= pending nb c).
  { clear -J S NR. induction S as [c | c l c' ls c'' (t & i & Ht & H) S IH]; [simpl; lia|].
    simpl in NR; apply orb_false_iff in NR as [N1 N2].
    pose proof (pending_step nb c l c' t i J Ht H N1) as P.
    pose proof (IH (inv2_step _ _ _ _ _ J H) N2). simpl. destruct (islin l); simpl; lia. }
  assert (P : pending nb c <= nb * 1).
  { unfold pending. apply Progress.sumf_le. intros u _. destruct (isdone (th c u)); lia. }
  lia.
Qed.

(* (b) poids d'un fil : [7 nb] tant que son opération n'est pas linéarisée, plus son potentiel *)
Definition gw (nb : nat) (c : cfg) (s : tstate) : nat := (if isdone s then 0 else 7 * nb) + phi (hd c) (tl c) (hp c) s.
Definition W (nb : nat) (c : cfg) : nat := Progress.sumf (fun u => gw nb c (th c u)) nb.

Lemma sumf_jump g g' n t d e : t < n -> g' t + d <= g t -> (forall u, u < n -> u <> t -> g' u <= g u + e) ->
  Progress.sumf g' n + d <= Progress.sumf g n + e * (n - 1).
Proof.
  induction n as [|m IH]; intros Ht H0 H1; [lia|]. simpl.
  destruct (Nat.eq_dec m t) as [-> | Hne].
  - assert (M : Progress.sumf g' t <= Progress.sumf g t + t * e).
    { apply Progress.sumf_mono; intros u Hu; apply H1; lia. }
    nia.
  - assert (Hlt : t < m) by lia.
    pose proof (IH Hlt H0 (fun u Hu Hn => H1 u (Nat.lt_lt_succ_r _ _ Hu) Hn)).
    pose proof (H1 m (Nat.lt_succ_diag_r m) Hne). nia.
Qed.

Lemma W_step nb c l c' t i : Inv2 c -> t < nb -> stepI c t i = Some (l, c') -> isret l = false -> W nb c' + 1 <= W nb c.
Proof.
  intros J Ht H NR. destruct (step_facts c t i l c' J H) as (_ & O & _ & F). unfold W.
  destruct l as [a b | a b d | a b | a]; cbn [isret] in NR; try discriminate NR.
  2: { destruct F as (D1 & D2 & _).
       assert (R : Progress.sumf (fun u => gw nb c' (th c' u)) nb + (7 * nb - 1)
                   <= Progress.sumf (fun u => gw nb c (th c u)) nb + 7 * (nb - 1)); [|lia].
       apply (sumf_jump (fun u => gw nb c (th c u)) (fun u => gw nb c' (th c' u)) nb t (7 * nb - 1) 7 Ht).
       - cbn beta. unfold gw. rewrite D1, D2.
         assert (P : phi (hd c') (tl c') (hp c') (th c' t) <= 1).
         { destruct (th c' t); try discriminate D2; cbn [phi]; lia. }
         lia.
       - intros u _ N. cbn beta. rewrite (O u N). unfold gw.
         pose proof (phi_le (hd c') (tl c') (hp c') (th c u)). lia. }
  all: destruct F as (Q & D & P);
    apply (Progress.sumf_one (fun u => gw nb c (th c u)) (fun u => gw nb c' (th c' u)) nb t 1 Ht);
    [ intros u _ N; cbn beta; rewrite (O u N); unfold gw;
      pose proof (phi_quiet c c' (th c u) Q (j_short c J) (j_th c J u)); lia
    | cbn beta; unfold gw; rewrite D; lia ].
Qed.

(* tout pas qui ne rend pas de résultat fait baisser strictement le poids total *)
Theorem W_descent nb c ls c' : Inv2 c -> seg nb c ls c' -> existsb isret ls = false -> length ls + W nb c' <= W nb c.
Proof.
  intros J S; revert J; induction S as [c | c l c' ls c'' (t & i & Ht & H) S IH]; intros J NR; [simpl; lia|].
  simpl in NR; apply orb_false_iff in NR as [N1 N2].
  pose proof (W_step nb c l c' t i J Ht H N1). pose proof (IH (inv2_step _ _ _ _ _ J H) N2). simpl; lia.
Qed.

Lemma W_le nb c : W nb c <= nb * (7 * nb + 7).
Proof.
  unfold W; apply Progress.sumf_le; intros u _; unfold gw.
  pose proof (phi_le (hd c) (tl c) (hp c) (th c u)). destruct (isdone (th c u)); lia.
Qed.

(* depuis tout état accessible, sans retour d'opération, un segment de [nb] fils a au plus [7 nb (nb + 1)] pas *)
Theorem no_return_bound nb ls0 c ls c' : run ls0 c -> seg nb c ls c' -> existsb isret ls = false ->
  length ls <= 7 * nb * (nb + 1).
Proof.
  intros R S NR. pose proof (W_descent nb c ls c' (inv2_run _ _ R) S NR). pose proof (W_le nb c). nia.
Qed.

(* progression : dans un segment de plus de [7 nb (nb + 1)] pas, une opération au moins rend son résultat *)
Corollary some_op_returns nb ls0 c ls c' : run ls0 c -> seg nb c ls c' -> 7 * nb * (nb + 1) < length ls ->
  existsb isret ls = true.
Proof.
  intros R S H; destruct (existsb isret ls) eqn:E; [reflexivity|].
  pose proof (no_return_bound nb ls0 c ls c' R S E); lia.
Qed.

(* (c) absence de blocage *)
Lemma inv_not_blocked c t i : Inv c -> exists l c', stepI c t i = Some (l, c').
Proof.
  intro I. pose proof (i_th c I t) as T. unfold stepI.
  destruct (th c t) as [|[v|] [|n|n u|n u|n u x| |h|h x|h x v0]|o n u|o r]; cbn [tinv] in T; try contradiction;
    try (eexists; eexists; reflexivity).
  - destruct T as (_ & _ & C). destruct (Linked_in _ _ _ (i_ns c I) C) as [[w y] Hu]. rewrite Hu.
    eexists; eexists; reflexivity.
  - destruct T as (_ & _ & C). destruct (Linked_in _ _ _ (i_ns c I) C) as [[w y] Hu]. rewrite Hu.
    destruct (Nat.eqb y 0); eexists; eexists; reflexivity.
  - destruct (Linked_in _ _ _ (i_ns c I) (Before_in _ _ T)) as [[w y] Hh]. rewrite Hh.
    destruct (Nat.eqb y 0); eexists; eexists; reflexivity.
  - destruct T as (_ & _ & _ & (y & Hy)). rewrite Hy. eexists; eexists; reflexivity.
  - destruct (Nat.eqb (hd c) h); eexists; eexists; reflexivity.
Qed.

Theorem never_blocked ls c t i : run ls c -> exists l c', stepI c t i = Some (l, c').
Proof. intro R. exact (inv_not_blocked c t i (inv_run _ _ R)). Qed.

(* tout ordonnancement (suite de fils, avec l'opération à appeler) s'exécute *)
Lemma every_schedule_runs nb (sched : list (tid * op)) c : Inv2 c -> Forall (fun p => fst p < nb) sched ->
  exists ls c', seg nb c ls c' /\ map who ls = map fst sched.
Proof.
  revert c; induction sched as [|[t i] r IH]; intros c J F.
  - exists [], c. split; [constructor | reflexivity].
  - inversion F as [|? ? Ht F']; subst. cbn [fst] in Ht.
    destruct (inv_not_blocked c t i (j_inv c J)) as (l & c1 & H).
    destruct (IH c1 (inv2_step _ _ _ _ _ J H) F') as (ls & c' & S & M).
    exists (l :: ls), c'. split; [econstructor; [exists t, i; split; [exact Ht | exact H] | exact S]|].
    cbn [map fst]. rewrite M. destruct (step_facts c t i l c1 J H) as (Hw & _). rewrite Hw. reflexivity.
Qed.

(* sans verrou : depuis tout état accessible, tout ordonnancement de plus de [7 nb (nb + 1)] pas s'exécute en entier et
   voit une opération se terminer *)
Theorem lock_free nb ls0 c (sched : list (tid * op)) : run ls0 c -> Forall (fun p => fst p < nb) sched ->
  7 * nb * (nb + 1) < length sched ->
  exists ls c', seg nb c ls c' /\ map who ls = map fst sched /\ existsb isret ls = true.
Proof.
  intros R F L. destruct (every_schedule_runs nb sched c (inv2_run _ _ R) F) as (ls & c' & S & M).
  exists ls, c'. split; [exact S|]. split; [exact M|].
  apply (some_op_returns nb ls0 c ls c' R S).
  apply (f_equal (@length _)) in M. rewrite !length_map in M. lia.
Qed.

Print Assumptions tail_lags_at_most_one.
Print Assumptions lin_bound.
Print Assumptions no_return_bound.
Print Assumptions some_op_returns.
Print Assumptions never_blocked.
Print Assumptions lock_free.
