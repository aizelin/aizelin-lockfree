(* Progression (absence de blocage) de la pile de Treiber : potentiel borné, sans axiome.
   Un fil dont le CAS échoue a été gêné par une opération concurrente linéarisée entre-temps ; on le mesure par un
   potentiel [phi] qui décroît à chaque pas d'un fil tant que la tête [hd] ne change pas (donc tant qu'aucune opération
   n'est linéarisée), et que les points de linéarisation seuls peuvent faire remonter chez les autres fils.
   Résultats : (a) sans point de linéarisation, un fil fait au plus 4 pas ; (b) un fil qui fait plus de 4 pas dans un segment
   voit un point de linéarisation dans ce segment ; (c) pour [nb] fils, tout segment sans retour d'opération a au plus
   [4 nb (nb + 1)] pas : une opération au moins se termine. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinLockfree Require Import Treiber.

Definition who (l : lab) : tid := match l with LCall t _ | LLin t _ _ | LRet t _ | LTau t => t end.
Definition islin (l : lab) : bool := match l with LLin _ _ _ => true | _ => false end.
Definition isret (l : lab) : bool := match l with LRet _ _ => true | _ => false end.
Definition isrt (s : tstate) : bool := match s with Rt _ _ => true | _ => false end.

(* potentiel d'un fil, pour la tête courante [h] : nombre maximal de pas que le fil peut faire sans point de linéarisation *)
Definition phi (h : addr) (s : tstate) : nat :=
  match s with
  | Rt _ _ => 4
  | Idle => 3
  | Run _ PuLoad => 2
  | Run _ (PuAlloc a) => if Nat.eqb h a then 1 else 4
  | Run _ (PuCas _ a) => if Nat.eqb h a then 0 else 3
  | Run _ PoLoad => 2
  | Run _ (PoRead a) => if Nat.eqb h a then 1 else 4
  | Run _ (PoCas a _ _) => if Nat.eqb h a then 0 else 3
  end.

Lemma phi_le h s : phi h s <= 4.
Proof. destruct s as [|o p|o r]; [simpl; lia | | simpl; lia]. destruct p; simpl; try lia; destruct (Nat.eqb h _); lia. Qed.

(* ce que fait un pas : fil, états des autres fils, tête, potentiel *)
Lemma step_facts c t i l c' : stepI c t i = Some (l, c') ->
  who l = t /\ (forall u, u <> t -> th c' u = th c u) /\
  match l with
  | LLin _ _ _ => isrt (th c t) = false /\ isrt (th c' t) = true
  | LRet _ _ => hd c' = hd c /\ isrt (th c t) = true /\ isrt (th c' t) = false /\ phi (hd c) (th c' t) < phi (hd c) (th c t)
  | _ => hd c' = hd c /\ isrt (th c t) = false /\ isrt (th c' t) = false /\ phi (hd c) (th c' t) < phi (hd c) (th c t)
  end.
Proof.
  intro S. unfold stepI in S.
  destruct (th c t) as [|[v|] p|o r] eqn:E; [| destruct p | destruct p |];
    try discriminate;
    try (destruct (Nat.eqb (hd c) _) eqn:Q);
    try (destruct (hp c _) as [[? ?]|]);
    try discriminate;
    injection S as <- <-;
    (split; [reflexivity|]); (split; [intros u Hu; unfold setth, linth; cbn [th]; rewrite upd_other by (apply Nat.eqb_neq; congruence); reflexivity|]);
    unfold setth, linth; cbn [th hd]; rewrite upd_same; try rewrite E;
    cbn [phi isrt]; rewrite ?Nat.eqb_refl, ?Q; repeat split; auto;
    try (destruct i; cbn; lia); try (destruct (Nat.eqb (hd c) _); lia).
Qed.

(* segment d'exécution de [nb] fils (numérotés 0..nb-1), à partir d'une configuration quelconque *)
Inductive seg (nb : nat) : cfg -> list lab -> cfg -> Prop :=
| seg_nil c : seg nb c [] c
| seg_cons c l c' ls c'' : (exists t i, t < nb /\ stepI c t i = Some (l, c')) -> seg nb c' ls c'' -> seg nb c (l :: ls) c''.

Definition count_who (t : tid) (ls : list lab) : nat := length (filter (fun l => Nat.eqb (who l) t) ls).

(* (a) sans point de linéarisation, le potentiel d'un fil décroît d'au moins son nombre de pas *)
Theorem phi_descent nb c ls c' : seg nb c ls c' -> existsb islin ls = false ->
  forall u, count_who u ls + phi (hd c') (th c' u) <= phi (hd c) (th c u).
Proof.
  intro S; induction S as [c | c l c' ls c'' (t & i & _ & H) S IH]; intros NL u.
  - unfold count_who; simpl; lia.
  - simpl in NL. apply orb_false_iff in NL as [NL1 NL2]. specialize (IH NL2 u).
    destruct (step_facts c t i l c' H) as (W & O & F).
    unfold count_who in *; simpl.
    destruct l as [a b | a b d | a b | a]; try discriminate NL1; cbn [who] in W; subst a;
      cbn [islin] in *; destruct F as (Hh & _ & _ & Hp); rewrite Hh in IH;
      destruct (Nat.eqb t u) eqn:Q.
    all: first [ apply Nat.eqb_eq in Q; subst u; cbn [who] ; rewrite Nat.eqb_refl; simpl; lia
               | rewrite (O u ltac:(intro X; subst; rewrite Nat.eqb_refl in Q; discriminate)) in IH; cbn [who]; rewrite Q; lia ].
Qed.

(* (a) corollaire : au plus 4 pas par fil sans point de linéarisation *)
Corollary at_most_4_steps nb c ls c' : seg nb c ls c' -> existsb islin ls = false -> forall u, count_who u ls <= 4.
Proof. intros S NL u; pose proof (phi_descent nb c ls c' S NL u); pose proof (phi_le (hd c) (th c u)); lia. Qed.

(* (b) un fil qui fait plus de 4 pas dans un segment y voit un point de linéarisation : une opération est passée *)
Corollary busy_thread_lin nb c ls c' u : seg nb c ls c' -> 4 < count_who u ls -> existsb islin ls = true.
Proof.
  intros S H; destruct (existsb islin ls) eqn:E; [reflexivity|].
  pose proof (at_most_4_steps nb c ls c' S E u); lia.
Qed.

(* (c) borne globale : poids d'un fil = 0 s'il n'a plus qu'à rendre son résultat, sinon 4 nb + phi *)
Definition gw (nb : nat) (h : addr) (s : tstate) : nat := if isrt s then 0 else 4 * nb + phi h s.

Fixpoint sumf (g : nat -> nat) (n : nat) : nat := match n with 0 => 0 | S m => sumf g m + g m end.

Definition W (nb : nat) (c : cfg) : nat := sumf (fun u => gw nb (hd c) (th c u)) nb.

Lemma sumf_mono g g' n d : (forall u, u < n -> g' u <= g u + d) -> sumf g' n <= sumf g n + n * d.
Proof.
  induction n as [|m IH]; intro H; simpl; [lia|].
  pose proof (IH (fun u Hu => H u (Nat.lt_lt_succ_r _ _ Hu))). pose proof (H m (Nat.lt_succ_diag_r m)). lia.
Qed.

Lemma sumf_one g g' n t d : t < n -> (forall u, u < n -> u <> t -> g' u <= g u) -> g' t + d <= g t ->
  sumf g' n + d <= sumf g n.
Proof.
  induction n as [|m IH]; intros Ht H1 H2; [lia|]. simpl.
  destruct (Nat.eq_dec m t) as [-> | Hne].
  - assert (M : sumf g' t <= sumf g t + t * 0).
    { apply sumf_mono; intros u Hu; assert (u <> t) by lia; pose proof (H1 u ltac:(lia) H); lia. }
    lia.
  - assert (Hlt : t < m) by lia.
    pose proof (IH Hlt (fun u Hu Hn => H1 u (Nat.lt_lt_succ_r _ _ Hu) Hn) H2).
    pose proof (H1 m (Nat.lt_succ_diag_r m) Hne). lia.
Qed.

(* un pas linéarisant : le fil [t] tombe à 0 depuis au moins [K], les autres montent d'au plus 4 *)
Lemma sumf_lin g g' n t K : t < n -> g' t = 0 -> K <= g t -> (forall u, u < n -> u <> t -> g' u <= g u + 4) ->
  sumf g' n + K <= sumf g n + 4 * (n - 1).
Proof.
  induction n as [|m IH]; intros Ht H0 HK H1; [lia|]. simpl.
  destruct (Nat.eq_dec m t) as [-> | Hne].
  - assert (M : sumf g' t <= sumf g t + t * 4).
    { apply sumf_mono; intros u Hu; pose proof (H1 u ltac:(lia) ltac:(lia)); lia. }
    rewrite H0. lia.
  - assert (Hlt : t < m) by lia.
    pose proof (IH Hlt H0 HK (fun u Hu Hn => H1 u (Nat.lt_lt_succ_r _ _ Hu) Hn)).
    pose proof (H1 m (Nat.lt_succ_diag_r m) Hne). lia.
Qed.

Lemma W_step nb c l c' t i : t < nb -> stepI c t i = Some (l, c') -> isret l = false -> W nb c' + 1 <= W nb c.
Proof.
  intros Ht H NR. destruct (step_facts c t i l c' H) as (Hw & O & F).
  unfold W.
  destruct l as [a b | a b d | a b | a]; cbn [who] in Hw; subst a; cbn [isret] in NR; try discriminate NR.
  - (* appel *)
    destruct F as (Hh & F1 & F2 & F3);
    apply (sumf_one (fun u => gw nb (hd c) (th c u)) (fun u => gw nb (hd c') (th c' u)) nb t 1 Ht);
    [ intros u Hu Hn'; cbn beta; rewrite (O u Hn'), Hh; lia
    | cbn beta; unfold gw; rewrite F1, F2, Hh; cbn iota; lia ].
  - (* point de linéarisation *)
    destruct F as [F1 F2].
    assert (Hn : 1 <= nb) by lia.
    assert (R : sumf (fun u => gw nb (hd c') (th c' u)) nb + 4 * nb <= sumf (fun u => gw nb (hd c) (th c u)) nb + 4 * (nb - 1)).
    { apply (sumf_lin (fun u => gw nb (hd c) (th c u)) (fun u => gw nb (hd c') (th c' u)) nb t (4 * nb) Ht).
      - cbn beta; unfold gw; destruct (isrt (th c' t)); [reflexivity | discriminate F2].
      - cbn beta; unfold gw; destruct (isrt (th c t)); [discriminate F1 | lia].
      - intros u Hu Hn'; cbn beta; rewrite (O u Hn'); unfold gw; destruct (isrt (th c u));
          [lia | pose proof (phi_le (hd c') (th c u)); pose proof (phi_le (hd c) (th c u)); lia]. }
    lia.
  - (* pas interne *)
    destruct F as (Hh & F1 & F2 & F3);
    apply (sumf_one (fun u => gw nb (hd c) (th c u)) (fun u => gw nb (hd c') (th c' u)) nb t 1 Ht);
    [ intros u Hu Hn'; cbn beta; rewrite (O u Hn'), Hh; lia
    | cbn beta; unfold gw; rewrite F1, F2, Hh; cbn iota; lia ].
Qed.

(* (c) tout pas qui ne rend pas de résultat fait baisser strictement le poids total *)
Theorem W_descent nb c ls c' : seg nb c ls c' -> existsb isret ls = false -> length ls + W nb c' <= W nb c.
Proof.
  intro S; induction S as [c | c l c' ls c'' (t & i & Ht & H) S IH]; intro NR; [simpl; lia|].
  simpl in NR; apply orb_false_iff in NR as [N1 N2].
  pose proof (W_step nb c l c' t i Ht H N1). pose proof (IH N2). simpl; lia.
Qed.

Lemma sumf_le g n B : (forall u, u < n -> g u <= B) -> sumf g n <= n * B.
Proof.
  induction n as [|m IH]; intro H; simpl; [lia|].
  pose proof (IH (fun u Hu => H u (Nat.lt_lt_succ_r _ _ Hu))). pose proof (H m (Nat.lt_succ_diag_r m)). nia.
Qed.

Lemma W_le nb c : W nb c <= nb * (4 * nb + 4).
Proof.
  unfold W; apply sumf_le; intros u _; unfold gw; destruct (isrt (th c u)); [lia|].
  pose proof (phi_le (hd c) (th c u)); lia.
Qed.

(* sans retour d'opération, un segment de [nb] fils a au plus [4 nb (nb + 1)] pas *)
Theorem no_return_bound nb c ls c' : seg nb c ls c' -> existsb isret ls = false -> length ls <= 4 * nb * (nb + 1).
Proof.
  intros S NR; pose proof (W_descent nb c ls c' S NR); pose proof (W_le nb c); nia.
Qed.

(* progression : dans un segment de plus de [4 nb (nb + 1)] pas, une opération au moins rend son résultat *)
Corollary some_op_returns nb c ls c' : seg nb c ls c' -> 4 * nb * (nb + 1) < length ls -> existsb isret ls = true.
Proof.
  intros S H; destruct (existsb isret ls) eqn:E; [reflexivity|].
  pose proof (no_return_bound nb c ls c' S E); lia.
Qed.

(* ---------- Absence de blocage ---------- *)
(* Sans cette partie, les bornes ci-dessus sont vraies aussi d'une pile dont un fil ne peut plus avancer : elles
   ne comptent que des pas exécutés.  Invariant supplémentaire : le noeud qu'un pop va lire est alloué. *)
Definition loaded (c : cfg) : Prop := forall t h, th c t = Run Pop (PoRead h) -> hp c h <> None.

Lemma loaded_step c t i l c' : Inv c -> loaded c -> stepI c t i = Some (l, c') -> loaded c'.
Proof.
  intros I L S u h E.
  destruct (stepI_spec c t i l c' I S) as (_ & _ & _ & Hh).
  destruct (step_facts c t i l c' S) as (_ & O & _).
  assert (M : forall a, hp c a <> None -> hp c' a <> None).
  { intros a Ha. destruct Hh as [Hh|Hh]; rewrite Hh; [exact Ha|].
    unfold hset. destruct (Nat.eqb (nxt c) a) eqn:Q; [discriminate|exact Ha]. }
  apply M. destruct (Nat.eq_dec u t) as [->|Hu].
  2:{ apply (L u). rewrite <- (O u Hu). exact E. }
  unfold stepI in S.
  destruct (th c t) as [|[v|] [|a|n a| |a|a v0 nx]|o r] eqn:Et; try discriminate;
    try (destruct (hp c a) as [[? ?]|]); try discriminate;
    try (destruct (Nat.eqb (hd c) _) eqn:Q);
    injection S as <- <-; unfold setth, linth in E; cbn [th] in E; rewrite upd_same in E; try discriminate.
  - destruct i; discriminate.
  - injection E as <-. apply Nat.eqb_neq in Q.
    pose proof (i_stk c I) as K. inversion K as [E0|a v nx l0 Ha Hp Hs E0]; [congruence|]. rewrite Hp. discriminate.
Qed.

Lemma loaded_run ls c : run ls c -> loaded c.
Proof.
  intro R; induction R as [| ls c l c' R IH (t & i & H)].
  - intros t h E. discriminate.
  - exact (loaded_step c t i l c' (inv_run _ _ R) IH H).
Qed.

(* depuis tout état accessible, chaque fil a un pas activé *)
Theorem never_blocked ls c t i : run ls c -> exists l c', stepI c t i = Some (l, c') /\ who l = t.
Proof.
  intro R. pose proof (inv_run _ _ R) as I. pose proof (loaded_run _ _ R) as L.
  assert (G : exists l c', stepI c t i = Some (l, c')).
  { pose proof (i_th c I t) as T. unfold stepI.
    destruct (th c t) as [|[v|] [|a|n a| |a|a v0 nx]|o r] eqn:E; simpl in T; try contradiction;
      try (destruct (Nat.eqb (hd c) _)); try (eexists; eexists; reflexivity).
    destruct (hp c a) as [[? ?]|] eqn:P; [eexists; eexists; reflexivity|].
    exfalso. exact (L t a E P). }
  destruct G as (l & c' & G). exists l, c'. split; [exact G|]. exact (proj1 (step_facts c t i l c' G)).
Qed.

(* tout ordonnancement (suite de fils, avec l'opération à appeler) s'exécute *)
Lemma every_schedule_runs nb (sched : list (tid * op)) : forall ls0 c, run ls0 c ->
  Forall (fun p => fst p < nb) sched -> exists ls c', seg nb c ls c' /\ map who ls = map fst sched.
Proof.
  induction sched as [|[t i] r IH]; intros ls0 c R F.
  - exists [], c. split; [constructor|reflexivity].
  - inversion F as [|x y Ht Hr]; subst. simpl in Ht.
    destruct (never_blocked ls0 c t i R) as (l & c1 & S & Hw).
    assert (R1 : run (ls0 ++ [l]) c1) by (econstructor; [exact R|exists t, i; exact S]).
    destruct (IH _ _ R1 Hr) as (ls & c' & Sg & M).
    exists (l :: ls), c'. split.
    + econstructor; [exists t, i; split; [exact Ht|exact S]|exact Sg].
    + simpl. rewrite Hw, M. reflexivity.
Qed.

(* sans verrou : tout ordonnancement assez long de [nb] fils s'exécute en entier et voit une opération se terminer *)
Theorem lock_free nb ls0 c (sched : list (tid * op)) : run ls0 c -> Forall (fun p => fst p < nb) sched ->
  4 * nb * (nb + 1) < length sched ->
  exists ls c', seg nb c ls c' /\ map who ls = map fst sched /\ existsb isret ls = true.
Proof.
  intros R F L. destruct (every_schedule_runs nb sched ls0 c R F) as (ls & c' & S & M).
  exists ls, c'. split; [exact S|]. split; [exact M|].
  apply (some_op_returns nb c ls c' S).
  apply (f_equal (@length _)) in M. rewrite !length_map in M. lia.
Qed.

Print Assumptions phi_descent.
Print Assumptions busy_thread_lin.
Print Assumptions no_return_bound.
Print Assumptions some_op_returns.
Print Assumptions never_blocked.
Print Assumptions lock_free.
