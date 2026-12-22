(* Progression de la file SPSC : sans attente (wait-free), sans axiome.
   (a) Borne : dans tout segment d'exécution, depuis une configuration quelconque, un fil dont une opération est en
   cours fait au plus 4 pas sans la voir retourner (le 5e est au plus tard le retour) ; 5 pas en comptant l'appel
   d'un fil au repos.  La borne ne dépend ni de l'autre fil ni de la capacité [N].
   (b) Absence de blocage : depuis tout état accessible, chaque fil a un pas activé.  La borne (a) n'est donc pas
   atteinte par arrêt du fil : seul, il mène son opération au retour. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinLockfree Require Import Spsc.

Definition who (l : lab) : role := match l with LCall t _ | LLin t _ _ | LRet t _ | LTau t => t end.
Definition isret (l : lab) : bool := match l with LRet _ _ => true | _ => false end.
(* retour d'une opération du fil [u] *)
Definition retof (u : role) (l : lab) : bool := isret l && role_eqb (who l) u.
Definition count_who (u : role) (ls : list lab) : nat := length (filter (fun l => role_eqb (who l) u) ls).

(* nombre maximal de pas qu'un fil dans l'état [s] peut encore faire, retour compris (au repos : appel compris) *)
Definition mu (s : tstate) : nat :=
  match s with
  | Idle => 6
  | Run _ EnT | Run _ DqH => 5
  | Run _ (EnH _) | Run _ (DqT _) => 4
  | Run _ (EnW _) | Run _ (DqB _) => 3
  | Run _ (EnP _) | Run _ (DqW _ _) => 2
  | Rt _ _ => 1
  end.

Lemma mu_pos s : 1 <= mu s.
Proof. destruct s as [|o p|o r]; [simpl; lia | destruct p; simpl; lia | simpl; lia]. Qed.

Lemma mu_busy s : s <> Idle -> mu s <= 5.
Proof. destruct s as [|o p|o r]; intro H; [congruence | destruct p; simpl; lia | simpl; lia]. Qed.

(* ce que fait un pas : fil, états des autres fils, et pour le fil qui avance : retour, ou [mu] décroît *)
Lemma step_facts N c t i l c' : stepI N c t i = Some (l, c') ->
  who l = t /\ (forall u, t <> u -> th c' u = th c u) /\
  (if isret l then th c' t = Idle else th c' t <> Idle /\ mu (th c' t) < mu (th c t)).
Proof.
  intro S. unfold stepI in S.
  destruct (th c t) as [|[v|] p|o r] eqn:E; [destruct t | destruct p | destruct p |];
    try discriminate;
    try (destruct (N <=? _) eqn:Q);
    try (destruct (Nat.eqb _ (wr c)) eqn:Q');
    injection S as <- <-;
    (split; [reflexivity|]);
    (split; [intros u Hu; unfold setth, linth; cbn [th]; rewrite upd_other by exact Hu; reflexivity|]);
    unfold setth, linth; cbn [th isret]; rewrite upd_same; try reflexivity;
    (split; [discriminate | simpl; lia]).
Qed.

(* segment d'exécution à partir d'une configuration quelconque *)
Inductive seg (N : nat) : cfg -> list lab -> cfg -> Prop :=
| seg_nil c : seg N c [] c
| seg_cons c l c' ls c'' : step N c l c' -> seg N c' ls c'' -> seg N c (l :: ls) c''.

(* ---------- (a) borne ---------- *)
(* tant que le fil [u] ne retourne pas, [mu] décroît d'au moins son nombre de pas *)
Theorem mu_descent N c ls c' u : seg N c ls c' -> existsb (retof u) ls = false ->
  count_who u ls + mu (th c' u) <= mu (th c u).
Proof.
  intro S; induction S as [c | c l c' ls c'' (t & i & H) S IH]; intro NR.
  - unfold count_who; simpl; lia.
  - simpl in NR. apply orb_false_iff in NR as [N1 N2]. specialize (IH N2).
    destruct (step_facts N c t i l c' H) as (W & O & F).
    unfold retof in N1. unfold count_who in *; simpl. rewrite W in *.
    destruct (role_eqb t u) eqn:Q.
    + apply role_eqb_eq in Q; subst u. rewrite andb_true_r in N1. rewrite N1 in F.
      destruct F as [_ F]. simpl. lia.
    + assert (Hn : t <> u) by (intro X; subst; rewrite role_eqb_refl in Q; discriminate).
      rewrite (O u Hn) in IH. exact IH.
Qed.

(* opération en cours : au plus 4 pas propres sans retour *)
Theorem wait_free N c ls c' u : seg N c ls c' -> th c u <> Idle -> existsb (retof u) ls = false ->
  count_who u ls <= 4.
Proof.
  intros S B NR. pose proof (mu_descent N c ls c' u S NR). pose proof (mu_busy _ B). pose proof (mu_pos (th c' u)). lia.
Qed.

(* état quelconque, fil au repos compris : au plus 5 pas propres (l'appel et 4 pas) sans retour *)
Theorem wait_free_any N c ls c' u : seg N c ls c' -> existsb (retof u) ls = false -> count_who u ls <= 5.
Proof.
  intros S NR. pose proof (mu_descent N c ls c' u S NR). pose proof (mu_pos (th c' u)).
  assert (mu (th c u) <= 6) by (destruct (th c u) as [|o p|o r]; [simpl; lia | destruct p; simpl; lia | simpl; lia]).
  lia.
Qed.

(* forme positive : un segment où un fil occupé fait 5 pas contient son retour *)
Corollary returns_within_5 N c ls c' u : seg N c ls c' -> th c u <> Idle -> 4 < count_who u ls ->
  existsb (retof u) ls = true.
Proof.
  intros S B H; destruct (existsb (retof u) ls) eqn:E; [reflexivity|].
  pose proof (wait_free N c ls c' u S B E); lia.
Qed.

(* ---------- (b) absence de blocage ---------- *)
Theorem never_blocked N (HN : 0 < N) ls c : run N ls c ->
  forall t i, exists l c', stepI N c t i = Some (l, c') /\ who l = t.
Proof.
  intros R t i.
  assert (E : exists l c', stepI N c t i = Some (l, c')).
  { pose proof (i_th N c (inv_run N HN ls c R) t) as T. unfold stepI.
    destruct (th c t) as [|[v|] p|o r]; [destruct t | destruct p | destruct p |];
      try (destruct t; cbn in T; contradiction);
      try (destruct (N <=? _));
      try (destruct (Nat.eqb _ (wr c)));
      eauto. }
  destruct E as (l & c' & H). exists l, c'; split; [exact H|]. exact (proj1 (step_facts N c t i l c' H)).
Qed.

(* (a) et (b) : depuis tout état accessible, un fil occupé qui avance seul voit son opération retourner en au plus
   5 pas, quel que soit l'état où l'autre fil s'est arrêté *)
Theorem solo_return N (HN : 0 < N) ls c u : run N ls c -> th c u <> Idle ->
  exists ls' c', seg N c ls' c' /\ run N (ls ++ ls') c' /\ count_who u ls' = length ls' /\
    length ls' <= 5 /\ existsb (retof u) ls' = true.
Proof.
  intros R B.
  enough (G : forall n ls c, mu (th c u) <= n -> run N ls c -> th c u <> Idle ->
    exists ls' c', seg N c ls' c' /\ run N (ls ++ ls') c' /\ count_who u ls' = length ls' /\
      length ls' <= n /\ existsb (retof u) ls' = true) by exact (G 5 ls c (mu_busy _ B) R B).
  clear - HN; induction n as [|n IH]; intros ls c Hm R B; [pose proof (mu_pos (th c u)); lia|].
  destruct (never_blocked N HN ls c R u 0) as (l & c' & H & W).
  destruct (step_facts N c u 0 l c' H) as (_ & _ & F).
  assert (St : step N c l c') by (exists u, 0; exact H).
  pose proof (run_step N ls c l c' R St) as R'.
  destruct (isret l) eqn:Q.
  - exists [l], c'. repeat split.
    + apply (seg_cons N c l c' [] c' St), seg_nil.
    + exact R'.
    + unfold count_who; simpl; rewrite W, role_eqb_refl; reflexivity.
    + simpl; lia.
    + simpl; unfold retof; rewrite Q, W, role_eqb_refl; reflexivity.
  - destruct F as [B' D].
    destruct (IH (ls ++ [l]) c' ltac:(lia) R' B') as (ls' & c'' & S & R'' & C & L & E).
    exists (l :: ls'), c''. repeat split.
    + exact (seg_cons N c l c' ls' c'' St S).
    + rewrite <- app_assoc in R''; exact R''.
    + unfold count_who in *; simpl; rewrite W, role_eqb_refl; simpl; rewrite C; reflexivity.
    + simpl; lia.
    + simpl; rewrite E; apply orb_true_r.
Qed.

Print Assumptions wait_free.
Print Assumptions wait_free_any.
Print Assumptions returns_within_5.
Print Assumptions never_blocked.
Print Assumptions solo_return.
