(* Témoins de la définition de HerlihyWing.v : une histoire de la pile de Treiber avec opérations en cours et fil réutilisé,
   linéarisable ; une histoire refusée par le seul ordre temps réel. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From AizelinLockfree Require Import Treiber TestTreiber HerlihyWing.

Lemma exec_run s : forall l0 c, run l0 c -> run (l0 ++ fst (exec c s)) (snd (exec c s)).
Proof.
  induction s as [|[t i] s IH]; simpl; intros l0 c R; [rewrite app_nil_r; exact R|].
  destruct (stepI c t i) as [[l c']|] eqn:E; [|auto].
  pose proof (IH (l0 ++ [l]) c' (run_step l0 c l c' R (ex_intro _ t (ex_intro _ i E)))) as H.
  destruct (exec c' s) as [ls cf]; simpl in *; rewrite <- app_assoc in H; exact H.
Qed.

(* ---------- Histoire linéarisable ---------- *)
(* Fil 0 : push 1, linéarisé, ne revient pas.  Fil 1 : pop, puis push 5.  Fil 2 : pop appelé, jamais linéarisé. *)
Definition schg : list (tid * op) :=
  repeat (0, Push 1) 4 ++ repeat (1, Pop) 4 ++ [(2, Pop); (1, Pop)] ++ repeat (1, Push 5) 5.
Definition hgood : list (event tid op res) :=
  [EInv 0 (Push 1); EInv 1 Pop; EInv 2 Pop; ERes 1 (Val 1); EInv 1 (Push 5); ERes 1 Ack].

Example hgood_run : TreiberHW.history (fst (exec init schg)) = hgood.
Proof. vm_compute. reflexivity. Qed.
Example hgood_linearizable : linearizable Nat.eq_dec seq_apply [] hgood.
Proof.
  rewrite <- hgood_run. exact (TreiberHW.linearizable _ _ (exec_run schg [] init run_init)).
Qed.

(* ---------- Histoire refusée ---------- *)
(* Le push du fil 0 est revenu avant l'appel du pop du fil 1, qui trouve pourtant la pile vide.  Fil par fil, l'histoire est
   celle de l'exécution séquentielle légale « pop vide, puis push 1 » : seul l'ordre temps réel la refuse. *)
Definition hbad : list (event tid op res) := [EInv 0 (Push 1); ERes 0 Ack; EInv 1 Pop; ERes 1 Empty].

Example hbad_wf : wf Nat.eq_dec hbad.
Proof. intros [|[|t]]; simpl; exact I. Qed.
Example hbad_sequentially_consistent :
  exists l, legal seq_apply (ops l) [] /\ forall t, proj Nat.eq_dec t hbad = proj Nat.eq_dec t (seqh l).
Proof. exists [(1, Pop, Empty); (0, Push 1, Ack)]; split; [simpl; auto | intros [|[|t]]; reflexivity]. Qed.

Section Counts.
Notation ev := (event tid op res).
Lemma cinv_proj t (h : list ev) : cinv Nat.eq_dec t (proj Nat.eq_dec t h) = cinv Nat.eq_dec t h.
Proof.
  induction h as [|[u o|u r] h IH]; cbn [proj who cinv]; auto;
    destruct (Nat.eq_dec t u) eqn:Q; cbn [cinv]; rewrite ?Q; auto.
Qed.
Lemma cres_proj t (h : list ev) : cres Nat.eq_dec t (proj Nat.eq_dec t h) = cres Nat.eq_dec t h.
Proof.
  induction h as [|[u o|u r] h IH]; cbn [proj who cres]; auto;
    destruct (Nat.eq_dec t u) eqn:Q; cbn [cres]; rewrite ?Q; auto.
Qed.
Lemma complete_res (h : list ev) : Forall is_res h -> complete Nat.eq_dec h = h.
Proof. induction 1 as [|[u o|u r] h H F IH]; [reflexivity | destruct H | cbn [complete]; rewrite IH; reflexivity]. Qed.
Lemma cinv_res t (h : list ev) : Forall is_res h -> cinv Nat.eq_dec t h = 0.
Proof. induction 1 as [|[u o|u r] h H F IH]; [reflexivity | destruct H | exact IH]. Qed.
Lemma in_count t o r (l : list (tid * op * res)) : In (t, o, r) l -> 1 <= cinv Nat.eq_dec t (seqh l).
Proof.
  induction l as [|[[u o'] r'] l IH]; [intros []|]. intros [E|H]; cbn [seqh cinv].
  - injection E as -> -> ->. destruct (Nat.eq_dec t t); [lia|congruence].
  - specialize (IH H); lia.
Qed.
End Counts.

Example hbad_not_linearizable : ~ linearizable Nat.eq_dec seq_apply [] hbad.
Proof.
  intros (ext & l & R & L & E & P).
  assert (C : complete Nat.eq_dec (hbad ++ ext) = hbad ++ ext) by (unfold hbad; simpl; rewrite (complete_res ext R); reflexivity).
  assert (E' : forall t, proj Nat.eq_dec t (hbad ++ ext) = proj Nat.eq_dec t (seqh l)) by (intro t; rewrite <- C; apply E).
  assert (P' : forall a b, prec Nat.eq_dec (hbad ++ ext) a b -> prec Nat.eq_dec (seqh l) a b) by (intros a b; rewrite <- C; apply P).
  clear E P; rename E' into E; rename P' into P.
  (* aucune opération n'est en cours : aucune réponse ne peut être ajoutée *)
  assert (X : ext = []).
  { destruct ext as [|[u o|u r] ext]; [reflexivity | inversion R as [|? ? F]; destruct F |].
    pose proof (f_equal (cinv Nat.eq_dec u) (E u)) as A; pose proof (f_equal (cres Nat.eq_dec u) (E u)) as B.
    rewrite !cinv_proj, cinv_app, (cinv_res u _ R) in A.
    rewrite !cres_proj, cres_app in B.
    pose proof (seqh_count Nat.eq_dec u l) as S.
    assert (K : cres Nat.eq_dec u hbad = cinv Nat.eq_dec u hbad) by (destruct u as [|[|u]]; reflexivity).
    assert (G : 1 <= cres Nat.eq_dec u (ERes u r :: ext)) by (cbn [cres]; destruct (Nat.eq_dec u u); [lia|congruence]).
    exfalso; lia. }
  subst ext; rewrite app_nil_r in E, P.
  assert (Q : prec Nat.eq_dec (seqh l) (0, 0) (1, 0)).
  { apply P. exists [EInv 0 (Push 1)], Ack, [], Pop, [ERes 1 Empty]; repeat split. }
  pose proof (E 0) as E0; pose proof (E 1) as E1; unfold hbad in E0, E1.
  assert (O : forall t o r, In (S (S t), o, r) l -> False).
  { intros t o r H; apply in_count in H.
    pose proof (f_equal (cinv Nat.eq_dec (S (S t))) (E (S (S t)))) as A; rewrite !cinv_proj in A.
    change (cinv Nat.eq_dec (S (S t)) hbad) with 0 in A; unfold tid in *; lia. }
  destruct l as [|[[[|[|t]] o] r] l]; [simpl in E0; discriminate | | | exact (O _ _ _ (or_introl eq_refl))].
  - (* push d'abord : le pop devrait rendre 1 *)
    simpl in E0, E1; injection E0 as <- <- E0.
    destruct l as [|[[[|[|t]] o] r] l]; simpl in E0, E1; [discriminate | discriminate | |
      exact (O _ _ _ (or_intror (or_introl eq_refl)))].
    injection E1 as <- <- E1. simpl in L. destruct L as (_ & L & _); discriminate.
  - (* pop d'abord : contraire à l'ordre temps réel *)
    apply prec_cut in Q. destruct Q as (h1 & h2 & H & K1 & K2 & _).
    destruct h1 as [|e h1]; [simpl in K1; lia|]. simpl in H; injection H as <- H; simpl in K2; lia.
Qed.

Print Assumptions hgood_linearizable.
Print Assumptions hbad_not_linearizable.
