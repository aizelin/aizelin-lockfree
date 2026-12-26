(* ABA : exécution fautive sans compteur (histoire non linéarisable, tête sur un nœud libre) et même ordonnancement avec
   compteur, où le nœud est réellement réutilisé. *)
From Stdlib Require Import List Arith Lia Bool Permutation.
Import ListNotations.
From AizelinLockfree Require Import Treiber Aba.
From AizelinLockfree Require Import HerlihyWing.

(* ordonnancement [(fil, opération appelée si au repos, choix de l'allocateur)] *)
Fixpoint rexec (ver : bool) (c : rcfg) (s : list (tid * op * nat)) : list lab * rcfg :=
  match s with
  | [] => ([], c)
  | (t, i, k) :: r => match rstepI ver c t i k with
                      | Some (l, c') => let (ls, cf) := rexec ver c' r in (l :: ls, cf)
                      | None => rexec ver c r
                      end
  end.

Lemma rexec_run ver s : forall l0 c, rrun ver l0 c -> rrun ver (l0 ++ fst (rexec ver c s)) (snd (rexec ver c s)).
Proof.
  induction s as [|[[t i] k] s IH]; simpl; intros l0 c R; [rewrite app_nil_r; exact R|].
  destruct (rstepI ver c t i k) as [[l c']|] eqn:E; [|auto].
  pose proof (IH (l0 ++ [l]) c' (rrun_step ver l0 c l c' R (ex_intro _ t (ex_intro _ i (ex_intro _ k E))))) as H.
  destruct (rexec ver c' s) as [ls cf]; simpl in *; rewrite <- app_assoc in H; exact H.
Qed.

(* Fil 0 : push 1, push 2.  Fil 1 : pop, lit la tête n2 et son suivant n1, puis s'arrête.  Fil 0 : pop, pop, push 3, dont
   l'allocation prend le nœud libre d'indice 1, c'est-à-dire n2.  Fil 1 reprend : CAS. *)
Definition prefixe : list (tid * op * nat) :=
  repeat (0, Push 1, 9) 5 ++ repeat (0, Push 2, 9) 5 ++ repeat (1, Pop, 0) 3
  ++ repeat (0, Pop, 0) 6 ++ repeat (0, Pop, 0) 6 ++ repeat (0, Push 3, 1) 5.
Definition aba : list (tid * op * nat) := prefixe ++ repeat (1, Pop, 0) 3.

(* avant la reprise du fil 1 : n2 est de nouveau en tête, avec la valeur 3 et le suivant nul ; n1 est libre *)
Example reutilisation ver :
  let c := snd (rexec ver rinit prefixe) in
  (rhd c, rhp c 2, rfree c, rnxt c, rab c) = (2, Some (3, 0), [1], 3, [3])
  /\ rth c 1 = ARun Pop (APoCas 2 2 2 1) /\ rtag c = 5.
Proof. destruct ver; vm_compute; auto. Qed.

(* ---------- Sans compteur : le CAS du fil 1 réussit ---------- *)
Definition fautif := rexec false rinit aba.
Lemma fautif_run : rrun false (fst fautif) (snd fautif).
Proof. exact (rexec_run false aba [] rinit (rrun_init false)). Qed.

Example fautif_lins :
  lins (fst fautif) = [(Push 1, Ack); (Push 2, Ack); (Pop, Val 2); (Pop, Val 1); (Push 3, Ack); (Pop, Val 2)].
Proof. vm_compute. reflexivity. Qed.
Example fautif_points_illegaux : seq_run (lins (fst fautif)) [] = None.
Proof. vm_compute. reflexivity. Qed.
(* la tête désigne un nœud rendu à l'allocateur, et la pile abstraite est vide : la valeur 3 est perdue *)
Example fautif_memoire : rhd (snd fautif) = 1 /\ In 1 (rfree (snd fautif)) /\ rab (snd fautif) = [].
Proof. vm_compute. auto. Qed.

(* Aucune histoire linéarisable de la pile ne rend une valeur plus souvent qu'elle n'a été empilée.  Cela vaut pour tout
   choix des points de linéarisation, pas seulement pour ceux du modèle. *)
Definition is_val (v : nat) (e : event nat op res) : bool :=
  match e with ERes _ (Val w) => Nat.eqb w v | _ => false end.
Definition is_push (v : nat) (e : event nat op res) : bool :=
  match e with EInv _ (Push w) => Nat.eqb w v | _ => false end.
Definition count (f : event nat op res -> bool) (h : list (event nat op res)) : nat := length (filter f h).

Lemma count_app f a b : count f (a ++ b) = count f a + count f b.
Proof. unfold count; rewrite filter_app, length_app; reflexivity. Qed.

Lemma count_perm f a b : Permutation a b -> count f a = count f b.
Proof. unfold count; induction 1; simpl; repeat (destruct (f _); simpl); congruence. Qed.

Lemma proj_split t (b : list (event nat op res)) e q : proj Nat.eq_dec t b = e :: q ->
  exists b1 b2, b = b1 ++ e :: b2 /\ proj Nat.eq_dec t b1 = [] /\ who e = t.
Proof.
  induction b as [|x b IH]; cbn [proj]; [discriminate|].
  match goal with |- context [Nat.eq_dec ?a ?w] => destruct (Nat.eq_dec a w) as [E|E] end; intro H.
  - exists [], b. injection H as Hx _. rewrite Hx in E |- *. repeat split; auto.
  - destruct (IH H) as (b1 & b2 & -> & P & W). exists (x :: b1), b2; split; [reflexivity | split; [|exact W]].
    cbn [proj]. match goal with |- context [Nat.eq_dec ?a ?w] => destruct (Nat.eq_dec a w) end; [contradiction | exact P].
Qed.

Lemma proj_app t (a b : list (event nat op res)) : proj Nat.eq_dec t (a ++ b) = proj Nat.eq_dec t a ++ proj Nat.eq_dec t b.
Proof. induction a as [|x a IH]; cbn [proj app]; auto. match goal with |- context [Nat.eq_dec ?a ?w] => destruct (Nat.eq_dec a w) end; cbn [app]; rewrite IH; auto. Qed.

Lemma proj_perm (a : list (event nat op res)) : forall b,
  (forall t, proj Nat.eq_dec t a = proj Nat.eq_dec t b) -> Permutation a b.
Proof.
  induction a as [|e a IH]; intros b H.
  - destruct b as [|x b]; [constructor|]. specialize (H (who x)); cbn [proj] in H.
    destruct (Nat.eq_dec (who x) (who x)); [discriminate | congruence].
  - pose proof (H (who e)) as He; cbn [proj] in He. destruct (Nat.eq_dec (who e) (who e)) as [_|N]; [|congruence].
    destruct (proj_split _ _ _ _ (eq_sym He)) as (b1 & b2 & -> & P1 & _).
    apply Permutation_cons_app, IH. intro t. specialize (H t). cbn [proj] in H. rewrite proj_app in H |- *. cbn [proj] in H.
    destruct (Nat.eq_dec t (who e)) as [->|N]; [|exact H].
    rewrite P1 in H |- *; cbn [app] in H |- *. injection H; auto.
Qed.

Lemma legal_count v (l : list (nat * op * res)) : forall s, legal seq_apply (ops l) s ->
  count (is_val v) (seqh l) <= count (is_push v) (seqh l) + count_occ Nat.eq_dec s v.
Proof.
  unfold count. induction l as [|[[t o] r] l IH]; intros s L; simpl; [lia|].
  simpl in L; destruct L as [E L]. specialize (IH _ L).
  destruct o as [w|]; [|destruct s as [|w s]]; cbn [seq_apply fst snd] in *; subst r; simpl in *.
  - destruct (Nat.eqb_spec w v), (Nat.eq_dec w v); simpl; try congruence; lia.
  - exact IH.
  - destruct (Nat.eqb_spec w v), (Nat.eq_dec w v); simpl; try congruence; lia.
Qed.

Lemma complete_counts v (h : list (event nat op res)) :
  count (is_val v) (complete Nat.eq_dec h) = count (is_val v) h /\
  count (is_push v) (complete Nat.eq_dec h) <= count (is_push v) h.
Proof.
  unfold count. induction h as [|[t o|t r] h [A B]]; simpl; [auto | |].
  - destruct (proj Nat.eq_dec t h); simpl; destruct o as [w|]; simpl; try destruct (Nat.eqb w v); simpl; lia.
  - destruct r as [|w|]; simpl; try destruct (Nat.eqb w v); simpl; lia.
Qed.

Lemma linearizable_count v h : HerlihyWing.linearizable Nat.eq_dec seq_apply [] h ->
  count (is_val v) h <= count (is_push v) h.
Proof.
  intros (ext & l & R & L & E & _).
  pose proof (proj_perm _ _ E) as P.
  pose proof (legal_count v l [] L) as K; simpl in K.
  destruct (complete_counts v (h ++ ext)) as [A B].
  rewrite (count_perm (is_val v) _ _ P) in A. rewrite (count_perm (is_push v) _ _ P) in B. rewrite !count_app in A, B.
  assert (Z : count (is_push v) ext = 0).
  { clear - R. unfold count. induction R as [|[t o|t r] x Hx R IH]; [reflexivity | destruct Hx | exact IH]. }
  lia.
Qed.

Example fautif_non_linearisable :
  ~ HerlihyWing.linearizable Nat.eq_dec seq_apply [] (TreiberHW.history (fst fautif)).
Proof. intro H; apply (linearizable_count 2) in H; vm_compute in H; lia. Qed.

(* ---------- Avec compteur : le même ordonnancement ---------- *)
(* le CAS du fil 1 échoue (compteur 2 lu, 5 courant) *)
Example correct_cas_echoue :
  let c := snd (rexec true rinit (prefixe ++ [(1, Pop, 0)])) in (rhd c, rtag c, rab c, rth c 1) = (2, 5, [3], ARun Pop APoLoad).
Proof. vm_compute. reflexivity. Qed.

(* il recommence, rend 3, rend le nœud n2 ; un push 4 le reprend une troisième fois *)
Definition suite : list (tid * op * nat) := aba ++ repeat (1, Pop, 0) 4 ++ repeat (0, Push 4, 0) 5.
Definition correct := rexec true rinit suite.
Lemma correct_run : rrun true (fst correct) (snd correct).
Proof. exact (rexec_run true suite [] rinit (rrun_init true)). Qed.

Example correct_lins :
  lins (fst correct) =
  [(Push 1, Ack); (Push 2, Ack); (Pop, Val 2); (Pop, Val 1); (Push 3, Ack); (Pop, Val 3); (Push 4, Ack)].
Proof. vm_compute. reflexivity. Qed.
(* deux adresses seulement ont été allouées pour quatre push : n2 a porté 2, puis 3, puis 4 *)
Example correct_memoire :
  let c := snd correct in (rhd c, rhp c 2, rfree c, rnxt c, rab c) = (2, Some (4, 0), [1], 3, [4]).
Proof. vm_compute. reflexivity. Qed.
Example correct_linearisable :
  HerlihyWing.linearizable Nat.eq_dec seq_apply [] (TreiberHW.history (fst correct)).
Proof. exact (Aba.linearizable _ _ correct_run). Qed.

(* un push dont le CAS échoue rend son nœud : fils 0 et 1 lisent la tête vide, le fil 0 gagne *)
Definition echec : list (tid * op * nat) :=
  [(0, Push 1, 0); (1, Push 2, 0); (0, Push 1, 0); (1, Push 2, 0); (0, Push 1, 0); (1, Push 2, 0);
   (0, Push 1, 0); (1, Push 2, 0)].
Example echec_rend_le_noeud :
  let c := snd (rexec true rinit echec) in (rhd c, rfree c, rab c) = (1, [2], [1]).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions fautif_non_linearisable.
Print Assumptions correct_linearisable.
