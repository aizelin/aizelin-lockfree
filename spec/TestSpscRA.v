(* Témoins calculés pour la file SPSC en release/acquire : retour au début de l'anneau, lectures périmées que la cohérence
   séquentielle exclut, et contre-épreuves : relâcher un seul des quatre accès entre fils atteint une course. *)
From Stdlib Require Import List Arith.
Import ListNotations.
From AizelinLockfree Require Import Spsc SpscRA.

(* un choix (fil, i) refusé par [stepI] est ignoré ; les traces complètes ci-dessous montrent qu'aucun ne l'est *)
Definition exec1 N o (x : list lab * cfg) (a : role * nat) :=
  match stepI N o (snd x) (fst a) (snd a) with Some (l, c') => (fst x ++ [l], c') | None => x end.
Definition exec N o (s : list (role * nat)) : list lab * cfg := fold_left (exec1 N o) s ([], init).
Lemma exec_run N o s : run N o (fst (exec N o s)) (snd (exec N o s)).
Proof.
  unfold exec. assert (G : run N o (fst (@nil lab, init)) (snd (@nil lab, init))) by apply run0. revert G.
  generalize (@nil lab, init) as x. induction s as [|[t i] s IH]; intros x G; [exact G|]. cbn [fold_left]. apply IH.
  unfold exec1. cbn [fst snd]. destruct (stepI N o (snd x) t i) as [[l c']|] eqn:S; [|exact G].
  cbn [fst snd]. eapply runS; [exact G|]. exists t, i. exact S.
Qed.

(* un enfilage de v qui lit le message w de [wr] et le message r de [rd] ; un défilage qui lit h de [rd] et w de [wr] *)
Definition enq v w r : list (role * nat) := [(Producer, v); (Producer, w); (Producer, r); (Producer, 0); (Producer, 0)].
Definition deq h w : list (role * nat) := [(Consumer, 0); (Consumer, h); (Consumer, w); (Consumer, 0); (Consumer, 0)].
Definition summary (x : list lab * cfg) :=
  (length (fst x), enqs (fst x), deqs (fst x), clk (mm (snd x)) (W 0), clk (mm (snd x)) (R Consumer 0)).

(* anneau de 2 cases, 5 valeurs : la case 0 est écrite trois fois et lue trois fois *)
Definition wrap := exec 2 RA (enq 11 0 0 ++ enq 12 1 0 ++ deq 0 1 ++ enq 13 2 1 ++ deq 1 3 ++ deq 2 3
                              ++ enq 14 3 3 ++ enq 15 4 3 ++ deq 3 4 ++ deq 4 5).
Example wrap_ok : summary wrap = (50, [11; 12; 13; 14; 15], [11; 12; 13; 14; 15], 3, 3).
Proof. vm_compute. reflexivity. Qed.
Theorem wrap_witness : exists ls c, run 2 RA ls c /\ enqs ls = [11; 12; 13; 14; 15] /\ deqs ls = enqs ls /\ clk (mm c) (W 0) = 3.
Proof. exists (fst wrap), (snd wrap). split; [apply exec_run|]. vm_compute. repeat split; reflexivity. Qed.

(* le modèle est vraiment faible : après un enfilage terminé, le consommateur peut encore lire l'ancien [wr] et voir la file
   vide ; après un défilage terminé, le producteur peut encore voir la file pleine *)
Example stale_empty : fst (exec 2 RA (enq 7 0 0 ++ [(Consumer, 0); (Consumer, 0); (Consumer, 0)])) =
  [LCall Producer (Enq 7); LTau Producer; LTau Producer; LTau Producer; LRet Producer (Enq 7) Ack;
   LCall Consumer Deq; LTau Consumer; LRet Consumer Deq Empty].
Proof. vm_compute. reflexivity. Qed.
Example stale_full : skipn 10 (fst (exec 1 RA (enq 7 0 0 ++ deq 0 1 ++ [(Producer, 8); (Producer, 1); (Producer, 0)]))) =
  [LCall Producer (Enq 8); LTau Producer; LRet Producer (Enq 8) Full].
Proof. vm_compute. reflexivity. Qed.
(* cohérence : après avoir lu le message 1 de [wr], le message 0 n'est plus lisible *)
Example coherence : let c := snd (exec 2 RA (enq 7 0 0 ++ deq 0 1 ++ [(Consumer, 0); (Consumer, 1)])) in
  th c Consumer = DqT 1 /\ stepI 2 RA c Consumer 0 = None.
Proof. vm_compute. split; reflexivity. Qed.

(* publication relâchée de [wr] : le consommateur voit l'indice sans voir la case *)
Theorem relaxed_publish_races : exists ls c,
  run 2 (mkO false true true true) ls c /\ In (LRace Consumer) ls /\ th c Consumer = Fault.
Proof.
  set (x := exec 2 (mkO false true true true) (enq 7 0 0 ++ firstn 4 (deq 0 1))).
  exists (fst x), (snd x). split; [apply exec_run|]. unfold x. vm_compute. split; [|reflexivity]. do 8 right; left; reflexivity.
Qed.
(* lecture relâchée de [wr] par le consommateur *)
Theorem relaxed_wr_load_races : exists ls c,
  run 2 (mkO true false true true) ls c /\ In (LRace Consumer) ls /\ th c Consumer = Fault.
Proof.
  set (x := exec 2 (mkO true false true true) (enq 7 0 0 ++ firstn 4 (deq 0 1))).
  exists (fst x), (snd x). split; [apply exec_run|]. unfold x. vm_compute. split; [|reflexivity]. do 8 right; left; reflexivity.
Qed.
(* libération relâchée de [rd], puis lecture relâchée de [rd] : au retour au début, le producteur réécrit une case dont la
   lecture n'est pas ordonnée avant lui *)
Theorem relaxed_release_races : exists ls c,
  run 1 (mkO true true false true) ls c /\ In (LRace Producer) ls /\ th c Producer = Fault.
Proof.
  set (x := exec 1 (mkO true true false true) (enq 7 0 0 ++ deq 0 1 ++ firstn 4 (enq 8 1 1))).
  exists (fst x), (snd x). split; [apply exec_run|]. unfold x. vm_compute. split; [|reflexivity]. do 13 right; left; reflexivity.
Qed.
Theorem relaxed_rd_load_races : exists ls c,
  run 1 (mkO true true true false) ls c /\ In (LRace Producer) ls /\ th c Producer = Fault.
Proof.
  set (x := exec 1 (mkO true true true false) (enq 7 0 0 ++ deq 0 1 ++ firstn 4 (enq 8 1 1))).
  exists (fst x), (snd x). split; [apply exec_run|]. unfold x. vm_compute. split; [|reflexivity]. do 13 right; left; reflexivity.
Qed.
Print Assumptions relaxed_publish_races.
Print Assumptions wrap_witness.
