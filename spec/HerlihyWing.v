(* Linéarisabilité au sens de Herlihy et Wing, sur les histoires d'appels et de retours.
   Bibliothèque standard seule, aucun axiome.

   1. Définition : histoire, complétion, ordre temps réel, existence d'une histoire séquentielle légale équivalente.
   2. Lemme générique [lp_linearizable] : une trace où chaque opération a un point de linéarisation entre son appel et
      son retour, et dont la suite des points est légale, a une histoire linéarisable.
   3. Application à la pile de Treiber, à la file SPSC et à la file de Michael-Scott. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From AizelinLockfree Require Treiber Spsc Msq.

Inductive event {T Op Res : Type} :=
| EInv (t : T) (o : Op)
| ERes (t : T) (r : Res).
Arguments event : clear implicits.

Section HW.
Context {T Op Res St : Type}.
Variable teq : forall a b : T, {a = b} + {a <> b}.
Variable sem : Op -> St -> Res * St.   (* spécification séquentielle *)

Notation ev := (event T Op Res).

(* ---------- 1. Définitions ---------- *)
Definition who (e : ev) : T := match e with EInv t _ => t | ERes t _ => t end.

(* sous-histoire du fil [t] *)
Fixpoint proj (t : T) (h : list ev) : list ev :=
  match h with [] => [] | e :: r => if teq t (who e) then e :: proj t r else proj t r end.

(* histoire bien formée : chaque fil alterne appel et réponse, en commençant par un appel *)
Fixpoint alt (h : list ev) : Prop :=
  match h with
  | [] => True
  | EInv _ _ :: r => match r with [] => True | ERes _ _ :: r' => alt r' | _ => False end
  | _ => False
  end.
Definition wf (h : list ev) : Prop := forall t, alt (proj t h).

(* complétion : retire les appels sans réponse (dans une histoire bien formée : ceux que ne suit aucun événement du même fil) *)
Fixpoint complete (h : list ev) : list ev :=
  match h with
  | [] => []
  | EInv t o :: r => match proj t r with [] => complete r | _ => EInv t o :: complete r end
  | e :: r => e :: complete r
  end.

Definition is_res (e : ev) : Prop := match e with ERes _ _ => True | _ => False end.

Fixpoint cinv (t : T) (h : list ev) : nat :=
  match h with [] => 0 | EInv u _ :: r => (if teq t u then 1 else 0) + cinv t r | _ :: r => cinv t r end.
Fixpoint cres (t : T) (h : list ev) : nat :=
  match h with [] => 0 | ERes u _ :: r => (if teq t u then 1 else 0) + cres t r | _ :: r => cres t r end.

(* Une opération est nommée (fil, rang) : le rang distingue les opérations successives d'un même fil.
   Ordre temps réel : la réponse de l'opération [a] vient avant l'appel de l'opération [b]. *)
Definition prec (h : list ev) (a b : T * nat) : Prop :=
  exists x r y o z, h = x ++ ERes (fst a) r :: y ++ EInv (fst b) o :: z
    /\ cres (fst a) x = snd a /\ cinv (fst b) (x ++ ERes (fst a) r :: y) = snd b.

(* histoire séquentielle : chaque appel est suivi aussitôt de sa réponse *)
Fixpoint seqh (l : list (T * Op * Res)) : list ev :=
  match l with [] => [] | (t, o, r) :: q => EInv t o :: ERes t r :: seqh q end.

(* légale : chaque résultat est celui de la spécification séquentielle, depuis l'état [s] *)
Fixpoint legal (l : list (Op * Res)) (s : St) : Prop :=
  match l with [] => True | (o, r) :: q => fst (sem o s) = r /\ legal q (snd (sem o s)) end.
Fixpoint ops (l : list (T * Op * Res)) : list (Op * Res) :=
  match l with [] => [] | (_, o, r) :: q => (o, r) :: ops q end.

(* [h] est linéarisable : après ajout de réponses à des opérations en cours ([ext]), sa complétion est équivalente (mêmes
   sous-histoires par fil) à une histoire séquentielle légale qui respecte son ordre temps réel.  L'ordre est celui de la
   complétion : un appel en cours qu'elle retire n'est pas dans l'histoire séquentielle. *)
Definition linearizable (s0 : St) (h : list ev) : Prop :=
  exists ext l, Forall is_res ext /\ legal (ops l) s0
    /\ (forall t, proj t (complete (h ++ ext)) = proj t (seqh l))
    /\ (forall a b, prec (complete (h ++ ext)) a b -> prec (seqh l) a b).

(* ---------- Ordre temps réel par comptage ---------- *)
Lemma cinv_app t a b : cinv t (a ++ b) = cinv t a + cinv t b.
Proof. induction a as [|[u o|u r] a IH]; simpl; auto; rewrite ?IH; lia. Qed.
Lemma cres_app t a b : cres t (a ++ b) = cres t a + cres t b.
Proof. induction a as [|[u o|u r] a IH]; simpl; auto; rewrite ?IH; lia. Qed.

Lemma cres_nth t h : forall k, k < cres t h -> exists x r y, h = x ++ ERes t r :: y /\ cres t x = k.
Proof.
  induction h as [|[u o|u r] h IH]; simpl; intros k H; [lia| |].
  - destruct (IH k H) as (x & r & y & -> & E). exists (EInv u o :: x), r, y; auto.
  - destruct (teq t u) as [<-|N].
    + destruct k as [|k]; [exists [], r, h; auto|].
      destruct (IH k ltac:(lia)) as (x & r' & y & -> & E).
      exists (ERes t r :: x), r', y; simpl. destruct (teq t t); [split; [reflexivity|lia] | congruence].
    + destruct (IH k H) as (x & r' & y & -> & E).
      exists (ERes u r :: x), r', y; simpl. destruct (teq t u); [congruence | simpl; auto].
Qed.

Lemma cinv_nth t h : forall k, k < cinv t h -> exists x o y, h = x ++ EInv t o :: y /\ cinv t x = k.
Proof.
  induction h as [|[u o|u r] h IH]; simpl; intros k H; [lia| |].
  - destruct (teq t u) as [<-|N].
    + destruct k as [|k]; [exists [], o, h; auto|].
      destruct (IH k ltac:(lia)) as (x & o' & y & -> & E).
      exists (EInv t o :: x), o', y; simpl. destruct (teq t t); [split; [reflexivity|lia] | congruence].
    + destruct (IH k H) as (x & o' & y & -> & E).
      exists (EInv u o :: x), o', y; simpl. destruct (teq t u); [congruence | simpl; auto].
  - destruct (IH k H) as (x & o & y & -> & E). exists (ERes u r :: x), o, y; auto.
Qed.

(* [a] précède [b] : une coupure de l'histoire laisse à gauche la réponse de [a], à droite l'appel de [b] *)
Lemma prec_cut h t k u m : prec h (t, k) (u, m) <->
  exists h1 h2, h = h1 ++ h2 /\ k < cres t h1 /\ cinv u h1 <= m < cinv u h.
Proof.
  unfold prec; cbn [fst snd]; split.
  - intros (x & r & y & o & z & -> & E1 & E2).
    exists (x ++ [ERes t r]), (y ++ EInv u o :: z).
    rewrite <- app_assoc; split; [reflexivity|].
    rewrite cinv_app in E2; simpl in E2.
    rewrite !cres_app, !cinv_app; simpl; rewrite cinv_app; simpl.
    destruct (teq t t); [|congruence]; destruct (teq u u); [|congruence]; lia.
  - intros (h1 & h2 & -> & H1 & H2 & H3). rewrite cinv_app in H3.
    destruct (cres_nth t h1 k H1) as (x & r & y & -> & E1).
    destruct (cinv_nth u h2 (m - cinv u (x ++ ERes t r :: y)) ltac:(lia)) as (x' & o & z & -> & E2).
    exists x, r, (y ++ x'), o, z.
    split; [rewrite <- !app_assoc; simpl; rewrite <- ?app_assoc; reflexivity | split; [exact E1|]].
    rewrite app_comm_cons, app_assoc, cinv_app, E2; lia.
Qed.

(* ---------- 2. Traces avec points de linéarisation ---------- *)
Inductive tev := TCall (t : T) (o : Op) | TLin (t : T) (o : Op) (r : Res) | TRet (t : T) (r : Res).
Inductive pend := PIdle | PCalled (o : Op) | PLined (o : Op) (r : Res).

Definition twho (l : tev) : T := match l with TCall t _ | TLin t _ _ | TRet t _ => t end.

(* effet d'un événement sur le fil [t] : appel, puis point de la même opération, puis retour du même résultat *)
Definition tstep (t : T) (p : pend) (l : tev) (q : pend) : Prop :=
  if teq t (twho l) then
    match l with
    | TCall _ o => p = PIdle /\ q = PCalled o
    | TLin _ o r => p = PCalled o /\ q = PLined o r
    | TRet _ r => (exists o, p = PLined o r) /\ q = PIdle
    end
  else q = p.
Fixpoint thr (t : T) (p : pend) (tr : list tev) (q : pend) : Prop :=
  match tr with [] => q = p | l :: r => exists p', tstep t p l p' /\ thr t p' r q end.

Fixpoint hist (tr : list tev) : list ev :=
  match tr with
  | [] => [] | TCall t o :: r => EInv t o :: hist r | TLin _ _ _ :: r => hist r | TRet t x :: r => ERes t x :: hist r end.
Fixpoint tlins (tr : list tev) : list (T * Op * Res) :=
  match tr with [] => [] | TLin t o r :: q => (t, o, r) :: tlins q | _ :: q => tlins q end.

Lemma thr_app t a b : forall p q, thr t p (a ++ b) q <-> exists m, thr t p a m /\ thr t m b q.
Proof.
  induction a as [|l a IH]; simpl; intros p q.
  - split; [intro H; exists p; auto | intros (m & -> & H); exact H].
  - split.
    + intros (p' & S & H); apply IH in H; destruct H as (m & H1 & H2); exists m; eauto.
    + intros (m & (p' & S & H1) & H2); exists p'; split; [exact S | apply IH; eauto].
Qed.
Lemma tlins_app a b : tlins (a ++ b) = tlins a ++ tlins b.
Proof. induction a as [|[] a IH]; simpl; auto; rewrite ?IH; auto. Qed.
Lemma hist_app a b : hist (a ++ b) = hist a ++ hist b.
Proof. induction a as [|[] a IH]; simpl; auto; rewrite ?IH; auto. Qed.
Lemma seqh_app a b : seqh (a ++ b) = seqh a ++ seqh b.
Proof. induction a as [|[[t o] r] a IH]; simpl; auto; rewrite ?IH; auto. Qed.

(* analyse un pas : même fil (états connus) ou autre fil (état inchangé) *)
Ltac tst S :=
  unfold tstep in S; cbn [twho] in S;
  match type of S with context [teq ?a ?b] => destruct (teq a b) as [<-|?Hne] end;
  [ first [destruct S as [[? ->] ->] | destruct S as [-> ->]] | subst ].
Ltac teqs := repeat match goal with |- context [teq ?a ?b] => destruct (teq a b); try congruence end.

Lemma thr_wf_gen t tr : forall p q, thr t p tr q ->
  match p with
  | PIdle => alt (proj t (hist tr))
  | _ => match proj t (hist tr) with [] => True | ERes _ _ :: r => alt r | _ => False end
  end.
Proof.
  induction tr as [|l tr IH]; simpl; intros p q H; [destruct p; exact I|].
  destruct H as (p' & S & H); apply IH in H.
  destruct l as [u o|u o r|u r]; tst S; simpl; teqs; simpl in *; auto.
Qed.
Lemma hist_wf tr : (forall t, exists p, thr t PIdle tr p) -> wf (hist tr).
Proof. intros H t; destruct (H t) as (p & Hp); exact (thr_wf_gen t tr PIdle p Hp). Qed.

(* comptage : dans une trace, réponses <= points de linéarisation <= appels, fil par fil *)
Definition called (p : pend) := match p with PCalled _ => 1 | _ => 0 end.
Definition lined (p : pend) := match p with PLined _ _ => 1 | _ => 0 end.

Lemma thr_count t tr : forall p q, thr t p tr q ->
  cinv t (seqh (tlins tr)) + called q = cinv t (hist tr) + called p /\
  cres t (hist tr) + lined q = cres t (seqh (tlins tr)) + lined p.
Proof.
  induction tr as [|l tr IH]; simpl; intros p q H; [subst; auto|].
  destruct H as (p' & S & H); apply IH in H.
  destruct l as [u o|u o r|u r]; tst S; simpl in *; teqs; lia.
Qed.
Lemma seqh_count t l : cinv t (seqh l) = cres t (seqh l).
Proof. induction l as [|[[u o] r] l IH]; simpl; lia. Qed.

(* toutes les opérations terminées : mêmes sous-histoires par fil que la suite des points *)
Lemma thr_proj t tr : forall p, thr t p tr PIdle ->
  match p with
  | PIdle => proj t (hist tr) = proj t (seqh (tlins tr))
  | PCalled o => EInv t o :: proj t (hist tr) = proj t (seqh (tlins tr))
  | PLined _ r => proj t (hist tr) = ERes t r :: proj t (seqh (tlins tr))
  end.
Proof.
  induction tr as [|l tr IH]; simpl; intros p H; [subst; reflexivity|].
  destruct H as (p' & S & H); apply IH in H.
  destruct l as [u o|u o r|u r]; tst S; simpl; teqs; simpl in *; auto; congruence.
Qed.

Lemma hist_cut tr : forall h1 h2, hist tr = h1 ++ h2 -> exists a b, tr = a ++ b /\ hist a = h1.
Proof.
  induction tr as [|l tr IH]; intros [|e h1] h2 H; try (exists []; eexists; split; reflexivity); [discriminate|].
  destruct l as [u o|u o r|u r]; simpl in H.
  - injection H as <- H; destruct (IH _ _ H) as (a & b & -> & E); exists (TCall u o :: a), b; simpl; rewrite E; auto.
  - destruct (IH (e :: h1) h2 H) as (a & b & -> & E); exists (TLin u o r :: a), b; auto.
  - injection H as <- H; destruct (IH _ _ H) as (a & b & -> & E); exists (TRet u r :: a), b; simpl; rewrite E; auto.
Qed.

(* toutes les opérations terminées : l'ordre temps réel est respecté par la suite des points *)
Lemma thr_prec tr : (forall t, thr t PIdle tr PIdle) -> forall a b, prec (hist tr) a b -> prec (seqh (tlins tr)) a b.
Proof.
  intros H [t k] [u m] P; apply prec_cut in P; apply prec_cut.
  destruct P as (h1 & h2 & E & K1 & K2 & K3).
  destruct (hist_cut tr h1 h2 E) as (a & b & -> & <-).
  exists (seqh (tlins a)), (seqh (tlins b)).
  split; [rewrite tlins_app; apply seqh_app|].
  pose proof (thr_count u _ _ _ (H u)) as [C _].
  destruct (proj1 (thr_app t a b _ _) (H t)) as (p & Ht & _); destruct (thr_count t a _ _ Ht) as [_ Ct].
  destruct (proj1 (thr_app u a b _ _) (H u)) as (q & Hu & _); destruct (thr_count u a _ _ Hu) as [Cu _].
  simpl in *; lia.
Qed.

(* ---------- Opérations en cours ---------- *)
(* linéarisées mais pas revenues : on ajoute leur réponse *)
Lemma close_lined L : forall tr, (forall t, exists p, thr t PIdle tr p) ->
  exists ex, Forall is_res (hist ex) /\ tlins ex = [] /\
    forall t, exists p, thr t PIdle (tr ++ ex) p /\
      (In t L \/ (exists p0, thr t PIdle tr p0 /\ lined p0 = 0) -> lined p = 0).
Proof.
  induction L as [|u L IH]; intros tr H.
  - exists []; split; [constructor|split; [reflexivity|]]. intro t; rewrite app_nil_r.
    destruct (H t) as (p & Hp). exists p; split; [exact Hp|]. intros [[]|(p0 & H0 & E)].
    pose proof (thr_count t tr _ _ Hp) as [_ C1]; pose proof (thr_count t tr _ _ H0) as [_ C2]; simpl in *; lia.
  - destruct (H u) as (pu & Hu).
    assert (Hd : lined pu = 0 \/ exists o r, pu = PLined o r) by (destruct pu; simpl; eauto).
    destruct Hd as [Z|(o & r & ->)].
    + destruct (IH tr H) as (ex & R & Li & F). exists ex; split; [exact R|split; [exact Li|]].
      intro t; destruct (F t) as (p & Hp & Q); exists p; split; [exact Hp|].
      intros [[<-|I]|I]; apply Q; eauto.
    + assert (G : forall t p, thr t PIdle tr p ->
                 exists q, thr t PIdle (tr ++ [TRet u r]) q /\ (t = u \/ lined p = 0 -> lined q = 0)).
      { intros t p Hp. destruct (teq t u) as [->|N].
        - exists PIdle; split; [|auto]. apply thr_app; exists (PLined o r); split; [exact Hu|].
          exists PIdle; split; [|reflexivity]. unfold tstep; simpl; destruct (teq u u); [eauto|congruence].
        - exists p; split; [|intros [?|?]; [congruence|auto]]. apply thr_app; exists p; split; [exact Hp|].
          exists p; split; [|reflexivity]. unfold tstep; simpl; destruct (teq t u); [congruence|reflexivity]. }
      destruct (IH (tr ++ [TRet u r])) as (ex & R & Li & F).
      { intro t; destruct (H t) as (p & Hp); destruct (G t p Hp) as (q & Hq & _); eauto. }
      exists (TRet u r :: ex); split; [constructor; simpl; auto|split; [exact Li|]].
      intro t; destruct (F t) as (p & Hp & Q); rewrite <- app_assoc in Hp; exists p; split; [exact Hp|].
      intros [[<-|I]|(p0 & H0 & Z)]; apply Q; auto; right.
      * destruct (G u _ Hu) as (q & Hq & Zq); eauto.
      * destruct (G t _ H0) as (q & Hq & Zq); eauto.
Qed.

(* appelées mais pas linéarisées : la complétion retire leur appel *)
Fixpoint tcomplete (tr : list tev) : list tev :=
  match tr with
  | [] => []
  | TCall t o :: r => match proj t (hist r) with [] => tcomplete r | _ => TCall t o :: tcomplete r end
  | l :: r => l :: tcomplete r
  end.

Lemma hist_tcomplete tr : hist (tcomplete tr) = complete (hist tr).
Proof.
  induction tr as [|[t o|t o r|t r] tr IH]; simpl; auto; rewrite ?IH; auto.
  destruct (proj t (hist tr)); simpl; rewrite ?IH; auto.
Qed.
Lemma tlins_tcomplete tr : tlins (tcomplete tr) = tlins tr.
Proof.
  induction tr as [|[t o|t o r|t r] tr IH]; simpl; auto; rewrite ?IH; auto.
  destruct (proj t (hist tr)); simpl; auto.
Qed.

Lemma tstep_other t p l : t <> twho l -> tstep t p l p.
Proof. intro N; unfold tstep; destruct (teq t (twho l)); [congruence|reflexivity]. Qed.

Lemma thr_absent t tr : ~ In t (map twho tr) -> forall p q, thr t p tr q -> q = p.
Proof.
  induction tr as [|l tr IH]; simpl; intros N p q H; [exact H|].
  destruct H as (p' & S & H). unfold tstep in S; destruct (teq t (twho l)); [exfalso; apply N; left; congruence|subst p'].
  apply IH; auto.
Qed.
Lemma proj_absent t tr : ~ In t (map twho tr) -> proj t (hist tr) = [].
Proof.
  induction tr as [|[u o|u o r|u r] tr IH]; simpl; intro N; auto;
    destruct (teq t u); auto; exfalso; apply N; left; congruence.
Qed.
Lemma tcomplete_cons t p q l tr : t <> twho l -> thr t p (tcomplete tr) q -> thr t p (tcomplete (l :: tr)) q.
Proof.
  intros N H; pose proof (tstep_other t p l N).
  destruct l as [u o|u o r|u r]; simpl; [destruct (proj u (hist tr)); [exact H|]| |]; exists p; auto.
Qed.
Lemma tcomplete_absent t tr p : ~ In t (map twho tr) -> thr t p (tcomplete tr) p.
Proof.
  induction tr as [|l tr IH]; intro N; [reflexivity|]. simpl in N. apply tcomplete_cons; [intro; subst; auto | auto].
Qed.

(* opération en cours, plus d'événement du fil dans l'histoire, fil non linéarisé à la fin : plus aucun pas du fil *)
Lemma thr_quiet t tr : proj t (hist tr) = [] -> forall p q, thr t p tr q -> lined q = 0 -> p <> PIdle ->
  ~ In t (map twho tr).
Proof.
  induction tr as [|l tr IH]; intros E p q H Z NI; [simpl; auto|].
  destruct H as (p' & S & H). simpl map; intros [W|W].
  - destruct l as [u o|u o r|u r]; simpl in W; subst u; simpl in E.
    + destruct (teq t t); [discriminate|congruence].
    + unfold tstep in S; simpl in S; destruct (teq t t); [|congruence]. destruct S as [-> ->].
      assert (A : ~ In t (map twho tr)) by (refine (IH E _ _ H Z _); discriminate).
      rewrite (thr_absent t tr A _ _ H) in Z; simpl in Z; discriminate.
    + destruct (teq t t); [discriminate|congruence].
  - assert (E' : proj t (hist tr) = []).
    { destruct l as [u o|u o r|u r]; simpl in E; auto; destruct (teq t u); [discriminate|auto|discriminate|auto]. }
    destruct p' as [|o|o r]; [|refine (IH E' _ _ H Z _ W); discriminate..].
    unfold tstep in S; destruct (teq t (twho l)) as [W'|]; [|congruence].
    destruct l as [u o|u o r|u r]; simpl in W'; subst u; simpl in E.
    + destruct S; discriminate.
    + destruct S; discriminate.
    + destruct (teq t t); [discriminate|congruence].
Qed.

Lemma tcomplete_present t tr : forall p q, thr t p tr q -> lined q = 0 -> In t (map twho tr) ->
  thr t p (tcomplete tr) PIdle.
Proof.
  induction tr as [|l tr IH]; intros p q H Z W; [destruct W|].
  destruct H as (p' & S & H).
  destruct (teq t (twho l)) as [E|N].
  - destruct l as [u o|u o r|u r]; simpl in E; subst u; pose proof S as S0;
      unfold tstep in S; simpl in S; (destruct (teq t t); [|congruence]); simpl tcomplete.
    + destruct S as [-> ->]. destruct (proj t (hist tr)) eqn:P.
      * apply tcomplete_absent. refine (thr_quiet t tr P _ _ H Z _); discriminate.
      * exists (PCalled o); split; [exact S0|]. apply (IH _ _ H Z).
        destruct (in_dec teq t (map twho tr)) as [|A]; [assumption|]. rewrite (proj_absent t tr A) in P; discriminate.
    + destruct S as [-> ->]. exists (PLined o r); split; [exact S0|]. apply (IH _ _ H Z).
      destruct (in_dec teq t (map twho tr)) as [|A]; [assumption|].
      rewrite (thr_absent t tr A _ _ H) in Z; simpl in Z; discriminate.
    + destruct S as [_ ->]. exists PIdle; split; [exact S0|].
      destruct (in_dec teq t (map twho tr)) as [A|A]; [exact (IH _ _ H Z A) | apply tcomplete_absent; exact A].
  - unfold tstep in S; destruct (teq t (twho l)); [congruence|subst p'].
    apply tcomplete_cons; [exact N|]. apply (IH _ _ H Z). destruct W as [W|W]; [congruence|exact W].
Qed.

(* Lemme générique : chaque opération a son point de linéarisation entre son appel et son retour ([thr], fil par fil, les
   opérations en cours comprises), et la suite des points est légale ; alors l'histoire est linéarisable. *)
Theorem lp_linearizable (s0 : St) (tr : list tev) :
  (forall t, exists p, thr t PIdle tr p) -> legal (ops (tlins tr)) s0 -> linearizable s0 (hist tr).
Proof.
  intros H L.
  destruct (close_lined (map twho tr) tr H) as (ex & R & Li & F).
  assert (D : forall t, thr t PIdle (tcomplete (tr ++ ex)) PIdle).
  { intro t. destruct (F t) as (p & Hp & Q).
    assert (Z : lined p = 0).
    { apply Q. destruct (in_dec teq t (map twho tr)) as [A|A]; [auto|right].
      destruct (H t) as (p0 & H0); exists p0; split; [exact H0|]. rewrite (thr_absent t tr A _ _ H0); reflexivity. }
    destruct (in_dec teq t (map twho (tr ++ ex))) as [A|A];
      [exact (tcomplete_present t _ _ _ Hp Z A) | apply tcomplete_absent; exact A]. }
  assert (E : tlins (tcomplete (tr ++ ex)) = tlins tr) by (rewrite tlins_tcomplete, tlins_app, Li; apply app_nil_r).
  exists (hist ex), (tlins tr).
  split; [exact R|split; [exact L|]].
  rewrite <- hist_app, <- hist_tcomplete, <- E.
  split; [intro t; exact (thr_proj t _ PIdle (D t)) | exact (thr_prec _ D)].
Qed.
End HW.

(* ---------- 3. Applications ---------- *)
(* pile de Treiber : appels et retours d'une exécution, points de linéarisation et pas internes effacés *)
Module TreiberHW.
Import Treiber.
Fixpoint history (ls : list lab) : list (event tid op res) :=
  match ls with
  | [] => [] | LCall t o :: q => EInv t o :: history q | LRet t r :: q => ERes t r :: history q | _ :: q => history q end.
Fixpoint trace (ls : list lab) : list (@tev tid op res) :=
  match ls with
  | [] => [] | LCall t o :: q => TCall t o :: trace q | LLin t o r :: q => TLin t o r :: trace q
  | LRet t r :: q => TRet t r :: trace q | LTau _ :: q => trace q end.
Definition gp (p : pend) : @HerlihyWing.pend op res :=
  match p with PIdle => HerlihyWing.PIdle | PCalled o => HerlihyWing.PCalled o | PLined o r => HerlihyWing.PLined o r end.

Lemma op_eqb_eq a b : op_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.
Lemma res_eqb_eq a b : res_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.

Lemma hist_trace ls : hist (trace ls) = history ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite ?IH; auto. Qed.
Lemma lins_trace ls : ops (tlins (trace ls)) = lins ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite <- ?IH; auto. Qed.
Lemma acc_thr t ls : forall p q, acc t p ls = Some q -> thr Nat.eq_dec t (gp p) (trace ls) (gp q).
Proof.
  induction ls as [|l ls IH]; simpl; intros p q H; [injection H as <-; reflexivity|].
  destruct (ev_step t p l) as [p'|] eqn:E; [|discriminate]. apply IH in H.
  destruct l as [u o|u o r|u r|u]; simpl in *; [..|injection E as <-; exact H];
    exists (gp p'); (split; [|exact H]); unfold tstep; simpl;
    destruct (Nat.eq_dec t u) as [<-|N]; rewrite ?Nat.eqb_refl in E;
    try (apply Nat.eqb_neq in N; rewrite N in E; injection E as <-; reflexivity);
    destruct p; try discriminate; simpl.
  - injection E as <-; auto.
  - destruct (op_eqb o o0) eqn:Q; [|discriminate]; injection E as <-; apply op_eqb_eq in Q; subst; auto.
  - destruct (res_eqb r r0) eqn:Q; [|discriminate]; injection E as <-; apply res_eqb_eq in Q; subst; eauto.
Qed.
Lemma run_legal l : forall s s', seq_run l s = Some s' -> legal seq_apply l s.
Proof.
  induction l as [|[o r] l IH]; simpl; intros s s' H; [exact I|].
  destruct (seq_apply o s) as [r' s1]; destruct (res_eqb r r') eqn:Q; [|discriminate].
  apply res_eqb_eq in Q; simpl; split; [congruence | eauto].
Qed.

Lemma run_thr ls c : run ls c -> forall t, exists p, thr Nat.eq_dec t HerlihyWing.PIdle (trace ls) p.
Proof. intros R t; destruct (protocol ls c R t) as (p & H & _); exists (gp p); exact (acc_thr t ls PIdle p H). Qed.

Theorem well_formed ls c : run ls c -> wf Nat.eq_dec (history ls).
Proof. intro R; rewrite <- hist_trace; exact (hist_wf _ _ (run_thr ls c R)). Qed.

(* l'histoire d'appels et de retours de toute exécution est linéarisable pour la pile séquentielle, depuis la pile vide *)
Theorem linearizable ls c : run ls c -> HerlihyWing.linearizable Nat.eq_dec seq_apply [] (history ls).
Proof.
  intro R; rewrite <- hist_trace; apply lp_linearizable; [exact (run_thr ls c R)|].
  rewrite lins_trace; exact (run_legal _ _ _ (history_legal ls c R)).
Qed.
End TreiberHW.

(* file SPSC bornée à [N] cases : les fils sont les deux rôles *)
Module SpscHW.
Import Spsc.
Definition role_dec (a b : role) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Fixpoint history (ls : list lab) : list (event role qop qres) :=
  match ls with
  | [] => [] | LCall t o :: q => EInv t o :: history q | LRet t r :: q => ERes t r :: history q | _ :: q => history q end.
Fixpoint trace (ls : list lab) : list (@tev role qop qres) :=
  match ls with
  | [] => [] | LCall t o :: q => TCall t o :: trace q | LLin t o r :: q => TLin t o r :: trace q
  | LRet t r :: q => TRet t r :: trace q | LTau _ :: q => trace q end.
Definition gp (p : pend) : @HerlihyWing.pend qop qres :=
  match p with PIdle => HerlihyWing.PIdle | PCalled o => HerlihyWing.PCalled o | PLined o r => HerlihyWing.PLined o r end.

Lemma role_eqb_refl a : role_eqb a a = true.
Proof. destruct a; reflexivity. Qed.
Lemma role_eqb_neq a b : a <> b -> role_eqb a b = false.
Proof. destruct a, b; simpl; congruence. Qed.
Lemma qop_eqb_eq a b : qop_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.
Lemma qres_eqb_eq a b : qres_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.

Lemma hist_trace ls : hist (trace ls) = history ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite ?IH; auto. Qed.
Lemma lins_trace ls : ops (tlins (trace ls)) = lins ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite <- ?IH; auto. Qed.
Lemma acc_thr t ls : forall p q, acc t p ls = Some q -> thr role_dec t (gp p) (trace ls) (gp q).
Proof.
  induction ls as [|l ls IH]; simpl; intros p q H; [injection H as <-; reflexivity|].
  destruct (ev_step t p l) as [p'|] eqn:E; [|discriminate]. apply IH in H.
  destruct l as [u o|u o r|u r|u]; simpl in *; [..|injection E as <-; exact H];
    exists (gp p'); (split; [|exact H]); unfold tstep; simpl;
    destruct (role_dec t u) as [<-|N]; rewrite ?role_eqb_refl in E;
    try (rewrite (role_eqb_neq t u N) in E; injection E as <-; reflexivity);
    destruct p; try discriminate; simpl.
  - injection E as <-; auto.
  - destruct (qop_eqb o o0) eqn:Q; [|discriminate]; injection E as <-; apply qop_eqb_eq in Q; subst; auto.
  - destruct (qres_eqb r r0) eqn:Q; [|discriminate]; injection E as <-; apply qres_eqb_eq in Q; subst; eauto.
Qed.
Lemma run_legal N l : forall s s', qrun N l s = Some s' -> legal (qapply N) l s.
Proof.
  induction l as [|[o r] l IH]; simpl; intros s s' H; [exact I|].
  destruct (qapply N o s) as [r' s1]; destruct (qres_eqb r r') eqn:Q; [|discriminate].
  apply qres_eqb_eq in Q; simpl; split; [congruence | eauto].
Qed.

Lemma run_thr N ls c : 0 < N -> run N ls c -> forall t, exists p, thr role_dec t HerlihyWing.PIdle (trace ls) p.
Proof. intros Npos R t; destruct (protocol N Npos ls c R t) as (p & H & _); exists (gp p); exact (acc_thr t ls PIdle p H). Qed.

Theorem well_formed N ls c : 0 < N -> run N ls c -> wf role_dec (history ls).
Proof. intros Npos R; rewrite <- hist_trace; exact (hist_wf _ _ (run_thr N ls c Npos R)). Qed.

(* l'histoire d'appels et de retours de toute exécution est linéarisable pour la file séquentielle de capacité [N], depuis la file vide *)
Theorem linearizable N ls c : 0 < N -> run N ls c -> HerlihyWing.linearizable role_dec (qapply N) [] (history ls).
Proof.
  intros Npos R; rewrite <- hist_trace; apply lp_linearizable; [exact (run_thr N ls c Npos R)|].
  rewrite lins_trace; exact (run_legal _ _ _ _ (history_legal N Npos ls c R)).
Qed.
End SpscHW.

(* file de Michael-Scott *)
Module MsqHW.
Import Msq.
Fixpoint history (ls : list lab) : list (event tid op res) :=
  match ls with
  | [] => [] | LCall t o :: q => EInv t o :: history q | LRet t r :: q => ERes t r :: history q | _ :: q => history q end.
Fixpoint trace (ls : list lab) : list (@tev tid op res) :=
  match ls with
  | [] => [] | LCall t o :: q => TCall t o :: trace q | LLin t o r :: q => TLin t o r :: trace q
  | LRet t r :: q => TRet t r :: trace q | LTau _ :: q => trace q end.
Definition gp (p : pend) : @HerlihyWing.pend op res :=
  match p with PIdle => HerlihyWing.PIdle | PCalled o => HerlihyWing.PCalled o | PLined o r => HerlihyWing.PLined o r end.

Lemma op_eqb_eq a b : op_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.
Lemma res_eqb_eq a b : res_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; try discriminate; auto; intro H; apply Nat.eqb_eq in H; congruence. Qed.

Lemma hist_trace ls : hist (trace ls) = history ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite ?IH; auto. Qed.
Lemma lins_trace ls : ops (tlins (trace ls)) = lins ls.
Proof. induction ls as [|[] ls IH]; simpl; auto; rewrite <- ?IH; auto. Qed.
Lemma acc_thr t ls : forall p q, acc t p ls = Some q -> thr Nat.eq_dec t (gp p) (trace ls) (gp q).
Proof.
  induction ls as [|l ls IH]; simpl; intros p q H; [injection H as <-; reflexivity|].
  destruct (ev_step t p l) as [p'|] eqn:E; [|discriminate]. apply IH in H.
  destruct l as [u o|u o r|u r|u]; simpl in *; [..|injection E as <-; exact H];
    exists (gp p'); (split; [|exact H]); unfold tstep; simpl;
    destruct (Nat.eq_dec t u) as [<-|N]; rewrite ?Nat.eqb_refl in E;
    try (apply Nat.eqb_neq in N; rewrite N in E; injection E as <-; reflexivity);
    destruct p; try discriminate; simpl.
  - injection E as <-; auto.
  - destruct (op_eqb o o0) eqn:Q; [|discriminate]; injection E as <-; apply op_eqb_eq in Q; subst; auto.
  - destruct (res_eqb r r0) eqn:Q; [|discriminate]; injection E as <-; apply res_eqb_eq in Q; subst; eauto.
Qed.
Lemma run_legal l : forall s s', qrun l s = Some s' -> legal qapply l s.
Proof.
  induction l as [|[o r] l IH]; simpl; intros s s' H; [exact I|].
  destruct (qapply o s) as [r' s1]; destruct (res_eqb r r') eqn:Q; [|discriminate].
  apply res_eqb_eq in Q; simpl; split; [congruence | eauto].
Qed.

Lemma run_thr ls c : run ls c -> forall t, exists p, thr Nat.eq_dec t HerlihyWing.PIdle (trace ls) p.
Proof. intros R t; destruct (protocol ls c R t) as (p & H & _); exists (gp p); exact (acc_thr t ls PIdle p H). Qed.

Theorem well_formed ls c : run ls c -> wf Nat.eq_dec (history ls).
Proof. intro R; rewrite <- hist_trace; exact (hist_wf _ _ (run_thr ls c R)). Qed.

(* l'histoire d'appels et de retours de toute exécution est linéarisable pour la file séquentielle, depuis la file vide *)
Theorem linearizable ls c : run ls c -> HerlihyWing.linearizable Nat.eq_dec qapply [] (history ls).
Proof.
  intro R; rewrite <- hist_trace; apply lp_linearizable; [exact (run_thr ls c R)|].
  rewrite lins_trace; exact (run_legal _ _ _ (history_legal ls c R)).
Qed.
End MsqHW.

Print Assumptions lp_linearizable.
Print Assumptions TreiberHW.well_formed.
Print Assumptions TreiberHW.linearizable.
Print Assumptions SpscHW.well_formed.
Print Assumptions SpscHW.linearizable.
Print Assumptions MsqHW.well_formed.
Print Assumptions MsqHW.linearizable.
