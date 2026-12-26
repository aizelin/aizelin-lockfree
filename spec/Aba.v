(* Pile de Treiber avec libération et réutilisation des nœuds : problème ABA et compteur de version.
   Bibliothèque standard seule, aucun axiome.

   Modèle : celui de [Treiber.v] (consistance séquentielle, pas atomiques), plus un allocateur.  [rfree] est la liste des
   nœuds rendus ; une allocation prend le nœud libre d'indice [k], choisi par l'ordonnanceur, ou une adresse fraîche si [k]
   dépasse la liste.  Un pop réussi rend son nœud par un pas séparé ; un push dont le CAS échoue rend son nœud privé.
   La tête est la paire (adresse, compteur), lue en un pas ; chaque CAS réussi incrémente le compteur.  Le paramètre [ver]
   choisit ce que compare le CAS : l'adresse seule ([false], fautif) ou la paire ([true]).

   Hypothèses du modèle : compteur non borné (entier naturel : pas de débordement) ; CAS sur la paire en un pas ; mémoire à
   type stable (un nœud rendu reste lisible et peut être réalloué comme nœud, jamais rendu au système) ; lecture d'un nœud
   (valeur et suivant) en un pas.  Les étiquettes sont celles de [Treiber.v]. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinLockfree Require Import Treiber.
From AizelinLockfree Require HerlihyWing.

(* ---------- Mémoire et programme ---------- *)
Inductive rpc :=
| APuLoad                                   (* push : lire la tête et le compteur *)
| APuAlloc (h g : nat)                      (* lu (h, g) : allouer un nœud (v, h) *)
| APuCas (n h g : nat)                      (* CAS(tête, (h, g), (n, g + 1)) *)
| APoLoad                                   (* pop : lire la tête et le compteur *)
| APoRead (h g : nat)                       (* lire le nœud h *)
| APoCas (h g v nx : nat).                  (* CAS(tête, (h, g), (nx, g + 1)), renvoie v *)

Inductive rstate :=
| AIdle
| ARun (o : op) (p : rpc)
| AFree (r : res) (h : addr)                (* pop linéarisé : rendre le nœud h *)
| ARt (o : op) (r : res).

Record rcfg := rmk
  { rhd : addr; rtag : nat; rhp : heap; rnxt : addr; rfree : list addr; rth : tid -> rstate; rab : list nat (* fantôme *) }.

Definition rinit : rcfg := rmk 0 0 (fun _ => None) 1 [] (fun _ => AIdle) [].

Definition rstart (o : op) : rpc := match o with Push _ => APuLoad | Pop => APoLoad end.
Definition rset (c : rcfg) t s := rmk (rhd c) (rtag c) (rhp c) (rnxt c) (rfree c) (upd (rth c) t s) (rab c).

Fixpoint drop_nth (k : nat) (l : list addr) : list addr :=
  match l with [] => [] | x :: q => match k with 0 => q | S k' => x :: drop_nth k' q end end.

(* (nœud alloué, liste libre restante, prochaine adresse fraîche) *)
Definition alloc (c : rcfg) (k : nat) : addr * list addr * addr :=
  match nth_error (rfree c) k with
  | Some a => (a, drop_nth k (rfree c), rnxt c)
  | None => (rnxt c, rfree c, S (rnxt c))
  end.

Definition cas_ok (ver : bool) (c : rcfg) (h g : nat) : bool := Nat.eqb (rhd c) h && (negb ver || Nat.eqb (rtag c) g).

(* un pas du fil [t] ; [i] : opération appelée si le fil est au repos ; [k] : choix de l'allocateur *)
Definition rstepI (ver : bool) (c : rcfg) (t : tid) (i : op) (k : nat) : option (lab * rcfg) :=
  match rth c t with
  | AIdle => Some (LCall t i, rset c t (ARun i (rstart i)))
  | ARun (Push v) APuLoad => Some (LTau t, rset c t (ARun (Push v) (APuAlloc (rhd c) (rtag c))))
  | ARun (Push v) (APuAlloc h g) =>
      let '(n, fr, nx) := alloc c k in
      Some (LTau t, rmk (rhd c) (rtag c) (hset (rhp c) n (v, h)) nx fr (upd (rth c) t (ARun (Push v) (APuCas n h g))) (rab c))
  | ARun (Push v) (APuCas n h g) =>
      if cas_ok ver c h g
      then Some (LLin t (Push v) Ack,
                 rmk n (S (rtag c)) (rhp c) (rnxt c) (rfree c) (upd (rth c) t (ARt (Push v) Ack))
                     (snd (seq_apply (Push v) (rab c))))
      else Some (LTau t, rmk (rhd c) (rtag c) (rhp c) (rnxt c) (n :: rfree c) (upd (rth c) t (ARun (Push v) APuLoad)) (rab c))
  | ARun Pop APoLoad =>
      if Nat.eqb (rhd c) 0
      then Some (LLin t Pop Empty,
                 rmk (rhd c) (rtag c) (rhp c) (rnxt c) (rfree c) (upd (rth c) t (ARt Pop Empty)) (snd (seq_apply Pop (rab c))))
      else Some (LTau t, rset c t (ARun Pop (APoRead (rhd c) (rtag c))))
  | ARun Pop (APoRead h g) =>
      match rhp c h with
      | Some (v, nx) => Some (LTau t, rset c t (ARun Pop (APoCas h g v nx)))
      | None => None
      end
  | ARun Pop (APoCas h g v nx) =>
      if cas_ok ver c h g
      then Some (LLin t Pop (Val v),
                 rmk nx (S (rtag c)) (rhp c) (rnxt c) (rfree c) (upd (rth c) t (AFree (Val v) h))
                     (snd (seq_apply Pop (rab c))))
      else Some (LTau t, rset c t (ARun Pop APoLoad))
  | AFree r h => Some (LTau t, rmk (rhd c) (rtag c) (rhp c) (rnxt c) (h :: rfree c) (upd (rth c) t (ARt Pop r)) (rab c))
  | ARt _ r => Some (LRet t r, rset c t AIdle)
  | ARun _ _ => None
  end.

Definition rstep (ver : bool) (c : rcfg) (l : lab) (c' : rcfg) : Prop := exists t i k, rstepI ver c t i k = Some (l, c').

Inductive rrun (ver : bool) : list lab -> rcfg -> Prop :=
| rrun_init : rrun ver [] rinit
| rrun_step ls c l c' : rrun ver ls c -> rstep ver c l c' -> rrun ver (ls ++ [l]) c'.

(* ---------- Invariant (version à compteur) ---------- *)
(* [Chain h a ns l] : la liste chaînée depuis [a] passe par les nœuds [ns] et contient les valeurs [l] *)
Inductive Chain (h : heap) : addr -> list addr -> list nat -> Prop :=
| ChNil : Chain h 0 [] []
| ChCons a v nx ns l : a <> 0 -> h a = Some (v, nx) -> Chain h nx ns l -> Chain h a (a :: ns) (v :: l).

(* le nœud tenu par un fil : privé avant son push, ou retiré et pas encore rendu *)
Definition own (s : rstate) : option addr :=
  match s with ARun (Push _) (APuCas n _ _) => Some n | AFree _ h => Some h | _ => None end.

Definition ainv (c : rcfg) (s : rstate) : Prop :=
  match s with
  | AIdle | AFree _ _ | ARt _ _ => True
  | ARun (Push _) APuLoad => True
  | ARun (Push _) (APuAlloc h g) => g <= rtag c /\ (g = rtag c -> rhd c = h)
  | ARun (Push v) (APuCas n h g) => g <= rtag c /\ (g = rtag c -> rhd c = h) /\ rhp c n = Some (v, h)
  | ARun Pop APoLoad => True
  | ARun Pop (APoRead h g) => h <> 0 /\ h < rnxt c /\ g <= rtag c /\ (g = rtag c -> rhd c = h)
  | ARun Pop (APoCas h g v nx) => h <> 0 /\ g <= rtag c /\ (g = rtag c -> rhd c = h /\ rhp c h = Some (v, nx))
  | ARun _ _ => False
  end.

Record RInv (c : rcfg) (ns : list addr) : Prop := {
  r_chain : Chain (rhp c) (rhd c) ns (rab c);
  r_nodup : NoDup (ns ++ rfree c);
  r_range : forall a, In a (ns ++ rfree c) -> a <> 0 /\ a < rnxt c;
  r_own : forall t a, own (rth c t) = Some a -> a <> 0 /\ a < rnxt c /\ ~ In a (ns ++ rfree c);
  r_excl : forall t u a, own (rth c t) = Some a -> own (rth c u) = Some a -> t = u;
  r_alloc : forall a, a <> 0 -> a < rnxt c -> rhp c a <> None;
  r_pos : 1 <= rnxt c;
  r_th : forall t, ainv c (rth c t) }.

Lemma rinv_init : RInv rinit [].
Proof.
  constructor; simpl; try (intros; contradiction); try (intros; discriminate); try (intros; lia); try constructor.
Qed.

Lemma upd_cases {A} (f : nat -> A) t x u : (t = u /\ upd f t x u = x) \/ (t <> u /\ upd f t x u = f u).
Proof. unfold upd; destruct (Nat.eqb t u) eqn:Q; [left; apply Nat.eqb_eq in Q | right; apply Nat.eqb_neq in Q]; auto. Qed.

Lemma Chain_frame h a ns l x y : Chain h a ns l -> ~ In x ns -> Chain (hset h x y) a ns l.
Proof.
  intros C; induction C as [|a v nx ns l Ha Hh C IH]; intro N; [constructor|].
  econstructor; [exact Ha | | apply IH; intro; apply N; right; assumption].
  unfold hset; destruct (Nat.eqb x a) eqn:Q; [apply Nat.eqb_eq in Q; exfalso; apply N; left; auto | exact Hh].
Qed.

Lemma Chain_hd h a ns l : Chain h a ns l -> a <> 0 -> exists ns', ns = a :: ns'.
Proof. intros C N; destruct C; [congruence | eauto]. Qed.

Lemma Chain_step h a ns l v nx : Chain h a ns l -> a <> 0 -> h a = Some (v, nx) ->
  exists ns' l', ns = a :: ns' /\ l = v :: l' /\ Chain h nx ns' l'.
Proof.
  intros C N E; destruct C as [|a w y ns l Ha Hh C]; [congruence|].
  rewrite Hh in E; injection E as <- <-; eauto.
Qed.

Lemma Chain_zero h ns l : Chain h 0 ns l -> ns = [] /\ l = [].
Proof. intro C; inversion C; subst; [auto | congruence]. Qed.

(* la mise à jour d'un seul fil préserve les clauses de possession si le nœud qu'il tient est le même ou aucun *)
Lemma own_upd (th : tid -> rstate) t s u a :
  own (upd th t s u) = Some a -> (t = u /\ own s = Some a) \/ (t <> u /\ own (th u) = Some a).
Proof. destruct (upd_cases th t s u) as [[E ->]|[E ->]]; auto. Qed.

(* un pas local : seul l'état de [t] change, il ne tient aucun nœud nouveau *)
Lemma rinv_local c ns t s :
  RInv c ns -> ainv c s -> (forall a, own s = Some a -> own (rth c t) = Some a) -> RInv (rset c t s) ns.
Proof.
  intros I T O; destruct I as [C ND RG OW EX AL PS TH]; constructor; simpl; auto.
  - intros u a H; apply own_upd in H; destruct H as [[<- H]|[_ H]]; [exact (OW t a (O a H)) | exact (OW u a H)].
  - intros u w a H K; apply own_upd in H; apply own_upd in K.
    destruct H as [[<- H]|[_ H]], K as [[<- K]|[_ K]]; auto.
    + exact (EX t w a (O a H) K).
    + exact (EX u t a H (O a K)).
    + exact (EX u w a H K).
  - intro u; destruct (upd_cases (rth c) t s u) as [[_ ->]|[_ ->]]; [exact T | exact (TH u)].
Qed.

(* après un CAS réussi le compteur a monté : les conditions « compteur inchangé » des autres fils sont vides *)
Lemma ainv_bump c c' s : ainv c s -> rtag c' = S (rtag c) -> rhp c' = rhp c -> rnxt c' = rnxt c -> ainv c' s.
Proof.
  intros T Et Eh En.
  destruct s as [|[v|] [|h g|n h g| |h g|h g v0 nx]| |]; simpl in *; auto; rewrite ?Et, ?Eh, ?En.
  - destruct T; split; [lia | intro; lia].
  - destruct T as (A & _ & B); split; [lia | split; [intro; lia | exact B]].
  - destruct T as (A & B & D & _); split; [auto | split; [auto | split; [lia | intro; lia]]].
  - destruct T as (A & D & _); split; [auto | split; [lia | intro; lia]].
Qed.

Lemma drop_nth_incl k : forall l x, In x (drop_nth k l) -> In x l.
Proof.
  induction k; intros [|y l] x; simpl; auto. intros [H|H]; auto.
Qed.

Lemma drop_nth_nodup ns : forall fr k x, NoDup (ns ++ fr) -> nth_error fr k = Some x ->
  NoDup (ns ++ drop_nth k fr) /\ ~ In x (ns ++ drop_nth k fr).
Proof.
  intros fr k x ND E.
  assert (P : exists a b, fr = a ++ x :: b /\ drop_nth k fr = a ++ b).
  { clear ND. revert fr E; induction k; intros [|y l] E; try discriminate; simpl in E.
    - injection E as ->; exists [], l; auto.
    - destruct (IHk l E) as (a & b & -> & H); exists (y :: a), b; simpl; rewrite H; auto. }
  destruct P as (a & b & -> & ->). rewrite app_assoc in ND |- *.
  apply NoDup_remove in ND; exact ND.
Qed.

(* allocation : le nœud obtenu n'est ni dans la pile, ni libre, ni tenu ; il est écrit *)
Lemma rinv_alloc c ns t v h g k n fr nx :
  RInv c ns -> rth c t = ARun (Push v) (APuAlloc h g) -> alloc c k = (n, fr, nx) ->
  RInv (rmk (rhd c) (rtag c) (hset (rhp c) n (v, h)) nx fr (upd (rth c) t (ARun (Push v) (APuCas n h g))) (rab c)) ns.
Proof.
  intros I E A.
  pose proof (r_th _ _ I t) as T; rewrite E in T; simpl in T; destruct T as [Tg Th].
  assert (F : n <> 0 /\ n < nx /\ rnxt c <= nx /\ NoDup (ns ++ fr) /\ ~ In n (ns ++ fr)
              /\ (forall a, In a (ns ++ fr) -> In a (ns ++ rfree c))
              /\ (forall u, own (rth c u) <> Some n)
              /\ (forall a, a < nx -> a = n \/ a < rnxt c)).
  { unfold alloc in A; destruct (nth_error (rfree c) k) as [x|] eqn:Q; injection A as <- <- <-.
    - assert (Ix : In x (ns ++ rfree c)) by (apply in_or_app; right; eapply nth_error_In; exact Q).
      destruct (r_range _ _ I x Ix) as [X0 X1].
      destruct (drop_nth_nodup ns (rfree c) k x (r_nodup _ _ I) Q) as [D1 D2].
      repeat split; auto.
      + intros a Ha; apply in_app_or in Ha; apply in_or_app; destruct Ha as [Ha|Ha]; [auto | right; eapply drop_nth_incl; exact Ha].
      + intros u Hu; destruct (r_own _ _ I u x Hu) as (_ & _ & N); contradiction.
    - pose proof (r_pos _ _ I). repeat split; auto; try lia.
      + exact (r_nodup _ _ I).
      + intro Hn; destruct (r_range _ _ I _ Hn); lia.
      + intros u Hu; destruct (r_own _ _ I u _ Hu) as (_ & L & _); lia. }
  destruct F as (N0 & N1 & Nx & ND & NI & Sub & NO & Lt).
  assert (Nns : ~ In n ns) by (intro H; apply NI, in_or_app; auto).
  destruct I as [C _ RG OW EX AL PS TH]; constructor; simpl.
  - apply Chain_frame; assumption.
  - exact ND.
  - intros a Ha; destruct (RG a (Sub a Ha)); split; [auto | lia].
  - intros u a H; apply own_upd in H; destruct H as [[_ H]|[_ H]].
    + injection H as <-; auto.
    + destruct (OW u a H) as (A0 & A1 & A2); repeat split; [auto | lia | intro; apply A2, Sub; assumption].
  - intros u w a H K; apply own_upd in H; apply own_upd in K.
    destruct H as [[<- H]|[_ H]], K as [[<- K]|[_ K]]; auto.
    + injection H as <-; destruct (NO w K).
    + injection K as <-; destruct (NO u H).
    + exact (EX u w a H K).
  - intros a A0 A1; unfold hset; destruct (Nat.eqb n a) eqn:Q; [discriminate|].
    apply Nat.eqb_neq in Q. destruct (Lt a A1) as [->|L]; [congruence | auto].
  - lia.
  - intro u; destruct (upd_cases (rth c) t (ARun (Push v) (APuCas n h g)) u) as [[_ ->]|[Ne ->]].
    + simpl; repeat split; auto. unfold hset; rewrite Nat.eqb_refl; reflexivity.
    + pose proof (TH u) as Tu; specialize (NO u).
      assert (Hhd : rhd c <> 0 -> rhd c <> n).
      { intros Z X. destruct (Chain_hd _ _ _ _ C Z) as (ns' & Ens). apply Nns; rewrite Ens, X; left; reflexivity. }
      destruct (rth c u) as [|[w|] [|a b|m a b| |a b|a b w0 y]| |] eqn:Eu; simpl in *; auto.
      * destruct Tu as (X & Y & Z); repeat split; auto. unfold hset; destruct (Nat.eqb n m) eqn:Q; [|exact Z].
        apply Nat.eqb_eq in Q; exfalso; apply NO; rewrite ?Eu; simpl; rewrite Q; reflexivity.
      * destruct Tu as (X & Y & Z & W); repeat split; auto; lia.
      * destruct Tu as (X & Y & Z); split; [auto|split; [auto|]]. intro G; destruct (Z G) as [Z1 Z2]; split; [exact Z1|].
        unfold hset; destruct (Nat.eqb n a) eqn:Q; [|exact Z2].
        apply Nat.eqb_eq in Q; exfalso; apply Hhd; congruence.
Qed.

(* rendre un nœud tenu (push échoué ou pop) *)
Lemma rinv_release c ns t n s :
  RInv c ns -> own (rth c t) = Some n -> own s = None -> ainv c s ->
  RInv (rmk (rhd c) (rtag c) (rhp c) (rnxt c) (n :: rfree c) (upd (rth c) t s) (rab c)) ns.
Proof.
  intros I O Os T. destruct (r_own _ _ I t n O) as (N0 & N1 & N2).
  pose proof (r_excl _ _ I) as EX.
  destruct I as [C ND RG OW _ AL PS TH].
  assert (M : forall a, In a (ns ++ n :: rfree c) <-> a = n \/ In a (ns ++ rfree c)).
  { intro a; rewrite !in_app_iff; simpl; intuition. }
  constructor; simpl; auto.
  - apply (NoDup_Add (a := n) (l := ns ++ rfree c)); [apply Add_app | auto].
  - intros a Ha; apply M in Ha; destruct Ha as [->|Ha]; auto.
  - intros u a H; apply own_upd in H; destruct H as [[_ H]|[Ne H]]; [congruence|].
    destruct (OW u a H) as (A0 & A1 & A2); repeat split; auto.
    intro K; apply M in K; destruct K as [->|K]; [|contradiction]. apply Ne. exact (EX t u n O H).
  - intros u w a H K; apply own_upd in H; apply own_upd in K.
    destruct H as [[_ H]|[_ H]]; [congruence|]. destruct K as [[_ K]|[_ K]]; [congruence|]. exact (EX u w a H K).
  - intro u; destruct (upd_cases (rth c) t s u) as [[_ ->]|[_ ->]]; [exact T | exact (TH u)].
Qed.

Lemma cas_ok_ver c h g : cas_ok true c h g = true -> rhd c = h /\ rtag c = g.
Proof. unfold cas_ok; simpl; intro H; apply andb_prop in H; destruct H; split; apply Nat.eqb_eq; assumption. Qed.

(* spécification d'un pas : invariant et linéarisation correcte *)
Lemma rstepI_spec c ns t i k l c' : RInv c ns -> rstepI true c t i k = Some (l, c') ->
  (exists ns', RInv c' ns') /\
  (forall u o r, l = LLin u o r -> seq_apply o (rab c) = (r, rab c')) /\
  (match l with LLin _ _ _ => True | _ => rab c' = rab c end).
Proof.
  intros I S. unfold rstepI in S. pose proof (r_th _ _ I t) as T.
  destruct (rth c t) as [|[v|] [|h g|n h g| |h g|h g w nx]|r h|o r] eqn:E; try discriminate; simpl in T.
  - (* appel *)
    injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
    exists ns; apply rinv_local; [exact I | destruct i; exact Logic.I | destruct i; intros; discriminate].
  - (* lecture de tête, push *)
    injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
    exists ns; apply rinv_local; [exact I | simpl; auto | intros; discriminate].
  - (* allocation *)
    destruct (alloc c k) as [[n fr] nx] eqn:A. injection S as <- <-.
    split; [|split; [intros; discriminate | reflexivity]].
    exists ns; eapply rinv_alloc; eassumption.
  - (* CAS de push *)
    destruct T as (Tg & Th & Tn). destruct (cas_ok true c h g) eqn:Q.
    + injection S as <- <-. apply cas_ok_ver in Q; destruct Q as [Qh Qg].
      split; [|split; [intros u o r H; injection H as <- <- <-; reflexivity | exact Logic.I]].
      assert (O : own (rth c t) = Some n) by (rewrite E; reflexivity).
      destruct (r_own _ _ I t n O) as (N0 & N1 & N2).
      pose proof (r_excl _ _ I) as EX.
      destruct I as [C ND RG OW _ AL PS TH].
      exists (n :: ns); constructor; simpl; auto.
      * econstructor; [exact N0 | exact Tn | rewrite <- Qh; exact C].
      * constructor; assumption.
      * intros a [<-|Ha]; auto.
      * intros u a H; apply own_upd in H; destruct H as [[_ H]|[Ne H]]; [discriminate|].
        destruct (OW u a H) as (A0 & A1 & A2); repeat split; auto.
        intros [<-|K]; [apply Ne; exact (EX t u n O H) | contradiction].
      * intros u w a H K; apply own_upd in H; apply own_upd in K.
        destruct H as [[_ H]|[_ H]]; [discriminate|]. destruct K as [[_ K]|[_ K]]; [discriminate|]. exact (EX u w a H K).
      * intro u; destruct (upd_cases (rth c) t (ARt (Push v) Ack) u) as [[_ ->]|[_ ->]]; [exact Logic.I|].
        eapply ainv_bump; [exact (TH u) | reflexivity | reflexivity | reflexivity].
    + injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
      exists ns; apply rinv_release; [exact I | rewrite E; reflexivity | reflexivity | exact Logic.I].
  - (* lecture de tête, pop *)
    destruct (Nat.eqb (rhd c) 0) eqn:Q.
    + injection S as <- <-. apply Nat.eqb_eq in Q.
      pose proof (r_chain _ _ I) as C; rewrite Q in C. apply Chain_zero in C; destruct C as [_ Hab].
      split; [|split; [intros u o r H; injection H as <- <- <-; simpl; rewrite Hab; reflexivity | exact Logic.I]].
      exists ns.
      rewrite Hab; simpl; rewrite <- Hab.
      apply (rinv_local c ns t (ARt Pop Empty)); [exact I | exact Logic.I | intros; discriminate].
    + injection S as <- <-. apply Nat.eqb_neq in Q.
      split; [|split; [intros; discriminate | reflexivity]].
      exists ns; apply rinv_local; [exact I | | intros; discriminate].
      simpl; repeat split; auto.
      destruct (Chain_hd _ _ _ _ (r_chain _ _ I) Q) as (ns' & Ens).
      apply (r_range _ _ I). rewrite Ens; left; reflexivity.
  - (* lecture du nœud *)
    destruct T as (T0 & T1 & Tg & Th). destruct (rhp c h) as [[w y]|] eqn:Q; try discriminate. injection S as <- <-.
    split; [|split; [intros; discriminate | reflexivity]].
    exists ns; apply rinv_local; [exact I | simpl; auto | intros; discriminate].
  - (* CAS de pop *)
    destruct T as (T0 & Tg & Th). destruct (cas_ok true c h g) eqn:Q.
    + injection S as <- <-. apply cas_ok_ver in Q; destruct Q as [Qh Qg].
      destruct (Th (eq_sym Qg)) as [_ Hh].
      pose proof (r_chain _ _ I) as C; rewrite Qh in C.
      destruct (Chain_step _ _ _ _ _ _ C T0 Hh) as (ns' & l' & Ens & Eab & Cn).
      split; [|split; [intros u o r H; injection H as <- <- <-; simpl; rewrite Eab; reflexivity | exact Logic.I]].
      pose proof (r_nodup _ _ I) as ND; rewrite Ens in ND; simpl in ND. apply NoDup_cons_iff in ND; destruct ND as [Nh ND'].
      pose proof (r_excl _ _ I) as EX.
      destruct I as [_ _ RG OW _ AL PS TH].
      rewrite Ens in RG, OW.
      exists ns'; constructor; simpl; auto.
      * rewrite Eab; simpl; exact Cn.
      * intros a Ha; apply RG; simpl; auto.
      * intros u a H; apply own_upd in H; destruct H as [[_ H]|[_ H]].
        -- injection H as <-. destruct (RG h (or_introl eq_refl)); auto.
        -- destruct (OW u a H) as (A0 & A1 & A2); repeat split; auto. intro K; apply A2; simpl; auto.
      * intros u z a H K; apply own_upd in H; apply own_upd in K.
        destruct H as [[<- H]|[_ H]], K as [[<- K]|[_ K]]; auto.
        -- injection H as <-. destruct (OW z h K) as (_ & _ & N); destruct N; simpl; auto.
        -- injection K as <-. destruct (OW u h H) as (_ & _ & N); destruct N; simpl; auto.
        -- exact (EX u z a H K).
      * intro u; destruct (upd_cases (rth c) t (AFree (Val w) h) u) as [[_ ->]|[_ ->]]; [exact Logic.I|].
        eapply ainv_bump; [exact (TH u) | reflexivity | reflexivity | reflexivity].
    + injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
      exists ns; apply rinv_local; [exact I | exact Logic.I | intros; discriminate].
  - (* libération après pop *)
    injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
    exists ns; apply rinv_release; [exact I | rewrite E; reflexivity | reflexivity | exact Logic.I].
  - (* retour *)
    injection S as <- <-. split; [|split; [intros; discriminate | reflexivity]].
    exists ns; apply rinv_local; [exact I | exact Logic.I | intros; discriminate].
Qed.

Theorem rinv_run ls c : rrun true ls c -> exists ns, RInv c ns.
Proof.
  intro R; induction R as [| ls c l c' R [ns IH] St]; [exists []; exact rinv_init|].
  destruct St as (t & i & k & H); exact (proj1 (rstepI_spec c ns t i k l c' IH H)).
Qed.

(* ---------- Linéarisabilité ---------- *)
Theorem lin_legal ls c t o r c' : rrun true ls c -> rstep true c (LLin t o r) c' -> seq_apply o (rab c) = (r, rab c').
Proof.
  intros R (t' & i & k & H). destruct (rinv_run _ _ R) as [ns I].
  destruct (rstepI_spec c ns t' i k _ c' I H) as (_ & L & _). exact (L t o r eq_refl).
Qed.

Theorem history_legal ls c : rrun true ls c -> seq_run (lins ls) [] = Some (rab c).
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [reflexivity|].
  rewrite lins_app, seq_run_app, IH.
  assert (X : match l with LLin _ _ _ => True | _ => rab c' = rab c end).
  { destruct St as (t0 & i & k & H). destruct (rinv_run _ _ R) as [ns I].
    exact (proj2 (proj2 (rstepI_spec c ns t0 i k l c' I H))). }
  destruct l as [t o | t o r | t r | t]; simpl;
    [rewrite X; reflexivity | rewrite (lin_legal ls c t o r c' R St), res_eqb_refl; reflexivity
    | rewrite X; reflexivity | rewrite X; reflexivity].
Qed.

(* protocole par fil (celui de [Treiber.v]), vrai pour les deux versions *)
Definition rrel (s : rstate) (p : pend) : Prop :=
  match s, p with
  | AIdle, PIdle => True
  | ARun o _, PCalled o' => o = o'
  | AFree r _, PLined o' r' => o' = Pop /\ r = r'
  | ARt o r, PLined o' r' => o = o' /\ r = r'
  | _, _ => False
  end.

Lemma rstepI_rel ver c t0 i k l c' : rstepI ver c t0 i k = Some (l, c') ->
  forall t p, rrel (rth c t) p -> exists p', ev_step t p l = Some p' /\ rrel (rth c' t) p'.
Proof.
  intros S t p Hr. unfold rstepI in S.
  destruct (rth c t0) as [|[v|] [|h g|n h g| |h g|h g w nx]|r h|o r] eqn:E; try discriminate;
    try (destruct (alloc c k) as [[m fr] nx']);
    try (destruct (cas_ok ver c _ _));
    try (destruct (Nat.eqb (rhd c) 0));
    try (destruct (rhp c h) as [[? ?]|]);
    try discriminate; injection S as <- <-; unfold rset, ev_step; simpl;
    destruct (Nat.eqb t0 t) eqn:Q2; simpl;
    try (apply Nat.eqb_eq in Q2; subst t0; rewrite E in Hr; rewrite upd_same; rewrite ?Nat.eqb_refl);
    try (rewrite upd_other by exact Q2; try rewrite (Nat.eqb_sym t t0), Q2; simpl);
    try (exists p; split; [reflexivity | exact Hr]);
    try (destruct p; simpl in Hr; try contradiction; try (destruct Hr as [<- <-]); try (destruct Hr as [-> <-]); try subst;
         simpl; rewrite ?Nat.eqb_refl, ?op_eqb_refl, ?res_eqb_refl; eexists; split; [reflexivity | simpl; auto]).
Qed.

Theorem protocol ver ls c : rrun ver ls c -> forall t, exists p, acc t PIdle ls = Some p /\ rrel (rth c t) p.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; intro t.
  - exists PIdle; simpl; auto.
  - destruct (IH t) as (p & Hp & Hr). rewrite acc_app, Hp; simpl.
    destruct St as (t0 & i & k & H).
    destruct (rstepI_rel ver c t0 i k l c' H t p Hr) as (p' & E & R'). exists p'; rewrite E; auto.
Qed.

(* linéarisabilité au sens de Herlihy et Wing de l'histoire d'appels et de retours de toute exécution *)
Theorem linearizable ls c : rrun true ls c ->
  HerlihyWing.linearizable Nat.eq_dec seq_apply [] (HerlihyWing.TreiberHW.history ls).
Proof.
  intro R; rewrite <- HerlihyWing.TreiberHW.hist_trace; apply HerlihyWing.lp_linearizable.
  - intro t; destruct (protocol true ls c R t) as (p & H & _).
    exists (HerlihyWing.TreiberHW.gp p); exact (HerlihyWing.TreiberHW.acc_thr t ls PIdle p H).
  - rewrite HerlihyWing.TreiberHW.lins_trace; exact (HerlihyWing.TreiberHW.run_legal _ _ _ (history_legal ls c R)).
Qed.

(* ---------- Mémoire ---------- *)
(* La pile se lit en mémoire comme la pile abstraite ; aucun nœud de la pile n'est libre ; aucun nœud n'est libre deux fois ;
   un nœud tenu par un fil n'est ni dans la pile ni libre, et un seul fil le tient. *)
Theorem memory_safety ls c : rrun true ls c ->
  exists ns, Chain (rhp c) (rhd c) ns (rab c) /\ NoDup (ns ++ rfree c)
    /\ (forall t a, own (rth c t) = Some a -> ~ In a (ns ++ rfree c))
    /\ (forall t u a, own (rth c t) = Some a -> own (rth c u) = Some a -> t = u).
Proof.
  intro R; destruct (rinv_run _ _ R) as [ns I]; exists ns.
  split; [exact (r_chain _ _ I) | split; [exact (r_nodup _ _ I) | split; [|exact (r_excl _ _ I)]]].
  intros t a H; exact (proj2 (proj2 (r_own _ _ I t a H))).
Qed.

Theorem never_blocked ls c : rrun true ls c -> forall t i k, exists l c', rstepI true c t i k = Some (l, c').
Proof.
  intros R t i k. destruct (rinv_run _ _ R) as [ns I]. pose proof (r_th _ _ I t) as T. unfold rstepI.
  destruct (rth c t) as [|[v|] [|h g|n h g| |h g|h g w nx]|r h|o r]; simpl in T; try contradiction;
    try (destruct (alloc c k) as [[m fr] nx']);
    try (destruct (cas_ok true c _ _));
    try (destruct (Nat.eqb (rhd c) 0)); eauto.
  all: destruct T as (T0 & T1 & _); pose proof (r_alloc _ _ I h T0 T1) as A;
    destruct (rhp c h) as [[w y]|]; [eauto | congruence].
Qed.

Print Assumptions rinv_run.
Print Assumptions lin_legal.
Print Assumptions history_legal.
Print Assumptions protocol.
Print Assumptions linearizable.
Print Assumptions memory_safety.
Print Assumptions never_blocked.
