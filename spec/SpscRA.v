(* File SPSC bornée sous une mémoire release/acquire opérationnelle à vues (messages horodatés, sans promesses).
   Compteurs atomiques [rd] et [wr], cases non atomiques avec détection des courses.
   Modèle : une lecture atomique choisit un message quelconque, pas plus ancien que ce que le fil connaît ; une lecture
   acquire apprend la vue jointe au message ; seule une écriture release y joint la vue de l'écrivain.  Un accès à une case
   qui n'est pas ordonné après tous les accès conflictuels déjà faits est une course : le fil passe dans l'état [Fault].
   Hors modèle : cycles po U rf (comme RC11), barrières, accès seq_cst, lecture-modification-écriture, débordement des
   compteurs.  Les écritures atomiques vont à la fin de l'ordre de modification : sans perte ici, l'unique écrivain d'un
   compteur en connaît toujours le dernier message ([writer_sees_last]). *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinLockfree Require Import Spsc.

(* ---------- Mémoire ---------- *)
Inductive aloc := LRd | LWr.
(* composantes d'une vue : dernier message connu d'un compteur, nombre d'écritures connues d'une case,
   nombre de lectures connues d'une case par un fil *)
Inductive comp := At (x : aloc) | W (j : nat) | R (t : role) (j : nat).
Definition aloc_dec (a b : aloc) : {a = b} + {a <> b}. Proof. decide equality. Defined.
Definition comp_dec (a b : comp) : {a = b} + {a <> b}.
Proof. decide equality; solve [apply Nat.eq_dec | decide equality]. Defined.

Definition view := comp -> nat.
Definition bot : view := fun _ => 0.
Definition vset (V : view) (q : comp) (n : nat) : view := fun p => if comp_dec q p then n else V p.
Definition join (U V : view) : view := fun p => Nat.max (U p) (V p).

Record mem := mkM {
  msg : aloc -> nat -> nat * view;   (* message d'horodatage i : valeur, vue ; a un sens pour i <= clk (At x) *)
  val : nat -> nat;                  (* contenu des cases *)
  clk : view }.                      (* comptes réels : dernier horodatage, écritures et lectures faites *)

(* lecture atomique du message [i] ; [None] : message inexistant ou plus ancien que ce que le fil connaît *)
Definition aread (m : mem) (V : view) (x : aloc) (acq : bool) (i : nat) : option (nat * view) :=
  if (V (At x) <=? i) && (i <=? clk m (At x))
  then Some (fst (msg m x i), join V (join (vset bot (At x) i) (if acq then snd (msg m x i) else bot)))
  else None.
Definition awrite (m : mem) (V : view) (x : aloc) (rel : bool) (v : nat) : mem * view :=
  let i := S (clk m (At x)) in
  let V' := vset V (At x) i in
  (mkM (fun y k => if aloc_dec x y then if Nat.eqb i k then (v, if rel then V' else vset bot (At x) i) else msg m y k
                   else msg m y k)
       (val m) (vset (clk m) (At x) i), V').
(* accès à une case ; [None] : course *)
Definition nread (m : mem) (V : view) (t : role) (j : nat) : option (nat * mem * view) :=
  if Nat.eqb (V (W j)) (clk m (W j))
  then let n := S (clk m (R t j)) in Some (val m j, mkM (msg m) (val m) (vset (clk m) (R t j) n), vset V (R t j) n)
  else None.
Definition nwrite (m : mem) (V : view) (j v : nat) : option (mem * view) :=
  if Nat.eqb (V (W j)) (clk m (W j)) && Nat.eqb (V (R Producer j)) (clk m (R Producer j))
     && Nat.eqb (V (R Consumer j)) (clk m (R Consumer j))
  then let n := S (clk m (W j)) in Some (mkM (msg m) (wset (val m) j v) (vset (clk m) (W j) n), vset V (W j) n)
  else None.

(* ---------- Programme ---------- *)
(* ordres des quatre accès entre fils : [true] = release ou acquire, [false] = relâché *)
Record orders := mkO { wr_rel : bool; wr_acq : bool; rd_rel : bool; rd_acq : bool }.
Definition RA : orders := mkO true true true true.

Inductive tstate :=
| Idle
| EnT (v : nat)          (* enfiler v : lire son propre compteur [wr] (relâché) *)
| EnH (v t : nat)        (* lire [rd] (acquire) ; t - rd >= N : file pleine *)
| EnW (v t : nat)        (* écrire la case [t mod N] (non atomique) *)
| EnP (v t : nat)        (* publier [wr := t + 1] (release) *)
| DqH                    (* défiler : lire son propre compteur [rd] (relâché) *)
| DqT (h : nat)          (* lire [wr] (acquire) ; égal à h : file vide *)
| DqB (h : nat)          (* lire la case [h mod N] (non atomique) *)
| DqW (h v : nat)        (* publier [rd := h + 1] (release), rendre v *)
| Fault.                 (* course *)

Record cfg := mk { mm : mem; vw : role -> view; th : role -> tstate }.
Definition init : cfg := mk (mkM (fun _ _ => (0, bot)) (fun _ => 0) bot) (fun _ => bot) (fun _ => Idle).

Inductive lab := LCall (t : role) (o : qop) | LRet (t : role) (o : qop) (r : qres) | LTau (t : role) | LRace (t : role).

Section SpscRA.
Variable N : nat.
Hypothesis HN : 0 < N.

(* un pas du fil [t] ; [i] : valeur enfilée (au repos) ou message lu (lecture atomique), ignoré sinon *)
Definition stepI (o : orders) (c : cfg) (t : role) (i : nat) : option (lab * cfg) :=
  let m := mm c in let V := vw c t in
  let go l m' V' s := Some (l, mk m' (upd (vw c) t V') (upd (th c) t s)) in
  match th c t with
  | Idle => match t with
            | Producer => go (LCall t (Enq i)) m V (EnT i)
            | Consumer => go (LCall t Deq) m V DqH
            end
  | EnT v => match aread m V LWr false i with Some (w, V') => go (LTau t) m V' (EnH v w) | None => None end
  | EnH v w => match aread m V LRd (rd_acq o) i with
               | Some (r, V') => if N <=? w - r then go (LRet t (Enq v) Full) m V' Idle else go (LTau t) m V' (EnW v w)
               | None => None end
  | EnW v w => match nwrite m V (w mod N) v with
               | Some (m', V') => go (LTau t) m' V' (EnP v w)
               | None => go (LRace t) m V Fault end
  | EnP v w => let (m', V') := awrite m V LWr (wr_rel o) (S w) in go (LRet t (Enq v) Ack) m' V' Idle
  | DqH => match aread m V LRd false i with Some (h, V') => go (LTau t) m V' (DqT h) | None => None end
  | DqT h => match aread m V LWr (wr_acq o) i with
             | Some (w, V') => if Nat.eqb h w then go (LRet t Deq Empty) m V' Idle else go (LTau t) m V' (DqB h)
             | None => None end
  | DqB h => match nread m V t (h mod N) with
             | Some (v, m', V') => go (LTau t) m' V' (DqW h v)
             | None => go (LRace t) m V Fault end
  | DqW h v => let (m', V') := awrite m V LRd (rd_rel o) (S h) in go (LRet t Deq (Val v)) m' V' Idle
  | Fault => None
  end.

Definition step o c l c' := exists t i, stepI o c t i = Some (l, c').
Inductive run (o : orders) : list lab -> cfg -> Prop :=
| run0 : run o [] init
| runS ls c l c' : run o ls c -> step o c l c' -> run o (ls ++ [l]) c'.

(* valeurs enfilées (publiées) et valeurs défilées (rendues), dans l'ordre de la trace *)
Definition enq1 l := match l with LRet _ (Enq v) Ack => [v] | _ => [] end.
Definition deq1 l := match l with LRet _ Deq (Val v) => [v] | _ => [] end.
Definition enqs (ls : list lab) : list nat := flat_map enq1 ls.
Definition deqs (ls : list lab) : list nat := flat_map deq1 ls.

(* ---------- Comptes des accès à une case ---------- *)
Fixpoint cnt (n j : nat) : nat := match n with 0 => 0 | S k => cnt k j + (if Nat.eqb (k mod N) j then 1 else 0) end.

Lemma cnt_mono a b j : a <= b -> cnt a j <= cnt b j.
Proof. induction 1; cbn [cnt]; lia. Qed.
Lemma cnt_const a b j : a <= b -> (forall k, a <= k < b -> k mod N <> j) -> cnt b j = cnt a j.
Proof.
  induction 1 as [|b L IH]; intros F; [reflexivity|]. cbn [cnt].
  rewrite IH by (intros k K; apply F; lia).
  destruct (Nat.eqb_spec (b mod N) j) as [E|E]; [exfalso; apply (F b); [lia|exact E]|lia].
Qed.
Lemma mod_ne a b : a < b -> b - a < N -> a mod N <> b mod N.
Proof using HN. exact (mod_neq N HN a b). Qed.

(* ---------- Invariant ---------- *)
(* une vue bonne : connaître la valeur n d'un compteur, c'est connaître les accès aux cases des n premiers éléments *)
Record Good (K V : view) : Prop := {
  g_le : forall q, V q <= K q;
  g_W : forall j, cnt (V (At LWr)) j <= V (W j);
  g_R : forall j, cnt (V (At LRd)) j <= V (R Consumer j) }.

Lemma good_mono K K' V : (forall q, K q <= K' q) -> Good K V -> Good K' V.
Proof. intros L [A B C]; split; auto. intros q; specialize (A q); specialize (L q); lia. Qed.
Lemma good_join K U V : Good K U -> Good K V -> Good K (join U V).
Proof.
  intros [A B C] [A' B' C']; split; unfold join; intros q.
  - specialize (A q); specialize (A' q); lia.
  - specialize (B q); specialize (B' q). destruct (Nat.max_spec (U (At LWr)) (V (At LWr))) as [[_ ->]|[_ ->]]; lia.
  - specialize (C q); specialize (C' q). destruct (Nat.max_spec (U (At LRd)) (V (At LRd))) as [[_ ->]|[_ ->]]; lia.
Qed.
Lemma good_ext K U V : (forall q, U q = V q) -> Good K U -> Good K V.
Proof. intros E [A B C]; split; intros q; rewrite <- !E; auto. Qed.

Definition T (m : mem) := clk m (At LWr).
Definition H (m : mem) := clk m (At LRd).
Definition pp s := match s with EnP _ _ => 1 | _ => 0 end.   (* case écrite, pas encore publiée *)
Definition cp s := match s with DqW _ _ => 1 | _ => 0 end.   (* case lue, pas encore libérée *)

Definition pinv (m : mem) (V : view) (s : tstate) : Prop :=
  match s with
  | Idle | EnT _ => True
  | EnH _ t => t = T m
  | EnW _ t => t = T m /\ t < V (At LRd) + N
  | EnP v t => t = T m /\ t < V (At LRd) + N /\ val m (t mod N) = v
  | _ => False
  end.
Definition cinv (E : list nat) (m : mem) (V : view) (s : tstate) : Prop :=
  match s with
  | Idle | DqH => True
  | DqT h => h = H m
  | DqB h => h = H m /\ h < V (At LWr)
  | DqW h v => h = H m /\ h < V (At LWr) /\ nth_error E h = Some v
  | _ => False
  end.

Record Inv (E D : list nat) (c : cfg) : Prop := {
  i_E : length E = T (mm c);
  i_D : D = firstn (H (mm c)) E;
  i_HT : H (mm c) <= T (mm c);
  i_cap : T (mm c) <= vw c Producer (At LRd) + N;
  i_oWH : H (mm c) <= vw c Consumer (At LWr);
  i_val : forall x i, i <= clk (mm c) (At x) -> fst (msg (mm c) x i) = i;
  i_msg : forall x i, i <= clk (mm c) (At x) -> Good (clk (mm c)) (snd (msg (mm c) x i)) /\ snd (msg (mm c) x i) (At x) = i;
  i_vw : forall t, Good (clk (mm c)) (vw c t);
  i_oT : vw c Producer (At LWr) = T (mm c);
  i_oH : vw c Consumer (At LRd) = H (mm c);
  i_oW : forall j, vw c Producer (W j) = clk (mm c) (W j);
  i_oR : forall j, vw c Consumer (R Consumer j) = clk (mm c) (R Consumer j);
  i_W : forall j, clk (mm c) (W j) = cnt (T (mm c) + pp (th c Producer)) j;
  i_R : forall j, clk (mm c) (R Consumer j) = cnt (H (mm c) + cp (th c Consumer)) j;
  i_RP : forall j, clk (mm c) (R Producer j) = 0;
  i_buf : forall k, H (mm c) <= k < T (mm c) -> nth_error E k = Some (val (mm c) (k mod N));
  i_p : pinv (mm c) (vw c Producer) (th c Producer);
  i_c : cinv E (mm c) (vw c Consumer) (th c Consumer) }.

Lemma inv_init : Inv [] [] init.
Proof.
  assert (G : Good bot bot) by (split; intros; cbn; lia).
  split; unfold T, H; cbn; intros; auto; try (split; [exact G|]); unfold bot in *; try lia.
Qed.

(* pas sans effet sur la mémoire : la vue du fil croît et reste bonne *)
Definition tinv E m t V s := match t with Producer => pinv m V s | Consumer => cinv E m V s end.
Lemma inv_quiet E D c t V s : Inv E D c -> Good (clk (mm c)) V -> (forall q, vw c t q <= V q) ->
  tinv E (mm c) t V s -> pp s = 0 -> cp s = 0 -> pp (th c t) = 0 -> cp (th c t) = 0 ->
  Inv E D (mk (mm c) (upd (vw c) t V) (upd (th c) t s)).
Proof.
  intros [] G L I P0 C0 P1 C1. pose proof (g_le _ _ G) as GL.
  destruct t; cbn [tinv] in I; split; cbn [mm vw th]; auto; unfold upd; cbn [role_eqb]; auto;
    try (intros [|]; cbn [role_eqb]; auto; fail);
    try (intros j; rewrite P0, i_W0, P1; reflexivity); try (intros j; rewrite C0, i_R0, C1; reflexivity).
  - specialize (L (At LRd)); lia.
  - specialize (GL (At LWr)); specialize (L (At LWr)); unfold T in *; lia.
  - intros j; specialize (GL (W j)); specialize (L (W j)); specialize (i_oW0 j); lia.
  - specialize (L (At LWr)); lia.
  - specialize (GL (At LRd)); specialize (L (At LRd)); unfold H in *; lia.
  - intros j; specialize (GL (R Consumer j)); specialize (L (R Consumer j)); specialize (i_oR0 j); lia.
Qed.

Lemma aread_acq E D c t x i v V : Inv E D c -> aread (mm c) (vw c t) x true i = Some (v, V) ->
  v = i /\ Good (clk (mm c)) V /\ (forall q, vw c t q <= V q) /\ V (At x) = i.
Proof.
  intros I S. unfold aread in S. cbv beta iota in S.
  destruct (_ && _) eqn:B in S; [|discriminate]. injection S as <- <-.
  apply andb_true_iff in B as [B1 B2]. apply Nat.leb_le in B1, B2.
  destruct (i_msg _ _ _ I x i B2) as [G Gi].
  split; [exact (i_val _ _ _ I x i B2)|]. split; [|split].
  - apply good_ext with (join (vw c t) (snd (msg (mm c) x i))).
    + intros q. unfold join, vset, bot. cbv beta iota. destruct (comp_dec (At x) q) as [<-|]; lia.
    + apply good_join; [apply (i_vw _ _ _ I)|exact G].
  - intros q; unfold join; lia.
  - unfold join, vset. destruct (comp_dec (At x) (At x)); [lia|congruence].
Qed.
(* lecture relâchée de son propre compteur : une seule valeur possible *)
Lemma aread_own E D c t x i v V : Inv E D c -> vw c t (At x) = clk (mm c) (At x) ->
  aread (mm c) (vw c t) x false i = Some (v, V) ->
  v = clk (mm c) (At x) /\ Good (clk (mm c)) V /\ (forall q, vw c t q <= V q).
Proof.
  intros I O S. unfold aread in S. cbv beta iota in S.
  destruct (_ && _) eqn:B in S; [|discriminate]. injection S as <- <-.
  apply andb_true_iff in B as [B1 B2]. apply Nat.leb_le in B1, B2.
  split; [rewrite (i_val _ _ _ I x i B2); lia|]. split.
  - apply good_ext with (vw c t); [|apply (i_vw _ _ _ I)].
    intros q. unfold join, vset, bot. cbv beta iota. destruct (comp_dec (At x) q) as [<-|]; lia.
  - intros q; unfold join; lia.
Qed.

Lemma vset_same V q n : vset V q n q = n.
Proof. unfold vset. destruct (comp_dec q q); congruence. Qed.
Lemma vset_other V q n p : q <> p -> vset V q n p = V p.
Proof. unfold vset. destruct (comp_dec q p); congruence. Qed.
Lemma vset_le V K q n : (forall p, V p <= K p) -> (forall p, vset V q n p <= vset K q n p).
Proof. intros L p. unfold vset. destruct (comp_dec q p); auto. Qed.
Lemma vset_grow K q n : K q <= n -> forall p, K p <= vset K q n p.
Proof. intros L p. unfold vset. destruct (comp_dec q p) as [<-|]; lia. Qed.

Ltac nrm := cbn [mm vw th msg val clk];
  rewrite ?upd_same, ?(upd_other _ Producer Consumer), ?(upd_other _ Consumer Producer) by discriminate.
Ltac vo := rewrite ?vset_other by discriminate.

(* écriture de la case T mod N : pas de course *)
Lemma nwrite_ok E D c v : Inv E D c -> th c Producer = EnW v (T (mm c)) ->
  exists m' V', nwrite (mm c) (vw c Producer) (T (mm c) mod N) v = Some (m', V') /\
    Inv E D (mk m' (upd (vw c) Producer V') (upd (th c) Producer (EnP v (T (mm c))))).
Proof using HN.
  intros I Et. pose proof (i_p _ _ _ I) as Pi. rewrite Et in Pi. destruct Pi as [_ Lt].
  destruct (i_vw _ _ _ I Producer) as [GL GW GR].
  pose proof (GL (At LRd)) as La. fold (H (mm c)) in La.
  set (j := T (mm c) mod N).
  assert (CR : cp (th c Consumer) = 0 \/ (cp (th c Consumer) = 1 /\ H (mm c) < T (mm c))).
  { pose proof (i_c _ _ _ I) as Ci. pose proof (g_le _ _ (i_vw _ _ _ I Consumer) (At LWr)) as X. fold (T (mm c)) in X.
    destruct (th c Consumer); cbn in *; auto. right. split; [reflexivity|lia]. }
  assert (RC : vw c Producer (R Consumer j) = clk (mm c) (R Consumer j)).
  { pose proof (GR j) as A. pose proof (GL (R Consumer j)) as B. pose proof (i_HT _ _ _ I) as HT.
    rewrite (i_R _ _ _ I) in B |- *.
    rewrite (cnt_const (vw c Producer (At LRd)) (H (mm c) + cp (th c Consumer)) j) in B |- *; try lia;
      intros k K; apply mod_ne; lia. }
  assert (RP : vw c Producer (R Producer j) = clk (mm c) (R Producer j)).
  { pose proof (GL (R Producer j)) as B. rewrite (i_RP _ _ _ I) in B |- *. lia. }
  unfold nwrite. rewrite RC, RP, (i_oW _ _ _ I j), !Nat.eqb_refl. cbn [andb].
  do 2 eexists. split; [reflexivity|].
  assert (Gr : forall p, clk (mm c) p <= vset (clk (mm c)) (W j) (S (clk (mm c) (W j))) p) by (apply vset_grow; lia).
  pose proof I as [].
  split; unfold T, H in *; nrm.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - intros x i. vo. apply i_val0.
  - intros x i. vo. intros Hi. destruct (i_msg0 x i Hi) as [G G']. split; [eapply good_mono; eauto|exact G'].
  - intros [|]; nrm; [|eapply good_mono; eauto]. split.
    + apply vset_le; exact GL.
    + intros k. rewrite (vset_other _ _ _ (At LWr)) by discriminate. etransitivity; [apply GW|]. apply vset_grow. rewrite i_oW0; lia.
    + intros k. vo. apply GR.
  - vo; auto.
  - vo; auto.
  - intros k. unfold vset. destruct (comp_dec (W j) (W k)); auto.
  - intros k. vo. auto.
  - intros k. rewrite (vset_other _ _ _ (At LWr)) by discriminate. cbn [pp]. rewrite Nat.add_1_r. cbn [cnt]. specialize (i_W0 k). rewrite Et in i_W0. cbn [pp] in i_W0.
    rewrite Nat.add_0_r in i_W0. unfold vset. fold j.
    destruct (comp_dec (W j) (W k)) as [Q|Q]; destruct (Nat.eqb_spec j k) as [Q'|Q']; try congruence; try lia.
    rewrite Q'. lia.
  - intros k. vo. auto.
  - intros k. vo. auto.
  - vo. intros k K. rewrite (i_buf0 k K). unfold wset. destruct (Nat.eqb_spec j (k mod N)) as [Q|Q]; [|reflexivity].
    exfalso. apply (mod_ne k (clk (mm c) (At LWr))); [lia|lia|symmetry; exact Q].
  - cbn [pinv]. unfold T. cbn [clk val]. vo. repeat split; auto. unfold wset. fold j. rewrite Nat.eqb_refl. reflexivity.
  - destruct (th c Consumer); cbn [cinv] in *; unfold H in *; cbn [clk]; rewrite ?vset_other by discriminate; auto.
Qed.

(* publication de [wr] *)
Lemma publish_wr E D c v m' V' : Inv E D c -> th c Producer = EnP v (T (mm c)) ->
  awrite (mm c) (vw c Producer) LWr true (S (T (mm c))) = (m', V') ->
  Inv (E ++ [v]) D (mk m' (upd (vw c) Producer V') (upd (th c) Producer Idle)).
Proof using HN.
  intros I Et A. unfold awrite in A. injection A as <- <-.
  pose proof (i_p _ _ _ I) as Pi. rewrite Et in Pi. destruct Pi as (_ & Lt & Ev).
  destruct (i_vw _ _ _ I Producer) as [GL GW GR].
  pose proof (GL (At LRd)) as La.
  assert (Gr : forall p, clk (mm c) p <= vset (clk (mm c)) (At LWr) (S (clk (mm c) (At LWr))) p) by (apply vset_grow; lia).
  pose proof I as [].
  assert (GP : Good (vset (clk (mm c)) (At LWr) (S (clk (mm c) (At LWr)))) (vset (vw c Producer) (At LWr) (S (clk (mm c) (At LWr))))).
  { split.
    - apply vset_le; exact GL.
    - intros j. rewrite vset_same, vset_other by discriminate. rewrite i_oW0, i_W0, Et. cbn [pp]. unfold T.
      rewrite Nat.add_1_r. lia.
    - intros j. rewrite !vset_other by discriminate. apply GR. }
  split; unfold T, H in *; nrm.
  - rewrite vset_same, length_app. cbn [length]. lia.
  - vo. rewrite firstn_app. replace (clk (mm c) (At LRd) - length E) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact i_D0.
  - rewrite vset_same. vo. lia.
  - rewrite vset_same. vo. lia.
  - vo. exact i_oWH0.
  - intros x i. destruct (aloc_dec LWr x) as [<-|X].
    + rewrite vset_same.
      change (match i with 0 => false | S m' => Nat.eqb (clk (mm c) (At LWr)) m' end) with (Nat.eqb (S (clk (mm c) (At LWr))) i).
      destruct (Nat.eqb_spec (S (clk (mm c) (At LWr))) i) as [<-|Q]; [reflexivity|].
      intros Hi. apply i_val0. lia.
    + rewrite vset_other by congruence. destruct x; [exact (i_val0 LRd i)|congruence].
  - intros x i. destruct (aloc_dec LWr x) as [<-|X].
    + rewrite vset_same.
      change (match i with 0 => false | S m' => Nat.eqb (clk (mm c) (At LWr)) m' end) with (Nat.eqb (S (clk (mm c) (At LWr))) i).
      destruct (Nat.eqb_spec (S (clk (mm c) (At LWr))) i) as [<-|Q]; intros Hi.
      * exact (conj GP (vset_same _ _ _)).
      * destruct (i_msg0 LWr i) as [G G']; [lia|]. exact (conj (good_mono _ _ _ Gr G) G').
    + rewrite vset_other by congruence. intros Hi. destruct (i_msg0 x i Hi) as [G G'].
      destruct x; [exact (conj (good_mono _ _ _ Gr G) G')|congruence].
  - intros [|]; nrm; [exact GP|eapply good_mono; eauto].
  - rewrite ?vset_same; reflexivity.
  - vo. auto.
  - intros j. vo. auto.
  - intros j. vo. auto.
  - intros j. rewrite vset_same. vo. rewrite i_W0, Et. cbn [pp]. f_equal. lia.
  - intros j. vo. auto.
  - intros j. vo. auto.
  - rewrite vset_same. vo. intros k K. destruct (Nat.eq_dec k (clk (mm c) (At LWr))) as [->|Q].
    + rewrite nth_error_app2 by lia. rewrite i_E0, Nat.sub_diag, Ev. reflexivity.
    + rewrite nth_error_app1 by lia. apply i_buf0. lia.
  - exact Logic.I.
  - destruct (th c Consumer); cbn [cinv] in *; unfold H in *; cbn [clk]; rewrite ?vset_other by discriminate; auto.
    destruct i_c0 as (A & B & C). repeat split; auto. rewrite nth_error_app1; [exact C|]. apply nth_error_Some. congruence.
Qed.

(* lecture de la case H mod N : pas de course, et la valeur lue est la prochaine à défiler *)
Lemma nread_ok E D c : Inv E D c -> th c Consumer = DqB (H (mm c)) ->
  exists v m' V', nread (mm c) (vw c Consumer) Consumer (H (mm c) mod N) = Some (v, m', V') /\
    Inv E D (mk m' (upd (vw c) Consumer V') (upd (th c) Consumer (DqW (H (mm c)) v))).
Proof using HN.
  intros I Et. pose proof (i_c _ _ _ I) as Ci. rewrite Et in Ci. destruct Ci as [_ Lt].
  destruct (i_vw _ _ _ I Consumer) as [GL GW GR].
  pose proof (GL (At LWr)) as La. fold (T (mm c)) in La.
  pose proof (g_le _ _ (i_vw _ _ _ I Producer) (At LRd)) as Lb. fold (H (mm c)) in Lb.
  set (j := H (mm c) mod N).
  assert (PT : T (mm c) + pp (th c Producer) <= H (mm c) + N).
  { pose proof (i_p _ _ _ I) as Pi. pose proof (i_cap _ _ _ I) as Cap. destruct (th c Producer); cbn [pp pinv] in *; lia. }
  assert (WC : vw c Consumer (W j) = clk (mm c) (W j)).
  { pose proof (GW j) as A. pose proof (GL (W j)) as B. rewrite (i_W _ _ _ I) in B |- *.
    rewrite (cnt_const (vw c Consumer (At LWr)) (T (mm c) + pp (th c Producer)) j) in B |- *; try lia;
      intros k K; apply not_eq_sym, mod_ne; lia. }
  unfold nread. rewrite WC, Nat.eqb_refl. do 3 eexists. split; [reflexivity|].
  set (n := S (clk (mm c) (R Consumer j))).
  assert (Gr : forall p, clk (mm c) p <= vset (clk (mm c)) (R Consumer j) n p) by (apply vset_grow; unfold n; lia).
  pose proof I as [].
  split; unfold T, H in *; nrm.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - vo; auto.
  - intros x i. vo. apply i_val0.
  - intros x i. vo. intros Hi. destruct (i_msg0 x i Hi) as [G G']. split; [eapply good_mono; eauto|exact G'].
  - intros [|]; nrm; [eapply good_mono; eauto|]. split.
    + apply vset_le; exact GL.
    + intros k. vo. apply GW.
    + intros k. rewrite (vset_other _ _ _ (At LRd)) by discriminate. etransitivity; [apply GR|]. apply vset_grow. rewrite i_oR0; unfold n; lia.
  - vo; auto.
  - vo; auto.
  - intros k. vo. auto.
  - intros k. unfold vset. destruct (comp_dec (R Consumer j) (R Consumer k)); auto.
  - intros k. vo. auto.
  - intros k. rewrite (vset_other _ _ _ (At LRd)) by discriminate. cbn [cp]. rewrite Nat.add_1_r. cbn [cnt].
    specialize (i_R0 k). rewrite Et in i_R0. cbn [cp] in i_R0. rewrite Nat.add_0_r in i_R0. unfold vset. fold j.
    destruct (comp_dec (R Consumer j) (R Consumer k)) as [Q|Q]; destruct (Nat.eqb_spec j k) as [Q'|Q']; try congruence; try lia.
    unfold n. rewrite Q'. lia.
  - intros k. vo. auto.
  - vo. auto.
  - destruct (th c Producer); cbn [pinv] in *; unfold T in *; cbn [clk val]; rewrite ?vset_other by discriminate; auto.
  - cbn [cinv]. unfold H. cbn [clk]. vo. repeat split; auto. apply i_buf0. lia.
Qed.

(* publication de [rd] *)
Lemma publish_rd E D c v m' V' : Inv E D c -> th c Consumer = DqW (H (mm c)) v ->
  awrite (mm c) (vw c Consumer) LRd true (S (H (mm c))) = (m', V') ->
  Inv E (D ++ [v]) (mk m' (upd (vw c) Consumer V') (upd (th c) Consumer Idle)).
Proof using HN.
  intros I Et A. unfold awrite in A. injection A as <- <-.
  pose proof (i_c _ _ _ I) as Ci. rewrite Et in Ci. destruct Ci as (_ & Lt & Ev).
  destruct (i_vw _ _ _ I Consumer) as [GL GW GR].
  pose proof (GL (At LWr)) as La.
  assert (Gr : forall p, clk (mm c) p <= vset (clk (mm c)) (At LRd) (S (clk (mm c) (At LRd))) p) by (apply vset_grow; lia).
  pose proof I as [].
  assert (GP : Good (vset (clk (mm c)) (At LRd) (S (clk (mm c) (At LRd)))) (vset (vw c Consumer) (At LRd) (S (clk (mm c) (At LRd))))).
  { split.
    - apply vset_le; exact GL.
    - intros j. rewrite !vset_other by discriminate. apply GW.
    - intros j. rewrite vset_same, vset_other by discriminate. rewrite i_oR0, i_R0, Et. cbn [cp]. unfold H.
      rewrite Nat.add_1_r. lia. }
  split; unfold T, H in *; nrm.
  - vo. auto.
  - rewrite vset_same, i_D0. clear - Ev. revert Ev. generalize (clk (mm c) (At LRd)) as h. intros h. revert E.
    induction h as [|h IH]; intros [|e E] Ev; cbn in *; try discriminate; [congruence|]. f_equal. apply IH. exact Ev.
  - rewrite vset_same. vo. lia.
  - vo. auto.
  - rewrite vset_same. vo. lia.
  - intros x i. destruct (aloc_dec LRd x) as [<-|X].
    + rewrite vset_same.
      change (match i with 0 => false | S m' => Nat.eqb (clk (mm c) (At LRd)) m' end) with (Nat.eqb (S (clk (mm c) (At LRd))) i).
      destruct (Nat.eqb_spec (S (clk (mm c) (At LRd))) i) as [<-|Q]; [reflexivity|].
      intros Hi. apply i_val0. lia.
    + rewrite vset_other by congruence. destruct x; [congruence|exact (i_val0 LWr i)].
  - intros x i. destruct (aloc_dec LRd x) as [<-|X].
    + rewrite vset_same.
      change (match i with 0 => false | S m' => Nat.eqb (clk (mm c) (At LRd)) m' end) with (Nat.eqb (S (clk (mm c) (At LRd))) i).
      destruct (Nat.eqb_spec (S (clk (mm c) (At LRd))) i) as [<-|Q]; intros Hi.
      * exact (conj GP (vset_same _ _ _)).
      * destruct (i_msg0 LRd i) as [G G']; [lia|]. exact (conj (good_mono _ _ _ Gr G) G').
    + rewrite vset_other by congruence. intros Hi. destruct (i_msg0 x i Hi) as [G G'].
      destruct x; [congruence|exact (conj (good_mono _ _ _ Gr G) G')].
  - intros [|]; nrm; [eapply good_mono; eauto|exact GP].
  - vo. auto.
  - rewrite ?vset_same; reflexivity.
  - intros j. vo. auto.
  - intros j. vo. auto.
  - intros j. vo. auto.
  - intros j. rewrite vset_same. vo. rewrite i_R0, Et. cbn [cp]. f_equal. lia.
  - intros j. vo. auto.
  - rewrite vset_same. vo. intros k K. apply i_buf0. lia.
  - destruct (th c Producer); cbn [pinv] in *; unfold T in *; cbn [clk val]; rewrite ?vset_other by discriminate; auto.
  - exact Logic.I.
Qed.

(* ---------- Un pas quelconque ---------- *)
(* ce que signifient les réponses négatives : le consommateur ne connaît que des enfilages déjà défilés ; le producteur ne
   connaît que [T - N] défilages.  L'autre fil peut avoir avancé sans que ce soit visible. *)
Definition weak_ok (l : lab) (c' : cfg) : Prop :=
  match l with
  | LRace _ => False
  | LRet _ Deq Empty => vw c' Consumer (At LWr) = H (mm c')
  | LRet _ (Enq _) Full => T (mm c') = vw c' Producer (At LRd) + N
  | _ => True
  end.

Lemma stepI_spec E D c t i l c' : Inv E D c -> stepI RA c t i = Some (l, c') ->
  Inv (E ++ enq1 l) (D ++ deq1 l) c' /\ weak_ok l c'.
Proof using HN.
  intros I S. unfold stepI in S. cbn [wr_rel wr_acq rd_rel rd_acq RA] in S.
  pose proof (i_p _ _ _ I) as Pi. pose proof (i_c _ _ _ I) as Ci.
  pose proof (i_vw _ _ _ I t) as Gt.
  destruct (th c t) as [|v|v w|v w|v w| |h|h|h v|] eqn:Et;
    (destruct t; [rewrite Et in Pi|rewrite Et in Ci]); cbn [pinv cinv] in Pi, Ci; cbv beta iota zeta in S;
    try contradiction.
  - injection S as <- <-. cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [|exact Logic.I].
    apply inv_quiet; rewrite ?Et; cbn; auto.
  - injection S as <- <-. cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [|exact Logic.I].
    apply inv_quiet; rewrite ?Et; cbn; auto.
  - destruct (aread _ _ _ _ _) as [[w V']|] eqn:A in S; [|discriminate]. injection S as <- <-.
    destruct (aread_own _ _ _ _ _ _ _ _ I (i_oT _ _ _ I) A) as (Ev & G & L).
    cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [|exact Logic.I].
    apply inv_quiet; rewrite ?Et; cbn; auto.
  - destruct (aread _ _ _ _ _) as [[r V']|] eqn:A in S; [|discriminate].
    destruct (aread_acq _ _ _ _ _ _ _ _ I A) as (Ev & G & L & X). subst r w.
    pose proof (i_cap _ _ _ I) as Cap. pose proof (L (At LRd)) as L1.
    destruct (Nat.leb_spec N (T (mm c) - i)) as [F|F]; injection S as <- <-; cbn [enq1 deq1 weak_ok]; rewrite !app_nil_r.
    + split; [apply inv_quiet; rewrite ?Et; cbn; auto|]. cbn [mm vw]. rewrite upd_same. lia.
    + split; [|exact Logic.I]. apply inv_quiet; rewrite ?Et; cbn; auto. split; [reflexivity|lia].
  - destruct Pi as [-> Lt]. destruct (nwrite_ok _ _ _ _ I Et) as (m' & V' & A & I'). rewrite A in S.
    injection S as <- <-. cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [exact I'|exact Logic.I].
  - destruct Pi as (-> & Lt & _). destruct (awrite _ _ _ _ _) as [m' V'] eqn:A in S. injection S as <- <-.
    cbn [enq1 deq1 weak_ok]. rewrite app_nil_r. split; [|exact Logic.I]. exact (publish_wr _ _ _ _ _ _ I Et A).
  - destruct (aread _ _ _ _ _) as [[w V']|] eqn:A in S; [|discriminate]. injection S as <- <-.
    destruct (aread_own _ _ _ _ _ _ _ _ I (i_oH _ _ _ I) A) as (Ev & G & L).
    cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [|exact Logic.I].
    apply inv_quiet; rewrite ?Et; cbn; auto.
  - destruct (aread _ _ _ _ _) as [[r V']|] eqn:A in S; [|discriminate].
    destruct (aread_acq _ _ _ _ _ _ _ _ I A) as (Ev & G & L & X). subst r h.
    destruct (Nat.eqb_spec (H (mm c)) i) as [F|F]; injection S as <- <-; cbn [enq1 deq1 weak_ok]; rewrite !app_nil_r.
    + split; [apply inv_quiet; rewrite ?Et; cbn; auto|]. cbn [mm vw]. rewrite upd_same. lia.
    + split; [|exact Logic.I]. apply inv_quiet; rewrite ?Et; cbn; auto. split; [reflexivity|].
      pose proof (i_oWH _ _ _ I) as Q. pose proof (L (At LWr)) as Q'. lia.
  - destruct Ci as [-> Lt]. destruct (nread_ok _ _ _ I Et) as (v & m' & V' & A & I'). rewrite A in S.
    injection S as <- <-. cbn [enq1 deq1 weak_ok]. rewrite !app_nil_r. split; [exact I'|exact Logic.I].
  - destruct Ci as (-> & Lt & _). destruct (awrite _ _ _ _ _) as [m' V'] eqn:A in S. injection S as <- <-.
    cbn [enq1 deq1 weak_ok]. rewrite app_nil_r. split; [|exact Logic.I]. exact (publish_rd _ _ _ _ _ _ I Et A).
Qed.

(* ---------- Théorèmes sur toute exécution release/acquire ---------- *)
Lemma enqs_app a b : enqs (a ++ b) = enqs a ++ enqs b.
Proof. apply flat_map_app. Qed.
Lemma deqs_app a b : deqs (a ++ b) = deqs a ++ deqs b.
Proof. apply flat_map_app. Qed.

Theorem inv_run ls c : run RA ls c -> Inv (enqs ls) (deqs ls) c.
Proof using HN.
  induction 1 as [|ls c l c' _ IH (t & i & S)]; [exact inv_init|].
  rewrite enqs_app, deqs_app. cbn [enqs deqs flat_map]. rewrite !app_nil_r. exact (proj1 (stepI_spec _ _ _ _ _ _ _ IH S)).
Qed.

(* aucune course sur les cases *)
Theorem no_race ls c : run RA ls c -> forall t, ~ In (LRace t) ls /\ th c t <> Fault.
Proof using HN.
  intros RU t. split.
  - induction RU as [|ls c l c' RU IH (u & i & S)]; [intros []|]. intros X. apply in_app_or in X as [X|[X|[]]]; [auto|].
    subst l. exact (proj2 (stepI_spec _ _ _ _ _ _ _ (inv_run _ _ RU) S)).
  - pose proof (inv_run _ _ RU) as I. pose proof (i_p _ _ _ I) as Pi. pose proof (i_c _ _ _ I) as Ci.
    destruct t; intros F; rewrite F in *; cbn in *; contradiction.
Qed.

(* les valeurs défilées sont, dans l'ordre, un préfixe des valeurs enfilées, et au plus N valeurs sont en attente *)
Theorem fifo_prefix ls c : run RA ls c -> exists rest, enqs ls = deqs ls ++ rest /\ length rest <= N.
Proof using HN.
  intros RU. pose proof (inv_run _ _ RU) as I. exists (skipn (H (mm c)) (enqs ls)). split.
  - rewrite (i_D _ _ _ I) at 1. symmetry. apply firstn_skipn.
  - rewrite length_skipn, (i_E _ _ _ I). pose proof (i_cap _ _ _ I) as Cap.
    pose proof (g_le _ _ (i_vw _ _ _ I Producer) (At LRd)) as L. fold (H (mm c)) in L. lia.
Qed.

(* chaque compteur compte les opérations réussies *)
Theorem counters ls c : run RA ls c ->
  clk (mm c) (At LWr) = length (enqs ls) /\ clk (mm c) (At LRd) = length (deqs ls).
Proof using HN.
  intros RU. pose proof (inv_run _ _ RU) as I. split; [symmetry; exact (i_E _ _ _ I)|].
  rewrite (i_D _ _ _ I), length_firstn, (i_E _ _ _ I). pose proof (i_HT _ _ _ I) as HT. unfold H, T in *. lia.
Qed.

(* l'unique écrivain d'un compteur en connaît le dernier message : écrire à la fin de l'ordre de modification ne perd rien *)
Theorem writer_sees_last ls c : run RA ls c ->
  vw c Producer (At LWr) = clk (mm c) (At LWr) /\ vw c Consumer (At LRd) = clk (mm c) (At LRd).
Proof using HN. intros RU. pose proof (inv_run _ _ RU) as I. split; [exact (i_oT _ _ _ I)|exact (i_oH _ _ _ I)]. Qed.

(* file vide : tous les enfilages connus du consommateur sont défilés ; file pleine : le producteur ne connaît
   que [enfilés - N] défilages *)
Theorem empty_meaning ls c c' t : run RA ls c -> step RA c (LRet t Deq Empty) c' ->
  vw c' Consumer (At LWr) = length (deqs ls).
Proof using HN.
  intros RU S. pose proof (counters _ _ (runS _ _ _ _ _ RU S)) as [_ Q]. destruct S as (u & i & S).
  pose proof (proj2 (stepI_spec _ _ _ _ _ _ _ (inv_run _ _ RU) S)) as K. cbn [weak_ok] in K.
  rewrite deqs_app in Q. change (deqs [LRet t Deq Empty]) with (@nil nat) in Q. rewrite app_nil_r in Q. unfold H in K. congruence.
Qed.
Theorem full_meaning ls c c' t v : run RA ls c -> step RA c (LRet t (Enq v) Full) c' ->
  length (enqs ls) = vw c' Producer (At LRd) + N.
Proof using HN.
  intros RU S. pose proof (counters _ _ (runS _ _ _ _ _ RU S)) as [Q _]. destruct S as (u & i & S).
  pose proof (proj2 (stepI_spec _ _ _ _ _ _ _ (inv_run _ _ RU) S)) as K. cbn [weak_ok] in K.
  rewrite enqs_app in Q. change (enqs [LRet t (Enq v) Full]) with (@nil nat) in Q. rewrite app_nil_r in Q. unfold T in K. congruence.
Qed.

(* depuis tout état accessible chaque fil a un pas activé : la sûreté ne vient pas d'un blocage *)
Theorem never_blocked ls c t : run RA ls c -> exists i l c', stepI RA c t i = Some (l, c').
Proof using HN.
  intros RU. pose proof (inv_run _ _ RU) as I. pose proof (no_race _ _ RU t) as [_ NF].
  assert (A : forall x a, exists p, aread (mm c) (vw c t) x a (clk (mm c) (At x)) = Some p).
  { intros x a. unfold aread. pose proof (g_le _ _ (i_vw _ _ _ I t) (At x)) as L. apply Nat.leb_le in L.
    rewrite L, Nat.leb_refl. cbn [andb]. eexists; reflexivity. }
  unfold stepI. destruct (th c t) as [|v|v w|v w|v w| |h|h|h v|] eqn:Et; try congruence;
    cbn [wr_rel wr_acq rd_rel rd_acq RA].
  - exists 0. destruct t; do 2 eexists; reflexivity.
  - destruct (A LWr false) as [[w V'] Q]. exists (clk (mm c) (At LWr)). rewrite Q. do 2 eexists; reflexivity.
  - destruct (A LRd true) as [[r V'] Q]. exists (clk (mm c) (At LRd)). rewrite Q. destruct (N <=? w - r); do 2 eexists; reflexivity.
  - exists 0. destruct (nwrite _ _ _ _) as [[m' V']|]; do 2 eexists; reflexivity.
  - exists 0. destruct (awrite _ _ _ _ _) as [m' V']. do 2 eexists; reflexivity.
  - destruct (A LRd false) as [[w V'] Q]. exists (clk (mm c) (At LRd)). rewrite Q. do 2 eexists; reflexivity.
  - destruct (A LWr true) as [[r V'] Q]. exists (clk (mm c) (At LWr)). rewrite Q. destruct (Nat.eqb h r); do 2 eexists; reflexivity.
  - exists 0. destruct (nread _ _ _ _) as [[[v m'] V']|]; do 2 eexists; reflexivity.
  - exists 0. destruct (awrite _ _ _ _ _) as [m' V']. do 2 eexists; reflexivity.
Qed.

(* protocole : par fil, appels et retours alternent, et un retour porte l'opération appelée *)
Definition pendq (s : tstate) : option qop :=
  match s with
  | EnT v | EnH v _ | EnW v _ | EnP v _ => Some (Enq v)
  | DqH | DqT _ | DqB _ | DqW _ _ => Some Deq
  | _ => None
  end.
Inductive alt (t : role) : list lab -> option qop -> Prop :=
| alt0 : alt t [] None
| altC ls o : alt t ls None -> alt t (ls ++ [LCall t o]) (Some o)
| altR ls o r : alt t ls (Some o) -> alt t (ls ++ [LRet t o r]) None
| altT ls p u : alt t ls p -> alt t (ls ++ [LTau u]) p
| altO ls p u o l : u <> t -> l = LCall u o \/ (exists r, l = LRet u o r) -> alt t ls p -> alt t (ls ++ [l]) p.

Theorem protocol ls c : run RA ls c -> forall t, alt t ls (pendq (th c t)).
Proof using HN.
  induction 1 as [|ls c l c' RU IH (u & i & S)]; intros t; [apply alt0|]. specialize (IH t).
  pose proof (proj2 (stepI_spec _ _ _ _ _ _ _ (inv_run _ _ RU) S)) as NR.
  unfold stepI in S. cbv beta iota zeta in S.
  destruct (th c u) as [|v|v w|v w|v w| |h|h|h v|] eqn:Et; try discriminate;
    try destruct (aread _ _ _ _ _) as [[? ?]|]; try destruct (nwrite _ _ _ _) as [[? ?]|];
    try destruct (nread _ _ _ _) as [[[? ?] ?]|]; try destruct (awrite _ _ _ _ _) as [? ?];
    try destruct (N <=? _); try destruct (Nat.eqb _ _); try discriminate;
    try (destruct u); injection S as <- <-; cbn [weak_ok] in NR; try contradiction; cbn [th];
    destruct t; rewrite ?upd_same, ?upd_other by discriminate; try rewrite Et in IH; cbn [pendq] in *;
    first [ apply altT; exact IH | apply altC; exact IH | eapply altR; exact IH
          | eapply altO; [|left; reflexivity|exact IH]; discriminate
          | eapply altO; [|right; eexists; reflexivity|exact IH]; discriminate ].
Qed.
End SpscRA.

Print Assumptions inv_run.
Print Assumptions no_race.
Print Assumptions fifo_prefix.
Print Assumptions counters.
Print Assumptions writer_sees_last.
Print Assumptions empty_meaning.
Print Assumptions full_meaning.
Print Assumptions never_blocked.
Print Assumptions protocol.
