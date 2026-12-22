(* File de Michael-Scott sans verrou : modèle d'entrelacements à consistance séquentielle.
   Bibliothèque standard seule, aucun axiome.

   Modèle : mémoire partagée = tas de nœuds (valeur, suivant) + deux pointeurs [hd] (tête, nœud factice déjà consommé) et
   [tl] (queue, éventuellement en retard d'un nœud).  Un nœud est alloué une fois avec suivant nul ; son champ suivant passe
   une seule fois de 0 à une adresse (CAS de l'enfilage) ; sa valeur ne change jamais ; aucun nœud n'est libéré ni réutilisé
   (pas de problème ABA).  L'enfilage aide : un fil qui voit [tl] en retard le fait avancer (CAS sur [tl]) avant de réessayer.
   Le défilage ne touche pas à [tl] (la queue peut donc rester en arrière de la tête : sans libération, c'est sans danger).
   Fantômes : [ns] = liste des nœuds chaînés depuis le nœud factice initial, dans l'ordre ; [ab] = file abstraite.
   Points de linéarisation : enfilage = réussite du CAS sur le suivant du dernier nœud ; défilage vide = lecture d'un
   suivant nul ; défilage réussi = réussite du CAS sur [hd]. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

Definition tid := nat.
Definition addr := nat.   (* 0 = pointeur nul *)

Inductive op := Enq (v : nat) | Deq.
Inductive res := Ack | Val (v : nat) | Empty.

Definition qapply (o : op) (s : list nat) : res * list nat :=
  match o, s with
  | Enq v, _ => (Ack, s ++ [v])
  | Deq, [] => (Empty, [])
  | Deq, v :: r => (Val v, r)
  end.

Definition op_eqb (a b : op) : bool :=
  match a, b with Enq x, Enq y => Nat.eqb x y | Deq, Deq => true | _, _ => false end.
Definition res_eqb (a b : res) : bool :=
  match a, b with
  | Ack, Ack => true | Empty, Empty => true | Val x, Val y => Nat.eqb x y | _, _ => false end.
Lemma op_eqb_refl o : op_eqb o o = true.
Proof. destruct o; simpl; auto using Nat.eqb_refl. Qed.
Lemma res_eqb_refl r : res_eqb r r = true.
Proof. destruct r; simpl; auto using Nat.eqb_refl. Qed.

Fixpoint qrun (l : list (op * res)) (s : list nat) : option (list nat) :=
  match l with
  | [] => Some s
  | (o, r) :: t => let (r', s') := qapply o s in if res_eqb r r' then qrun t s' else None
  end.

(* ---------- Mémoire et programme ---------- *)
Definition heap := addr -> option (nat * addr).   (* adresse -> (valeur, suivant) *)
Definition upd {A} (f : nat -> A) (t : nat) (x : A) : nat -> A := fun u => if Nat.eqb t u then x else f u.
Definition hset (h : heap) (a : addr) (x : nat * addr) : heap := fun b => if Nat.eqb a b then Some x else h b.

Inductive pc :=
(* enfilage de v *)
| EnAlloc                          (* allouer le nœud (v, 0) *)
| EnT (n : addr)                   (* nœud n alloué : lire la queue *)
| EnN (n t : addr)                 (* queue lue t : lire le suivant de t *)
| EnC (n t : addr)                 (* suivant de t lu nul : CAS(suivant de t, 0, n) *)
| EnH (n t x : addr)               (* suivant de t lu x <> 0 : aider, CAS(queue, t, x), puis réessayer *)
(* défilage *)
| DqH                              (* lire la tête *)
| DqN (h : addr)                   (* tête lue h : lire le suivant de h ; nul => file vide *)
| DqV (h x : addr)                 (* suivant x <> 0 : lire la valeur de x *)
| DqC (h x : addr) (v : nat).      (* CAS(tête, h, x), renvoie v *)

Inductive tstate :=
| Idle
| Run (o : op) (p : pc)
| Sw (o : op) (n t : addr)         (* enfilage linéarisé (nœud n chaîné après t) : avancer la queue *)
| Rt (o : op) (r : res).           (* opération linéarisée, résultat à rendre *)

Record cfg := mk { hd : addr; tl : addr; hp : heap; nxt : addr; th : tid -> tstate;
                   ns : list addr (* fantôme *); ab : list nat (* fantôme *) }.

Definition init : cfg :=
  mk 1 1 (fun a => if Nat.eqb a 1 then Some (0, 0) else None) 2 (fun _ => Idle) [1] [].

Inductive lab :=
| LCall (t : tid) (o : op)
| LLin (t : tid) (o : op) (r : res)   (* point de linéarisation (fantôme) *)
| LRet (t : tid) (r : res)
| LTau (t : tid).

Definition setth (c : cfg) t s := mk (hd c) (tl c) (hp c) (nxt c) (upd (th c) t s) (ns c) (ab c).
Definition start (o : op) : pc := match o with Enq _ => EnAlloc | Deq => DqH end.

(* un pas du fil [t] ; [i] est l'opération appelée si le fil est au repos *)
Definition stepI (c : cfg) (t : tid) (i : op) : option (lab * cfg) :=
  match th c t with
  | Idle => Some (LCall t i, setth c t (Run i (start i)))
  | Run (Enq v) EnAlloc =>
      Some (LTau t, mk (hd c) (tl c) (hset (hp c) (nxt c) (v, 0)) (S (nxt c))
                       (upd (th c) t (Run (Enq v) (EnT (nxt c)))) (ns c) (ab c))
  | Run (Enq v) (EnT n) => Some (LTau t, setth c t (Run (Enq v) (EnN n (tl c))))
  | Run (Enq v) (EnN n u) =>
      match hp c u with
      | Some (_, x) => Some (LTau t, setth c t (Run (Enq v) (if Nat.eqb x 0 then EnC n u else EnH n u x)))
      | None => None
      end
  | Run (Enq v) (EnC n u) =>
      match hp c u with
      | Some (w, x) =>
          if Nat.eqb x 0
          then Some (LLin t (Enq v) Ack,
                     mk (hd c) (tl c) (hset (hp c) u (w, n)) (nxt c) (upd (th c) t (Sw (Enq v) n u)) (ns c ++ [n]) (ab c ++ [v]))
          else Some (LTau t, setth c t (Run (Enq v) (EnT n)))
      | None => None
      end
  | Run (Enq v) (EnH n u x) =>
      Some (LTau t, mk (hd c) (if Nat.eqb (tl c) u then x else tl c) (hp c) (nxt c)
                       (upd (th c) t (Run (Enq v) (EnT n))) (ns c) (ab c))
  | Sw o n u =>
      Some (LTau t, mk (hd c) (if Nat.eqb (tl c) u then n else tl c) (hp c) (nxt c)
                       (upd (th c) t (Rt o Ack)) (ns c) (ab c))
  | Run Deq DqH => Some (LTau t, setth c t (Run Deq (DqN (hd c))))
  | Run Deq (DqN h) =>
      match hp c h with
      | Some (_, x) =>
          if Nat.eqb x 0
          then Some (LLin t Deq Empty, mk (hd c) (tl c) (hp c) (nxt c) (upd (th c) t (Rt Deq Empty)) (ns c) (snd (qapply Deq (ab c))))
          else Some (LTau t, setth c t (Run Deq (DqV h x)))
      | None => None
      end
  | Run Deq (DqV h x) =>
      match hp c x with
      | Some (v, _) => Some (LTau t, setth c t (Run Deq (DqC h x v)))
      | None => None
      end
  | Run Deq (DqC h x v) =>
      if Nat.eqb (hd c) h
      then Some (LLin t Deq (Val v), mk x (tl c) (hp c) (nxt c) (upd (th c) t (Rt Deq (Val v))) (ns c) (snd (qapply Deq (ab c))))
      else Some (LTau t, setth c t (Run Deq DqH))
  | Rt _ r => Some (LRet t r, setth c t Idle)
  | Run _ _ => None
  end.

Definition step (c : cfg) (l : lab) (c' : cfg) : Prop := exists t i, stepI c t i = Some (l, c').

Inductive run : list lab -> cfg -> Prop :=
| run_init : run [] init
| run_step ls c l c' : run ls c -> step c l c' -> run (ls ++ [l]) c'.

(* ---------- Invariant (énoncé) ---------- *)
Definition val (h : heap) (a : addr) : nat := match h a with Some (v, _) => v | None => 0 end.

(* [Linked h l] : l est la chaîne des nœuds depuis le factice ; le dernier a un suivant nul *)
Fixpoint Linked (h : heap) (l : list addr) : Prop :=
  match l with
  | [] => False
  | [a] => exists v, h a = Some (v, 0)
  | a :: ((b :: _) as r) => (exists v, h a = Some (v, b)) /\ b <> 0 /\ Linked h r
  end.

(* évolution du tas : valeurs figées ; un suivant non nul ne change plus *)
Definition hmono (h h' : heap) : Prop :=
  forall a v y, h a = Some (v, y) -> exists y', h' a = Some (v, y') /\ (y <> 0 -> y' = y).

(* [Before c h] : h est la tête courante ou un nœud déjà dépassé par la tête *)
Definition Before (c : cfg) (h : addr) : Prop :=
  exists pre post, ns c = pre ++ hd c :: post /\ In h (pre ++ [hd c]).

(* nœud alloué mais pas encore chaîné d'un fil *)
Definition privn (s : tstate) : option addr :=
  match s with
  | Run _ (EnT n) | Run _ (EnN n _) | Run _ (EnC n _) | Run _ (EnH n _ _) => Some n
  | _ => None
  end.

Definition tinv (c : cfg) (s : tstate) : Prop :=
  match s with
  | Idle => True
  | Rt _ _ => True
  | Run (Enq v) EnAlloc => True
  | Run (Enq v) (EnT n) => hp c n = Some (v, 0) /\ ~ In n (ns c)
  | Run (Enq v) (EnN n u) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In u (ns c)
  | Run (Enq v) (EnC n u) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In u (ns c)
  | Run (Enq v) (EnH n u x) => hp c n = Some (v, 0) /\ ~ In n (ns c) /\ In x (ns c)
  | Sw (Enq v) n u => In n (ns c)
  | Run Deq DqH => True
  | Run Deq (DqN h) => Before c h
  | Run Deq (DqV h x) => Before c h /\ x <> 0 /\ (exists w, hp c h = Some (w, x)) /\ (exists y, hp c x = Some (val (hp c) x, y))
  | Run Deq (DqC h x v) => Before c h /\ x <> 0 /\ (exists w, hp c h = Some (w, x)) /\ (exists y, hp c x = Some (v, y))
  | _ => False
  end.

Record Inv (c : cfg) : Prop := {
  i_ns : Linked (hp c) (ns c);
  i_nodup : NoDup (ns c);
  i_hd : exists pre post, ns c = pre ++ hd c :: post /\ ab c = map (val (hp c)) post;
  i_tl : In (tl c) (ns c);
  i_null : hp c 0 = None;
  i_fresh : forall a, nxt c <= a -> hp c a = None;
  i_pos : 1 <= nxt c;
  i_th : forall t, tinv c (th c t);
  i_priv : forall t u n m, t <> u -> privn (th c t) = Some n -> privn (th c u) = Some m -> n <> m }.

Lemma inv_init : Inv init.
Proof.
  constructor; simpl.
  - exists 0; reflexivity.
  - constructor; [simpl; auto | constructor].
  - exists [], []; split; reflexivity.
  - left; reflexivity.
  - reflexivity.
  - intros a H; destruct a as [|[|a]]; [reflexivity | lia | reflexivity].
  - lia.
  - intro t; exact Logic.I.
  - intros t u n m _ H; discriminate.
Qed.

(* ---------- Lemmes sur la chaîne ---------- *)
Lemma eqb_eq' a b : Nat.eqb a b = true -> a = b. Proof. apply Nat.eqb_eq. Qed.

Lemma Linked_ext h h' l : (forall a, In a l -> h a = h' a) -> Linked h l -> Linked h' l.
Proof.
  induction l as [|a l IH]; intros E L; [exact L|].
  destruct l as [|b r].
  - destruct L as [v L]. exists v. rewrite <- (E a (or_introl eq_refl)). exact L.
  - destruct L as [[v Hv] [Hb L]]. split; [|split].
    + exists v. rewrite <- (E a (or_introl eq_refl)). exact Hv.
    + exact Hb.
    + apply IH; [intros x Hx; apply E; right; exact Hx | exact L].
Qed.

Lemma Linked_in h l a : Linked h l -> In a l -> exists p, h a = Some p.
Proof.
  induction l as [|a' l IH]; intros L Hin; [contradiction|].
  destruct l as [|b r].
  - destruct L as [v L]. destruct Hin as [<-|[]]. eauto.
  - destruct L as [[v Hv] [Hb L]]. destruct Hin as [<-|Hin]; [eauto | exact (IH L Hin)].
Qed.

Lemma Linked_next_in h l a w x : Linked h l -> In a l -> h a = Some (w, x) -> x <> 0 -> In x l.
Proof.
  induction l as [|a' l IH]; intros L Hin Ha Hx; [contradiction|].
  destruct l as [|b r].
  - destruct L as [v L]. destruct Hin as [<-|[]]. rewrite L in Ha. injection Ha as <- <-. contradiction.
  - destruct L as [[v Hv] [Hb L]]. destruct Hin as [<-|Hin].
    + rewrite Hv in Ha. injection Ha as <- <-. right; left; reflexivity.
    + right. exact (IH L Hin Ha Hx).
Qed.

Lemma Linked_last h l u : Linked h l -> In u l -> (exists v, h u = Some (v, 0)) -> exists pre, l = pre ++ [u].
Proof.
  induction l as [|a' l IH]; intros L Hin [v Hv]; [contradiction|].
  destruct l as [|b r].
  - destruct Hin as [<-|[]]. exists []; reflexivity.
  - destruct L as [[v' Hv'] [Hb L]]. destruct Hin as [<-|Hin].
    + rewrite Hv in Hv'. injection Hv' as <- Hb'. exfalso; apply Hb; auto.
    + destruct (IH L Hin (ex_intro _ v Hv)) as [pre Hp]. exists (a' :: pre). simpl; rewrite <- Hp; reflexivity.
Qed.

Lemma Linked_tail h p l : Linked h (p :: l) -> l <> [] -> Linked h l.
Proof. intros L N. destruct l as [|b r]; [contradiction | exact (proj2 (proj2 L))]. Qed.

Lemma Linked_succ h pre a post w x : Linked h (pre ++ a :: post) -> h a = Some (w, x) -> x <> 0 -> exists post', post = x :: post'.
Proof.
  induction pre as [|p pre IH]; intros L Ha Hx.
  - destruct post as [|b r].
    + destruct L as [v L]. rewrite L in Ha. injection Ha as <- <-. contradiction.
    + destruct L as [[v Hv] _]. rewrite Hv in Ha. injection Ha as <- <-. exists r; reflexivity.
  - apply IH; [|exact Ha|exact Hx]. eapply Linked_tail; [exact L | destruct pre; discriminate].
Qed.

Lemma Linked_snoc h l u w n v : Linked h (l ++ [u]) -> NoDup (l ++ [u]) -> h u = Some (w, 0) -> h n = Some (v, 0) -> n <> 0 ->
  ~ In n (l ++ [u]) -> Linked (hset h u (w, n)) (l ++ [u; n]).
Proof.
  induction l as [|a l IH]; intros L ND Hu Hn Hn0 Nin.
  - simpl. split; [|split; [exact Hn0|]].
    + exists w. unfold hset; rewrite Nat.eqb_refl; reflexivity.
    + exists v. unfold hset. destruct (Nat.eqb u n) eqn:Q; [apply eqb_eq' in Q; exfalso; apply Nin; left; auto | exact Hn].
  - assert (Hau : a <> u).
    { intro E; subst a. inversion ND as [|? ? Hna _]; subst. apply Hna. apply in_or_app. right; left; reflexivity. }
    assert (Hnd : NoDup (l ++ [u])) by (inversion ND; assumption).
    assert (Hnin : ~ In n (l ++ [u])) by (intro; apply Nin; right; assumption).
    assert (IH' := IH (Linked_tail _ _ _ L (fun H => app_cons_not_nil _ _ _ (eq_sym H))) Hnd Hu Hn Hn0 Hnin).
    destruct l as [|b l'].
    + simpl in L |- *. destruct L as [[v' Hv'] [Hb L]]. split; [|split; [exact Hb | exact IH']].
      exists v'. unfold hset. destruct (Nat.eqb u a) eqn:Q; [apply eqb_eq' in Q; congruence | exact Hv'].
    + simpl in L |- *. destruct L as [[v' Hv'] [Hb L]]. split; [|split; [exact Hb | exact IH']].
      exists v'. unfold hset. destruct (Nat.eqb u a) eqn:Q; [apply eqb_eq' in Q; congruence | exact Hv'].
Qed.

Lemma NoDup_disj {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [|x l1 IH]; intros ND H1 H2; [contradiction|].
  inversion ND as [|? ? Hx ND']; subst. destruct H1 as [<-|H1].
  - apply Hx. apply in_or_app. right; exact H2.
  - exact (IH ND' H1 H2).
Qed.

(* ---------- Lemmes sur le tas ---------- *)
Lemma val_hmono h h' a p : hmono h h' -> h a = Some p -> val h' a = val h a.
Proof.
  intros M H. destruct p as [v y]. destruct (M a v y H) as (y' & H' & _).
  unfold val; rewrite H, H'; reflexivity.
Qed.

Lemma hmono_fresh h a x : h a = None -> hmono h (hset h a x).
Proof.
  intros Ha b v y H. exists y; split; [|auto]. unfold hset.
  destruct (Nat.eqb a b) eqn:Q; [apply eqb_eq' in Q; subst; congruence | exact H].
Qed.

Lemma hmono_null h u w n : h u = Some (w, 0) -> hmono h (hset h u (w, n)).
Proof.
  intros Hu b v y H. unfold hset. destruct (Nat.eqb u b) eqn:Q.
  - apply eqb_eq' in Q; subst. rewrite Hu in H. injection H as <- <-. exists n; split; [reflexivity | intro; congruence].
  - exists y; split; [exact H | auto].
Qed.

Lemma priv_some c s n : tinv c s -> privn s = Some n -> hp c n <> None.
Proof.
  intros T P. destruct s as [|[v|] p|o a b|o r]; simpl in P; try discriminate;
    destruct p; simpl in P; try discriminate; injection P as <-; simpl in T;
    try contradiction; destruct T as [T _]; rewrite T; discriminate.
Qed.

(* un état de fil [s] qui n'est pas [Idle]... : conservation de tinv par évolution compatible *)
Lemma tinv_pres c c' s : tinv c s -> hmono (hp c) (hp c') ->
  (forall n, privn s = Some n -> hp c' n = hp c n) ->
  (forall n, privn s = Some n -> In n (ns c') -> In n (ns c)) ->
  (forall a, In a (ns c) -> In a (ns c')) ->
  (forall h, Before c h -> Before c' h) -> tinv c' s.
Proof.
  intros T M H2 H3 H4 H5.
  destruct s as [|[v|] p|o a b|o r]; simpl in T |- *; try exact T;
    try (destruct p; simpl in T |- *; try contradiction; try exact Logic.I).
  - (* EnT *) destruct T as [A B]. rewrite (H2 _ eq_refl). split; [exact A | intro Hn; apply B; exact (H3 _ eq_refl Hn)].
  - destruct T as (A & B & C). rewrite (H2 _ eq_refl). split; [exact A | split; [intro Hn; apply B; exact (H3 _ eq_refl Hn) | exact (H4 _ C)]].
  - destruct T as (A & B & C). rewrite (H2 _ eq_refl). split; [exact A | split; [intro Hn; apply B; exact (H3 _ eq_refl Hn) | exact (H4 _ C)]].
  - destruct T as (A & B & C). rewrite (H2 _ eq_refl). split; [exact A | split; [intro Hn; apply B; exact (H3 _ eq_refl Hn) | exact (H4 _ C)]].
  - exact (H5 _ T).
  - destruct T as (B & X & (w & Hw) & (y & Hy)). split; [exact (H5 _ B) | split; [exact X | split]].
    + destruct (M _ _ _ Hw) as (y' & H' & E). exists w; rewrite H', (E X); reflexivity.
    + destruct (M _ _ _ Hy) as (y' & H' & E). exists y'. rewrite (val_hmono _ _ _ _ M Hy), H'. reflexivity.
  - destruct T as (B & X & (w & Hw) & (y & Hy)). split; [exact (H5 _ B) | split; [exact X | split]].
    + destruct (M _ _ _ Hw) as (y' & H' & E). exists w; rewrite H', (E X); reflexivity.
    + destruct (M _ _ _ Hy) as (y' & H' & E). exists y'. rewrite H'; reflexivity.
  - destruct o; [exact (H4 _ T) | contradiction].
Qed.

(* ---------- Préservation de l'invariant ---------- *)
Ltac sm := cbn [hd tl hp nxt th ns ab].

Lemma hmono_refl h : hmono h h.
Proof. intros a v y H; exists y; split; [exact H | intro; reflexivity]. Qed.

Lemma priv_notin c s n : tinv c s -> privn s = Some n -> ~ In n (ns c).
Proof.
  intros T P. destruct s as [|[v|] p|o a b|o r]; simpl in P; try discriminate;
    destruct p; simpl in P; try discriminate; injection P as <-; simpl in T;
    try contradiction; tauto.
Qed.

Lemma NoDup_snoc {A} (l : list A) n : NoDup l -> ~ In n l -> NoDup (l ++ [n]).
Proof.
  induction l as [|a l IH]; intros ND Nin.
  - simpl. constructor; [simpl; auto | constructor].
  - simpl. inversion ND as [|? ? Ha ND']; subst. constructor.
    + intro H. apply in_app_or in H. destruct H as [H|[H|[]]]; [exact (Ha H) | apply Nin; left; exact (eq_sym H)].
    + apply IH; [exact ND' | intro H; apply Nin; right; exact H].
Qed.

Lemma NoDup_split_uniq {A} (l1 l2 r1 r2 : list A) a : NoDup (l1 ++ a :: r1) -> l1 ++ a :: r1 = l2 ++ a :: r2 -> l1 = l2 /\ r1 = r2.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros l2 ND E.
  - destruct l2 as [|y l2].
    + simpl in E. injection E as <-. split; reflexivity.
    + simpl in E. injection E as <- ->. exfalso. inversion ND as [|? ? Hx _]; subst. apply Hx. apply in_or_app. right; left; reflexivity.
  - destruct l2 as [|y l2].
    + simpl in E. injection E as <- E2. exfalso. inversion ND as [|? ? Hx _]; subst. apply Hx. apply in_or_app. right; left; reflexivity.
    + simpl in E. injection E as <- E2. inversion ND as [|? ? _ ND']; subst. destruct (IH l2 ND' E2) as [<- <-]. split; reflexivity.
Qed.

Definition PrivOK (f : tid -> tstate) : Prop :=
  forall t u n m, t <> u -> privn (f t) = Some n -> privn (f u) = Some m -> n <> m.

Lemma priv_ok c t s : PrivOK (th c) ->
  (forall u m n, u <> t -> privn (th c u) = Some m -> privn s = Some n -> n <> m) ->
  PrivOK (upd (th c) t s).
Proof.
  intros P H t' u' n m Ne. unfold upd.
  destruct (Nat.eqb t t') eqn:E1; destruct (Nat.eqb t u') eqn:E2.
  - apply eqb_eq' in E1; apply eqb_eq' in E2; exfalso; apply Ne; congruence.
  - apply eqb_eq' in E1; subst t'. intros Hs Hu. intro e.
    refine (H u' m n _ Hu Hs e). intro; subst u'. rewrite Nat.eqb_refl in E2; discriminate.
  - apply eqb_eq' in E2; subst u'. intros Ht Hs. intro e.
    refine (H t' n m _ Ht Hs (eq_sym e)). intro; subst t'. rewrite Nat.eqb_refl in E1; discriminate.
  - exact (P t' u' n m Ne).
Qed.

Lemma priv_same c t s : PrivOK (th c) -> privn s = privn (th c t) ->
  forall u m n, u <> t -> privn (th c u) = Some m -> privn s = Some n -> n <> m.
Proof. intros P E u m n Ne Hu Hs. rewrite E in Hs. exact (P t u n m (not_eq_sym Ne) Hs Hu). Qed.

Lemma priv_none c t s : PrivOK (th c) -> privn s = None ->
  forall u m n, u <> t -> privn (th c u) = Some m -> privn s = Some n -> n <> m.
Proof. intros P E u m n Ne Hu Hs. rewrite E in Hs. discriminate. Qed.

(* pas sans effet sur le tas : seul un fil change d'état, [tl] se déplace dans [ns] *)
Lemma inv_th c t s tl' : Inv c -> tinv c s -> (privn s = None \/ privn s = privn (th c t)) -> In tl' (ns c) ->
  Inv (mk (hd c) tl' (hp c) (nxt c) (upd (th c) t s) (ns c) (ab c)).
Proof.
  intros I T P Hin. constructor; sm.
  - exact (i_ns c I).
  - exact (i_nodup c I).
  - exact (i_hd c I).
  - exact Hin.
  - exact (i_null c I).
  - exact (i_fresh c I).
  - exact (i_pos c I).
  - intro u. unfold upd. destruct (Nat.eqb t u); [exact T | exact (i_th c I u)].
  - apply priv_ok; [exact (i_priv c I) |].
    destruct P as [P|P]; [exact (priv_none c t s (i_priv c I) P) | exact (priv_same c t s (i_priv c I) P)].
Qed.

Lemma nxt_notin c : Inv c -> ~ In (nxt c) (ns c).
Proof.
  intros I Hin. destruct (Linked_in _ _ _ (i_ns c I) Hin) as [p Hp].
  rewrite (i_fresh c I (nxt c) (le_n _)) in Hp. discriminate.
Qed.

(* allocation d'un nœud : tas étendu en une adresse fraîche *)
Lemma inv_alloc c t v : Inv c -> th c t = Run (Enq v) EnAlloc ->
  Inv (mk (hd c) (tl c) (hset (hp c) (nxt c) (v, 0)) (S (nxt c)) (upd (th c) t (Run (Enq v) (EnT (nxt c)))) (ns c) (ab c)).
Proof.
  intros I E.
  assert (Hf : hp c (nxt c) = None) by (apply (i_fresh c I); lia).
  assert (M : hmono (hp c) (hset (hp c) (nxt c) (v, 0))) by (apply hmono_fresh; exact Hf).
  assert (Hns : forall a, In a (ns c) -> hp c a = hset (hp c) (nxt c) (v, 0) a).
  { intros a Ha. unfold hset. destruct (Nat.eqb (nxt c) a) eqn:Q;
      [apply eqb_eq' in Q; subst; exfalso; exact (nxt_notin c I Ha) | reflexivity]. }
  constructor; sm.
  - apply (Linked_ext (hp c)); [exact Hns | exact (i_ns c I)].
  - exact (i_nodup c I).
  - destruct (i_hd c I) as (pre & post & H1 & H2). exists pre, post; split; [exact H1|].
    rewrite H2. apply map_ext_in. intros a Ha.
    assert (Hin : In a (ns c)) by (rewrite H1; apply in_or_app; right; right; exact Ha).
    destruct (Linked_in _ _ _ (i_ns c I) Hin) as [p Hp]. symmetry. exact (val_hmono _ _ _ _ M Hp).
  - exact (i_tl c I).
  - unfold hset. destruct (Nat.eqb (nxt c) 0) eqn:Q;
      [apply eqb_eq' in Q; pose proof (i_pos c I); lia | exact (i_null c I)].
  - intros a Ha. unfold hset. destruct (Nat.eqb (nxt c) a) eqn:Q;
      [apply eqb_eq' in Q; lia | apply (i_fresh c I); lia].
  - lia.
  - intro u. unfold upd. destruct (Nat.eqb t u) eqn:Q.
    + cbn [tinv hp ns]. split; [unfold hset; rewrite Nat.eqb_refl; reflexivity | exact (nxt_notin c I)].
    + refine (tinv_pres c _ _ (i_th c I u) _ _ _ _ _).
      * exact M.
      * intros n Pn. sm. unfold hset. destruct (Nat.eqb (nxt c) n) eqn:Q2; [|reflexivity].
        apply eqb_eq' in Q2; subst n. exfalso. exact (priv_some c _ _ (i_th c I u) Pn Hf).
      * intros n _ Hn. exact Hn.
      * intros a Ha. exact Ha.
      * intros h Hb. exact Hb.
  - apply priv_ok; [exact (i_priv c I) |]. intros u' m n Ne Hu Hs. cbn [privn] in Hs. injection Hs as <-.
    intro e. exact (priv_some c _ m (i_th c I u') Hu (eq_ind _ (fun z => hp c z = None) Hf _ e)).
Qed.

(* CAS réussi sur le suivant du dernier nœud : point de linéarisation de l'enfilage *)
Lemma inv_encas c t v n u w : Inv c -> th c t = Run (Enq v) (EnC n u) -> hp c u = Some (w, 0) ->
  Inv (mk (hd c) (tl c) (hset (hp c) u (w, n)) (nxt c) (upd (th c) t (Sw (Enq v) n u)) (ns c ++ [n]) (ab c ++ [v])).
Proof.
  intros I E Hu.
  pose proof (i_th c I t) as T; rewrite E in T; cbn [tinv] in T. destruct T as (Hn & Nn & Uin).
  assert (M : hmono (hp c) (hset (hp c) u (w, n))) by (apply hmono_null; exact Hu).
  assert (n0 : n <> 0) by (intro; subst n; rewrite (i_null c I) in Hn; discriminate).
  destruct (Linked_last _ _ _ (i_ns c I) Uin (ex_intro _ w Hu)) as [pre Hpre].
  assert (Hnd : NoDup (ns c ++ [n])) by (apply NoDup_snoc; [exact (i_nodup c I) | exact Nn]).
  assert (Hhn : hset (hp c) u (w, n) n = Some (v, 0)).
  { unfold hset. destruct (Nat.eqb u n) eqn:Q; [apply eqb_eq' in Q; subst u; exfalso; exact (Nn Uin) | exact Hn]. }
  constructor; sm.
  - pose proof (i_ns c I) as L0; rewrite Hpre in L0.
    pose proof (i_nodup c I) as ND0; rewrite Hpre in ND0.
    assert (Nn' : ~ In n (pre ++ [u])) by (rewrite <- Hpre; exact Nn).
    pose proof (Linked_snoc _ _ _ _ _ _ L0 ND0 Hu Hn n0 Nn') as L1.
    rewrite Hpre, <- app_assoc. exact L1.
  - exact Hnd.
  - destruct (i_hd c I) as (pre0 & post & H1 & H2). exists pre0, (post ++ [n]). split.
    + rewrite H1, <- app_assoc. reflexivity.
    + rewrite map_app, H2. cbn [map]. f_equal.
      * apply map_ext_in. intros a Ha.
        assert (Hin : In a (ns c)) by (rewrite H1; apply in_or_app; right; right; exact Ha).
        destruct (Linked_in _ _ _ (i_ns c I) Hin) as [p Hp]. symmetry. exact (val_hmono _ _ _ _ M Hp).
      * unfold val. rewrite Hhn. reflexivity.
  - apply in_or_app. left. exact (i_tl c I).
  - unfold hset. destruct (Nat.eqb u 0) eqn:Q;
      [apply eqb_eq' in Q; subst u; rewrite (i_null c I) in Hu; discriminate | exact (i_null c I)].
  - intros a Ha. unfold hset. destruct (Nat.eqb u a) eqn:Q;
      [apply eqb_eq' in Q; subst a; rewrite (i_fresh c I u Ha) in Hu; discriminate | apply (i_fresh c I); exact Ha].
  - exact (i_pos c I).
  - intro u'. unfold upd. destruct (Nat.eqb t u') eqn:Q.
    + cbn [tinv ns]. apply in_or_app. right. left. reflexivity.
    + refine (tinv_pres c _ _ (i_th c I u') _ _ _ _ _).
      * exact M.
      * intros n' Pn. sm. unfold hset. destruct (Nat.eqb u n') eqn:Q2; [|reflexivity].
        apply eqb_eq' in Q2; subst n'. exfalso. exact (priv_notin c _ u (i_th c I u') Pn Uin).
      * intros n' Pn Hin. cbn [ns] in Hin. destruct (in_app_or _ _ _ Hin) as [H|[H|[]]]; [exact H|].
        exfalso. refine (i_priv c I t u' n n' (proj1 (Nat.eqb_neq _ _) Q) _ Pn H). rewrite E. reflexivity.
      * intros a Ha. apply in_or_app. left. exact Ha.
      * intros h Hb. destruct Hb as (pre1 & post1 & E1 & E2). unfold Before. sm.
        exists pre1, (post1 ++ [n]). split; [rewrite E1, <- app_assoc; reflexivity | exact E2].
  - apply priv_ok; [exact (i_priv c I) |]. intros u' m n' Ne Hu' Hs. cbn [privn] in Hs. discriminate.
Qed.

(* CAS réussi sur la tête : point de linéarisation du défilage *)
Lemma inv_dqcas c t h x v : Inv c -> th c t = Run Deq (DqC h x v) -> hd c = h ->
  exists ab', ab c = v :: ab' /\
    Inv (mk x (tl c) (hp c) (nxt c) (upd (th c) t (Rt Deq (Val v))) (ns c) ab').
Proof.
  intros I E Hh.
  pose proof (i_th c I t) as T; rewrite E in T; cbn [tinv] in T. destruct T as (Bf & Xn & (w & Hw) & (y & Hy)).
  destruct (i_hd c I) as (pre & post & H1 & H2).
  subst h.
  destruct (Linked_succ _ _ _ _ _ _ (eq_rect _ (Linked (hp c)) (i_ns c I) _ H1) Hw Xn) as (post' & Hp).
  subst post.
  exists (map (val (hp c)) post'). split.
  - rewrite H2. cbn [map]. f_equal. unfold val. rewrite Hy. reflexivity.
  - constructor; sm.
    + exact (i_ns c I).
    + exact (i_nodup c I).
    + exists (pre ++ [hd c]), post'. split; [rewrite H1, <- app_assoc; reflexivity | reflexivity].
    + exact (i_tl c I).
    + exact (i_null c I).
    + exact (i_fresh c I).
    + exact (i_pos c I).
    + intro u. unfold upd. destruct (Nat.eqb t u) eqn:Q; [exact Logic.I|].
      refine (tinv_pres c _ _ (i_th c I u) _ _ _ _ _).
      * apply hmono_refl.
      * intros n _. reflexivity.
      * intros n _ Hn. exact Hn.
      * intros a Ha. exact Ha.
      * intros h' Hb. destruct Hb as (pre1 & post1 & E1 & E2).
        destruct (NoDup_split_uniq pre1 pre post1 (x :: post') (hd c) (eq_rect _ (fun l => NoDup l) (i_nodup c I) _ E1)
                    (eq_trans (eq_sym E1) H1)) as [Ep Eq0].
        subst pre1 post1.
        unfold Before. sm. exists (pre ++ [hd c]), post'. split; [rewrite H1, <- app_assoc; reflexivity|].
        apply in_or_app. left. exact E2.
    + apply priv_ok; [exact (i_priv c I) |]. intros u' m n' Ne Hu' Hs. cbn [privn] in Hs. discriminate.
Qed.

(* défilage vide : si le suivant de la tête (ou d'un nœud déjà dépassé) est nul, la file abstraite est vide *)
Lemma dqn_empty c h w : Inv c -> Before c h -> hp c h = Some (w, 0) -> ab c = [].
Proof.
  intros I (pre & post & E1 & Hin) Hh.
  destruct (i_hd c I) as (pre' & post' & E2 & E3).
  assert (E5 : ns c = (pre ++ [hd c]) ++ post) by (rewrite E1, <- app_assoc; reflexivity).
  destruct (NoDup_split_uniq pre pre' post post' (hd c) (eq_rect _ (fun l => NoDup l) (i_nodup c I) _ E1)
              (eq_trans (eq_sym E1) E2)) as [_ Epp].
  assert (Hin' : In h (ns c)).
  { rewrite E1. apply in_or_app. destruct (in_app_or _ _ _ Hin) as [H|[H|[]]]; [left; exact H | right; left; exact H]. }
  destruct (Linked_last _ _ _ (i_ns c I) Hin' (ex_intro _ w Hh)) as [pre0 Hl].
  assert (XL : post = [] \/ exists l z, post = l ++ [z]).
  { destruct post as [|a0 post0]; [left; reflexivity | right].
    destruct (exists_last (l := a0 :: post0) ltac:(discriminate)) as (l & z & Hz). exists l, z. exact Hz. }
  destruct XL as [Z | (l & z & Hz)].
  - rewrite E3, <- Epp, Z. reflexivity.
  - exfalso.
    assert (E4 : pre0 ++ [h] = (pre ++ hd c :: l) ++ [z]).
    { rewrite <- Hl, E1, Hz, <- app_assoc. reflexivity. }
    destruct (app_inj_tail _ _ _ _ E4) as [_ Ez].
    pose proof (i_nodup c I) as ND. rewrite E5 in ND.
    refine (NoDup_disj _ _ h ND Hin _). rewrite Hz. apply in_or_app. right. left. exact (eq_sym Ez).
Qed.

(* ---------- Spécification d'un pas ---------- *)
Lemma Before_in c h : Before c h -> In h (ns c).
Proof.
  intros (pre & post & E & Hin). rewrite E. apply in_or_app.
  destruct (in_app_or _ _ _ Hin) as [H|[H|[]]]; [left; exact H | right; left; exact H].
Qed.

Definition sp (c : cfg) (l : lab) (c' : cfg) : Prop :=
  Inv c' /\
  (forall u o r, l = LLin u o r -> qapply o (ab c) = (r, ab c')) /\
  (match l with LLin _ _ _ => True | _ => ab c' = ab c /\ hd c' = hd c /\ ns c' = ns c end) /\
  hmono (hp c) (hp c') /\
  (hp c' = hp c \/
   (exists w, hp c' = hset (hp c) (nxt c) (w, 0) /\ hp c (nxt c) = None) \/
   (exists a w n, hp c a = Some (w, 0) /\ hp c' = hset (hp c) a (w, n) /\ n <> 0 /\ exists u v, l = LLin u (Enq v) Ack)) /\
  (hd c' = hd c \/ exists u v, l = LLin u Deq (Val v)).

Lemma sp_tau c t s tl' l : Inv c -> tinv c s -> (privn s = None \/ privn s = privn (th c t)) -> In tl' (ns c) ->
  (forall u o r, l <> LLin u o r) ->
  sp c l (mk (hd c) tl' (hp c) (nxt c) (upd (th c) t s) (ns c) (ab c)).
Proof.
  intros I T P Hin NL. unfold sp. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - exact (inv_th c t s tl' I T P Hin).
  - intros u o r e. exfalso. exact (NL u o r e).
  - destruct l as [x y|x y z|x y|x]; try (exfalso; exact (NL x y z eq_refl)); cbn; repeat (first [reflexivity | split]).
  - apply hmono_refl.
  - left. reflexivity.
  - left. reflexivity.
Qed.

Lemma stepI_spec c t i l c' : Inv c -> stepI c t i = Some (l, c') -> sp c l c'.
Proof.
  intros I S. unfold stepI in S.
  destruct (th c t) as [|[v|] [|n|n u|n u|n u x | | h|h x|h x v0]|o n u|o r] eqn:E; try discriminate;
    pose proof (i_th c I t) as T; rewrite E in T; try cbn [tinv] in T.
  - (* Idle *)
    injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [destruct i; exact Logic.I | left; destruct i; reflexivity | exact (i_tl c I) | intros; discriminate].
  - (* EnAlloc *)
    injection S as <- <-.
    assert (Hf : hp c (nxt c) = None) by (apply (i_fresh c I); lia).
    unfold sp. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    + exact (inv_alloc c t v I E).
    + intros; discriminate.
    + cbn; repeat (first [reflexivity | split]).
    + apply hmono_fresh; exact Hf.
    + right; left. exists v. split; [reflexivity | exact Hf].
    + left; reflexivity.
  - (* EnT *)
    injection S as <- <-. destruct T as [A B].
    refine (sp_tau c t _ _ _ I _ _ _ _); [cbn [tinv]; exact (conj A (conj B (i_tl c I))) | right; rewrite E; reflexivity | exact (i_tl c I) | intros; discriminate].
  - (* EnN *)
    destruct T as (A & B & C).
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate]. injection S as <- <-.
    destruct (Nat.eqb x 0) eqn:Q.
    + refine (sp_tau c t _ _ _ I _ _ _ _); [cbn [tinv]; exact (conj A (conj B C)) | right; rewrite E; reflexivity | exact (i_tl c I) | intros; discriminate].
    + assert (Hx : x <> 0) by (intro; subst x; discriminate).
      pose proof (Linked_next_in _ _ _ _ _ (i_ns c I) C Hu Hx) as Cx.
      refine (sp_tau c t _ _ _ I _ _ _ _); [cbn [tinv]; exact (conj A (conj B Cx)) | right; rewrite E; reflexivity | exact (i_tl c I) | intros; discriminate].
  - (* EnC *)
    destruct T as (A & B & C).
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q; injection S as <- <-.
    + apply eqb_eq' in Q; subst x.
      assert (n0 : n <> 0) by (intro; subst n; rewrite (i_null c I) in A; discriminate).
      unfold sp. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      * exact (inv_encas c t v n u w I E Hu).
      * intros u0 o r e. injection e as <- <- <-. cbn [ab]. reflexivity.
      * exact Logic.I.
      * apply hmono_null; exact Hu.
      * right; right. exists u, w, n. split; [exact Hu | split; [reflexivity | split; [exact n0 | exists t, v; reflexivity]]].
      * left; reflexivity.
    + refine (sp_tau c t _ _ _ I _ _ _ _); [cbn [tinv]; exact (conj A B) | right; rewrite E; reflexivity | exact (i_tl c I) | intros; discriminate].
  - (* EnH *)
    destruct T as (A & B & C). injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [cbn [tinv]; exact (conj A B) | right; rewrite E; reflexivity | | intros; discriminate].
    destruct (Nat.eqb (tl c) u); [exact C | exact (i_tl c I)].
  - (* DqH *)
    injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [| left; reflexivity | exact (i_tl c I) | intros; discriminate].
    cbn [tinv]. destruct (i_hd c I) as (pre & post & H1 & _). exists pre, post. split; [exact H1 | apply in_or_app; right; left; reflexivity].
  - (* DqN *)
    destruct (hp c h) as [[w x]|] eqn:Hh; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q.
    + apply eqb_eq' in Q; subst x. injection S as <- <-.
      pose proof (dqn_empty c h w I T Hh) as Hab.
      replace (snd match ab c with [] => (Empty, []) | v1 :: r1 => (Val v1, r1) end) with (ab c) by (rewrite Hab; reflexivity).
      unfold sp. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      * exact (inv_th c t (Rt Deq Empty) (tl c) I Logic.I (or_introl eq_refl) (i_tl c I)).
      * intros u0 o r e. injection e as <- <- <-. cbn [ab]. rewrite Hab. reflexivity.
      * exact Logic.I.
      * apply hmono_refl.
      * left; reflexivity.
      * left; reflexivity.
    + injection S as <- <-.
      assert (Hx : x <> 0) by (intro; subst x; discriminate).
      pose proof (Linked_next_in _ _ _ _ _ (i_ns c I) (Before_in c h T) Hh Hx) as Cx.
      destruct (Linked_in _ _ _ (i_ns c I) Cx) as [[v1 y1] Hy].
      refine (sp_tau c t _ _ _ I _ _ _ _); [| left; reflexivity | exact (i_tl c I) | intros; discriminate].
      cbn [tinv]. split; [exact T | split; [exact Hx | split; [exists w; exact Hh | exists y1; unfold val; rewrite Hy; reflexivity]]].
  - (* DqV *)
    destruct T as (Bf & Xn & (w & Hw) & (y & Hy)).
    destruct (hp c x) as [[v1 y1]|] eqn:Hx; [|discriminate]. injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [| left; reflexivity | exact (i_tl c I) | intros; discriminate].
    cbn [tinv]. split; [exact Bf | split; [exact Xn | split; [exists w; exact Hw | exists y1; exact Hx]]].
  - (* DqC *)
    destruct (Nat.eqb (hd c) h) eqn:Q.
    + apply eqb_eq' in Q. injection S as <- <-.
      destruct (inv_dqcas c t h x v0 I E Q) as (ab' & Hab & I').
      rewrite Hab. cbn [qapply snd].
      unfold sp. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      * exact I'.
      * intros u0 o r e. injection e as <- <- <-. cbn [ab]. rewrite Hab. reflexivity.
      * exact Logic.I.
      * apply hmono_refl.
      * left; reflexivity.
      * right. exists t, v0. reflexivity.
    + injection S as <- <-.
      refine (sp_tau c t _ _ _ I _ _ _ _); [exact Logic.I | left; reflexivity | exact (i_tl c I) | intros; discriminate].
  - (* Sw *)
    destruct o as [v|]; [|contradiction]. injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [exact Logic.I | left; reflexivity | | intros; discriminate].
    destruct (Nat.eqb (tl c) u); [exact T | exact (i_tl c I)].
  - (* Rt *)
    injection S as <- <-.
    refine (sp_tau c t _ _ _ I _ _ _ _); [exact Logic.I | left; reflexivity | exact (i_tl c I) | intros; discriminate].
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

Fixpoint lins (ls : list lab) : list (op * res) :=
  match ls with [] => [] | LLin _ o r :: t => (o, r) :: lins t | _ :: t => lins t end.

Lemma lins_app a b : lins (a ++ b) = lins a ++ lins b.
Proof. induction a as [|[] ?]; simpl; auto; rewrite IHa; auto. Qed.

Lemma qrun_app a b s : qrun (a ++ b) s = match qrun a s with Some s' => qrun b s' | None => None end.
Proof.
  revert s; induction a as [|[o r] a IH]; intro s; simpl; auto.
  destruct (qapply o s) as [r' s'] eqn:E; destruct (res_eqb r r'); auto.
Qed.

(* Théorème : dans toute exécution, la suite des points de linéarisation est une exécution légale de la file
   séquentielle depuis la file vide, et elle aboutit à la file fantôme courante. *)
Theorem history_legal ls c : run ls c -> qrun (lins ls) [] = Some (ab c).
Proof.
  intro R; induction R as [| ls c l c' R IH St]; [reflexivity|].
  rewrite lins_app, qrun_app, IH.
  destruct l as [t o | t o r | t r | t]; simpl.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
  - rewrite (lin_legal c t o r c' (inv_run _ _ R) St); rewrite res_eqb_refl; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
  - destruct St as (t0 & i & H); destruct (stepI_spec c t0 i _ c' (inv_run _ _ R) H) as (_ & _ & X & _); simpl in X; destruct X as [-> _]; reflexivity.
Qed.

(* 2. La file fantôme est bien celle de la mémoire : les valeurs des nœuds qui suivent la tête, dans l'ordre de la chaîne. *)
Theorem abstraction_correct ls c : run ls c ->
  Linked (hp c) (ns c) /\ exists pre post, ns c = pre ++ hd c :: post /\ ab c = map (val (hp c)) post.
Proof. intro R; pose proof (inv_run _ _ R) as I; exact (conj (i_ns c I) (i_hd c I)). Qed.

(* 3. Protocole par fil : Call, puis Lin de la même opération, puis Ret du même résultat, cycliquement.
   Le point de linéarisation d'une opération tombe donc entre son appel et son retour. *)
Inductive pend := PIdle | PCalled (o : op) | PLined (o : op) (r : res).

Definition ev_step (t : tid) (p : pend) (l : lab) : option pend :=
  match l with
  | LCall t' o => if Nat.eqb t t' then match p with PIdle => Some (PCalled o) | _ => None end else Some p
  | LLin t' o r => if Nat.eqb t t' then match p with PCalled o' => if op_eqb o o' then Some (PLined o r) else None | _ => None end else Some p
  | LRet t' r => if Nat.eqb t t' then match p with PLined _ r' => if res_eqb r r' then Some PIdle else None | _ => None end else Some p
  | LTau _ => Some p
  end.

Fixpoint acc (t : tid) (p : pend) (ls : list lab) : option pend :=
  match ls with [] => Some p | l :: r => match ev_step t p l with Some p' => acc t p' r | None => None end end.

Lemma acc_app t p a b : acc t p (a ++ b) = match acc t p a with Some p' => acc t p' b | None => None end.
Proof. revert p; induction a as [|l a IH]; intro p; simpl; auto. destruct (ev_step t p l); auto. Qed.

(* un fil linéarisé mais pas encore revenu (Sw : file en train d'avancer la queue ; Rt : résultat prêt) est en attente du retour *)
Definition rel (s : tstate) (p : pend) : Prop :=
  match s, p with
  | Idle, PIdle => True
  | Run o _, PCalled o' => o = o'
  | Sw o _ _, PLined o' r' => o = o' /\ r' = Ack
  | Rt o r, PLined o' r' => o = o' /\ r = r'
  | _, _ => False
  end.

Lemma upd_same {A} (f : nat -> A) t x : upd f t x t = x.
Proof. unfold upd; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma upd_other {A} (f : nat -> A) t u x : Nat.eqb t u = false -> upd f t x u = f u.
Proof. unfold upd; intro H; rewrite H; reflexivity. Qed.

Lemma rel_tau c t0 s t p : (forall q, rel (th c t0) q -> rel s q) -> rel (th c t) p ->
  exists p', ev_step t p (LTau t0) = Some p' /\ rel (upd (th c) t0 s t) p'.
Proof.
  intros H R. exists p. split; [reflexivity|].
  destruct (Nat.eqb t0 t) eqn:Q.
  - apply eqb_eq' in Q; subst t0. rewrite upd_same. apply H. exact R.
  - rewrite upd_other by exact Q. exact R.
Qed.

Lemma rel_call c t0 i t p : th c t0 = Idle -> rel (th c t) p ->
  exists p', ev_step t p (LCall t0 i) = Some p' /\ rel (upd (th c) t0 (Run i (start i)) t) p'.
Proof.
  intros E R. cbn [ev_step]. destruct (Nat.eqb t t0) eqn:Q.
  - apply eqb_eq' in Q; subst t0. rewrite E in R. destruct p; simpl in R; try contradiction.
    exists (PCalled i). split; [reflexivity|]. rewrite upd_same. reflexivity.
  - exists p. split; [reflexivity|].
    rewrite upd_other; [exact R | rewrite Nat.eqb_sym; exact Q].
Qed.

Lemma rel_lin c t0 o pc0 r s t p : th c t0 = Run o pc0 -> rel s (PLined o r) -> rel (th c t) p ->
  exists p', ev_step t p (LLin t0 o r) = Some p' /\ rel (upd (th c) t0 s t) p'.
Proof.
  intros E Hs R. cbn [ev_step]. destruct (Nat.eqb t t0) eqn:Q.
  - apply eqb_eq' in Q; subst t0. rewrite E in R. destruct p; simpl in R; try contradiction.
    subst o0. rewrite op_eqb_refl. exists (PLined o r). split; [reflexivity|]. rewrite upd_same. exact Hs.
  - exists p. split; [reflexivity|].
    rewrite upd_other; [exact R | rewrite Nat.eqb_sym; exact Q].
Qed.

Lemma rel_ret c t0 o r t p : th c t0 = Rt o r -> rel (th c t) p ->
  exists p', ev_step t p (LRet t0 r) = Some p' /\ rel (upd (th c) t0 Idle t) p'.
Proof.
  intros E R. cbn [ev_step]. destruct (Nat.eqb t t0) eqn:Q.
  - apply eqb_eq' in Q; subst t0. rewrite E in R. destruct p; simpl in R; try contradiction.
    destruct R as [_ <-]. rewrite res_eqb_refl. exists PIdle. split; [reflexivity|]. rewrite upd_same. exact I.
  - exists p. split; [reflexivity|].
    rewrite upd_other; [exact R | rewrite Nat.eqb_sym; exact Q].
Qed.

Ltac relsame E :=
  rewrite E; intros q H; destruct q; simpl in H |- *;
  first [exact H | (destruct H as [A B]; subst; split; reflexivity)].

Lemma stepI_rel c t0 i l c' : stepI c t0 i = Some (l, c') ->
  forall t p, rel (th c t) p -> exists p', ev_step t p l = Some p' /\ rel (th c' t) p'.
Proof.
  intros S t p Hr. unfold stepI in S.
  destruct (th c t0) as [|[v|] [|n|n u|n u|n u x | | h|h x|h x v0]|o n u|o r] eqn:E; try discriminate.
  - (* Idle *) injection S as <- <-. exact (rel_call c t0 i t p E Hr).
  - (* EnAlloc *) injection S as <- <-. refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* EnT *) injection S as <- <-. refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* EnN *)
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate]. injection S as <- <-.
    refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* EnC *)
    destruct (hp c u) as [[w x]|] eqn:Hu; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q; injection S as <- <-.
    + refine (rel_lin c t0 (Enq v) (EnC n u) Ack _ t p E _ Hr). simpl. split; reflexivity.
    + refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* EnH *) injection S as <- <-. refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* DqH *) injection S as <- <-. refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* DqN *)
    destruct (hp c h) as [[w x]|] eqn:Hh; [|discriminate].
    destruct (Nat.eqb x 0) eqn:Q; injection S as <- <-.
    + refine (rel_lin c t0 Deq (DqN h) Empty _ t p E _ Hr). simpl. split; reflexivity.
    + refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* DqV *)
    destruct (hp c x) as [[w y]|] eqn:Hx; [|discriminate]. injection S as <- <-.
    refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* DqC *)
    destruct (Nat.eqb (hd c) h) eqn:Q; injection S as <- <-.
    + refine (rel_lin c t0 Deq (DqC h x v0) (Val v0) _ t p E _ Hr). simpl. split; reflexivity.
    + refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* Sw *) injection S as <- <-. refine (rel_tau c t0 _ t p _ Hr); relsame E.
  - (* Rt *) injection S as <- <-. exact (rel_ret c t0 o r t p E Hr).
Qed.

Theorem protocol ls c : run ls c -> forall t, exists p, acc t PIdle ls = Some p /\ rel (th c t) p.
Proof.
  intro R; induction R as [| ls c l c' R IH St]; intro t.
  - exists PIdle; simpl; auto.
  - destruct (IH t) as (p & Hp & Hr). rewrite acc_app, Hp; simpl.
    destruct St as (t0 & i & H).
    destruct (stepI_rel c t0 i l c' H t p Hr) as (p' & E & R'). exists p'; rewrite E; auto.
Qed.

(* ---------- Pont vers un modèle mémoire faible (énoncés prouvés ; le passage à C11 lui-même n'est pas fait) ---------- *)
(* Obligations que toute preuve en mémoire faible doit reprendre : (1) la valeur d'un nœud est écrite une fois, à
   l'allocation, jamais modifiée ; son suivant passe une seule fois de nul à une adresse ; (2) la tête [hd] ne change
   qu'aux points de linéarisation de défilages réussis. *)
Theorem nodes_write_once ls c l c' : run ls c -> step c l c' -> hmono (hp c) (hp c').
Proof.
  intros R (t & i & H). destruct (stepI_spec c t i l c' (inv_run _ _ R) H) as (_ & _ & _ & M & _).
  exact M.
Qed.

Theorem hd_changes_only_at_lin ls c l c' : run ls c -> step c l c' -> hd c' <> hd c ->
  exists t o r, l = LLin t o r.
Proof.
  intros R (t & i & H) N. destruct (stepI_spec c t i l c' (inv_run _ _ R) H) as (_ & _ & _ & _ & _ & [E | (u & v & E)]).
  - exfalso; exact (N E).
  - exists u, Deq, (Val v). exact E.
Qed.

Print Assumptions history_legal.
Print Assumptions abstraction_correct.
Print Assumptions protocol.
Print Assumptions nodes_write_once.
Print Assumptions hd_changes_only_at_lin.
