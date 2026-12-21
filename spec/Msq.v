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
