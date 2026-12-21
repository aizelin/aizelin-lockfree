(* Tests calculés (vm_compute) : exécutions explicites, puis exploration exhaustive des entrelacements bornés. *)
From Stdlib Require Import List Arith Bool.
Import ListNotations.
From AizelinLockfree Require Import Treiber.

(* exécution d'un ordonnancement [(fil, opération appelée si au repos)] ; renvoie étiquettes et configuration *)
Fixpoint exec (c : cfg) (s : list (tid * op)) : list lab * cfg :=
  match s with
  | [] => ([], c)
  | (t, i) :: r => match stepI c t i with
                   | Some (l, c') => let (ls, cf) := exec c' r in (l :: ls, cf)
                   | None => exec c r
                   end
  end.

Fixpoint chain (h : heap) (a : addr) (fuel : nat) : option (list nat) :=
  match fuel with
  | 0 => None
  | S f => if Nat.eqb a 0 then Some [] else match h a with
           | Some (v, nx) => match chain h nx f with Some l => Some (v :: l) | None => None end
           | None => None end
  end.

(* 1. séquentiel : push 1, push 2, pop, pop, pop (fil 0) *)
Definition run1 := exec init (flat_map (fun o => repeat (0, o) 5) [Push 1; Push 2; Pop; Pop] ++ repeat (0, Pop) 3).
Example t1 : lins (fst run1) = [(Push 1, Ack); (Push 2, Ack); (Pop, Val 2); (Pop, Val 1); (Pop, Empty)].
Proof. vm_compute. reflexivity. Qed.

(* 2. un CAS échoue : les fils 0 et 1 lisent la tête vide, le fil 0 gagne, le fil 1 réessaie *)
Definition sch2 : list (tid * op) :=
  [(0, Push 10); (1, Push 20); (0, Push 10); (1, Push 20); (0, Push 10); (1, Push 20); (0, Push 10); (0, Push 10);
   (1, Push 20); (1, Push 20); (1, Push 20); (1, Push 20); (1, Push 20); (1, Push 20); (1, Push 20); (1, Push 20)].
Definition run2 := exec init sch2.
Example t2 : chain (hp (snd run2)) (hd (snd run2)) 10 = Some [20; 10] /\ ab (snd run2) = [20; 10].
Proof. vm_compute. split; reflexivity. Qed.

(* 3. exploration exhaustive : scripts par fil, profondeur bornée ; à chaque état, la mémoire se lit comme la pile fantôme,
   et à chaque feuille la suite des points de linéarisation est légale. *)
Definition scripts := tid -> list op.
Definition ok (c : cfg) (ls : list lab) : bool :=
  match chain (hp c) (hd c) (nxt c + 1), seq_run (lins ls) [] with
  | Some l, Some s => if list_eq_dec Nat.eq_dec l (ab c) then (if list_eq_dec Nat.eq_dec s (ab c) then true else false) else false
  | _, _ => false
  end.

(* [nb] fils numérotés 0..nb-1 ; [sc t] : opérations restant à appeler par le fil t *)
Fixpoint explore (fuel : nat) (nb : nat) (c : cfg) (ls : list lab) (sc : tid -> list op) : bool :=
  ok c ls &&
  match fuel with
  | 0 => true
  | S f =>
      (fix go (t : nat) : bool :=
         match t with
         | 0 => true
         | S t' =>
             (match th c t' with
              | Idle => match sc t' with
                        | [] => true
                        | i :: r => match stepI c t' i with
                                    | Some (l, c') => explore f nb c' (ls ++ [l]) (upd sc t' r)
                                    | None => false end end
              | _ => match stepI c t' Pop with
                     | Some (l, c') => explore f nb c' (ls ++ [l]) sc
                     | None => false end
              end) && go t'
         end) nb
  end.

Definition sc3 : tid -> list op := fun t => match t with 0 => [Push 1] | 1 => [Push 2] | 2 => [Pop] | _ => [] end.
Example t3 : explore 14 3 init [] sc3 = true.
Proof. vm_compute. reflexivity. Qed.

Definition sc2 : tid -> list op := fun t => match t with 0 => [Push 1; Pop] | 1 => [Push 2; Pop] | _ => [] end.
Example t4 : explore 18 2 init [] sc2 = true.
Proof. vm_compute. reflexivity. Qed.
