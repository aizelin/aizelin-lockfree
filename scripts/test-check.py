#!/usr/bin/env python3
"""Cas fautifs et cas sains des contrôles de sources (check-rocq.py et check-axioms.py).  Code 0 si tous sont jugés juste."""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

# fait taire les avertissements qui signaleraient un Context devenu axiome après un Reset
WARN = 'Set Warnings "-declaration-outside-section,-undo-batch-mode". '

REFUSES = [
    "Axiom x : False.", "Axioms x y : False.", "Parameter x : False.", "Parameters x y : nat.", "Conjecture x : False.",
    "Local Axiom x : False.", "Global Parameter x : False.", "Polymorphic Axiom x : False.", "Monomorphic Axiom x : False.",
    "#[local] Axiom x : False.", "#[global, universes(polymorphic)] Parameter x : False.",
    "Program Axiom x : False.", "#[local] Program Axiom x : False.", "Timeout 5 Axiom x : False.",
    "Time Timeout 5 Axiom x : False.", "Redirect \"f\" Axiom x : False.", "Succeed Axiom x : False.",
    "Instructions Axiom x : False.", "Profile Axiom x : False.", "Export Axiom x : False.",
    "Declare Instance x : False.", "#[local] Declare Instance x : False.", "Timeout 5 Declare Instance x : False.",
    "Declare\n  Instance x : False.", "Declare Module M : T.", "Declare Module Import M : T.",
    "Module Type T. Parameter x : False. End T.",
    "Context (x : False).", "Program Context (x : False).", "Timeout 5 Variable x : False.",
    "Polymorphic Hypothesis x : False.", "Variables x y : False.", "Hypotheses x y : False.",
    "Module M. Context (x : False). End M.",
    "Section S. End S. Context (x : False).",
    "Section S. Timeout 5 End S. Context (x : False).",
    "Section S. #[local] End S. Context (x : False).",
    "Fail Section S. Context (x : False).",
    "Succeed Section S. Context (x : False).",
    "Section S. Fail End T. End S. Context (x : False).",
    "Lemma x : False. Admitted.", "Lemma x : False. Proof. admit. Admitted.", "Proof. give_up.",
    "#[bypass_check(guard)] Fixpoint f (n : nat) : False := f n.", "Unset Guard Checking.",
    "Local Unset Universe Checking.", "Admit Obligations.",
    "Symbol f : nat -> nat.", "Primitive x := #int63_type.", "Rewrite Rule r := f 0 => 0.",
    "Set Definitional UIP.", "Declare ML Module \"m\".",
    "Load \"autre\".", "Load Verbose autre.", WARN + "Load \"autre\".",
    WARN + "Section S. Reset S. Context (x : False).", WARN + "Section S. Back 1. Context (x : False).",
    WARN + "Section S. BackTo 1. Context (x : False).", WARN + "Section S. Undo. Context (x : False).",
    "Set Type In Type.", "Local Set Definitional UIP.", "Declare ML Module \"rocq-runtime.plugins.extraction\".",
    "Load \"F\".", "Load F.", "Load Verbose \"F\".", "Section S. Load \"F\". Variable x : False.",
    "Section S. Reset S. Variable x : False.", "Time Reset S.", "Reset Initial.", "Back 1.", "BackTo 1.", "Undo.",
    "Restart.", "Proof. { Undo. }", "Proof. - Restart.", "Set Warnings \"-declaration-outside-section\".",
    "Set Warnings \"-undo-batch-mode\".", "Set Warnings \"-all\".", "Local Set Warnings \"-default\".",
    "Set Warnings \"+default, -vernacular\".", "#[warnings=\"-declaration-outside-section\"] Definition x := 0.",
    "Include Typ.", "Include Type Typ.", "Include(Typ).", "Include\n  Typ.", "Time Include Typ.", "Timeout 5 Include Typ.",
    "Timeout 5 Section S. Program Context (x : nat). End S.", "Timeout 5Load \"f\".", "Timeout 5Reset x.",
    "Timeout 5Axiom x : False.", "Timeout 0x5Parameter x : False.", "Proof. Timeout 5Admitted.", "Timeout 5Include Typ.",
    "Timeout 1_000 Include Typ.", "Timeout 0x10 Include Typ.", "Timeout 1_000 Module M := E <+ Typ.",
    "Timeout 1_000 Load \"f\".", "Timeout 0x10 Reset x.",
    "Redirect \"f\" Include Typ.", "Succeed Include Typ.", "Proof. { Include Typ. }",
    "From Stdlib Require Import Structures.Equalities. Include Typ.", "Module M. Include Typ. End M.",
    "Module M <: Typ. Include Typ. End M.", "Include E <+ Typ.", "Module M := E <+ Typ.", "Time Module M := E <+ Typ.",
]

ACCEPTES = [
    "Definition x := 0.",
    "(* Axiom x : False. (* Admitted. *) *) Definition x := 0.",
    "Definition s := \"Axiom x : False. Admitted.\".",
    "Section S. Context (x : nat). Variable y : nat. Hypothesis H : x = y. End S.",
    "#[local] Existing Instance foo.", "Declare Scope s.", "Set Primitive Projections.",
    "Section WithParameters. End WithParameters.",
    "Inductive op := Load | Back | Undo.", "Definition f (x : op) := match x with Load => 0 | _ => 1 end.",
    "Generalizable Variables A B.", "Generalizable All Variables.", "Generalizable No Variables.",
    "Set Warnings \"-notation-overridden,+vernacular\".", "Unset Definitional UIP.",
    "Inductive op := Load | Reset | Undo.", "Section S. Fail End T. Context (x : nat). End S.",
    "Definition IncludeAll := 0.", "Definition x := MyInclude.", "Inductive t := IncludeA | A_Include.",
    "(* Include Typ. Module M := E <+ Typ. *) Definition x := 0.", "Definition s := \"Include Typ. <+\".",
    "Module IncludeM. End IncludeM.",
]


def run(script, args):
    return subprocess.run([sys.executable, os.path.join(HERE, script), *args], capture_output=True).returncode


def main():
    bad = []
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Cas.v")
        for want, cases in ((1, REFUSES), (0, ACCEPTES)):
            for code in cases:
                with open(path, "w", encoding="utf-8") as h:
                    h.write(code + "\n")
                for script, args in (("check-rocq.py", ["sources", path]), ("check-axioms.py", [path])):
                    if run(script, args) != want:
                        bad.append("%s : %s %r" % (script, "laisse passer" if want else "refuse à tort", code))
    for b in bad:
        print("ECHEC", b)
    if not bad:
        print("contrôles : %d cas fautifs refusés, %d cas sains acceptés" % (len(REFUSES), len(ACCEPTES)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
