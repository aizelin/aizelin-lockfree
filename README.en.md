# aizelin-lockfree

[Français](README.md) · **English**

Aizelin project 10: lock-free algorithms proved in Rocq. Scoping: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status
- `spec/Treiber.v`: Treiber stack in a sequentially consistent interleaving model (atomic steps: head load, node allocation, node read, CAS), axiom-free. Proved: invariant (memory reads as the abstract stack), `lin_legal` and `history_legal` (the sequence of linearization points is a legal run of the sequential stack, with the returned results), `protocol` (per thread: call, linearization point of the same operation, return of the same result), `nodes_write_once` and `head_changes_only_at_lin` (obligations to carry over to weak memory).
- `spec/TestTreiber.v`: computed runs and exhaustive exploration of bounded interleavings (`vm_compute`): 3 threads (push, push, pop) up to 14 steps, 2 threads with two operations each up to 18 steps.

## Building
`bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`); documentation: `python3 scripts/check-docs.py`.

## Limits
Sequential consistency only: the step to the C11 memory model is not done (see [docs/cadrage.en.md](docs/cadrage.en.md#bridge-to-c11)). Nodes are never freed or reused (no memory reclamation, no ABA); one node is allocated per push attempt. Progress (lock-freedom) is not proved. No executable code: the model is a specification.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
