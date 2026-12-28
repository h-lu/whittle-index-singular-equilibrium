# Lean formalization of the Whittle singular-equilibrium paper

This development formalizes the 37-page preprint by Haibo Lu (Shanghai Institute of Technology), [Zenodo](https://doi.org/10.5281/zenodo.25700180) / [Hexagon](https://hexagonmath.org/2612.09713v1), with source revision `5f54c98f69d21a9e8963306265e0e30af2c55c02`. The paper PDF is unchanged.

## Contents and status

- 10 research targets: Theorems 2.4, 3.1, 4.1, 5.1, 6.3, 7.1 and 8.1; Propositions 6.1 and 6.2; the two-state reset example.
- 101 supporting obligations, all locally proved. The full conjunction is `Whittle.Proofs.allSupport` in `Solutions/SupportAll.lean`, alongside the conjunction of ten research statements.
- [Definitions and paper correspondence](correspondence.tsv), [quantifier mapping](quantifiers.tsv), [support obligations](obligations.tsv), [exact verified roots and proof entry points](verification/verification.tsv).
- The local statement semantic review passed. The accepted solution roots depend only on `propext`, `Classical.choice` and `Quot.sound`. 653 original modules compiled in an independent fresh build and all 3,265 build products were identical. The 39 retained full export streams passed LeanChecker, Con-Ron verified mode and NanoDa; the replay evidence includes individual root and stream matches. For five root closures the current dependency values are covered across multiple accepted streams following a verified helper renaming, while the complete current source was independently rebuilt. Original large export files (approximately 15.9 GB) are not stored in GitHub; [stream manifest](verification/replays.tsv), [coverage audit](verification/coverage.log), [root inventory](verification/closure/roots.tsv), and [replay logs](verification/records/) record local results.
- The public release changes only attribution comments in the 653 verified source modules. The frozen mathematical syntax and proof bodies are unchanged; the original verified support conjunction is unchanged. The official protected comparator passed all ten principal targets in [run 52328888301](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52328888301) (commit `7915765`). The 101 original supporting propositions are covered exactly once, in order, by [41 independently checked comparison groups](verification/support-ci-coverage.tsv) within the official input limits. All 41 groups passed the official protected comparator in [run 52329394164](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52329394164) (commit `1c4ae8a`); both independent kernels accepted all 51 comparison groups across the two runs. This is not Palomar registration.

## Reproduce

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The pinned toolchain and dependency manifest are included.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Solutions/SupportAll.lean
```

Only the comparison modules under `Challenges/` use deliberate `sorry` placeholders for target matching; no such placeholders are used by the solution proofs. `Config/` contains independent comparison configurations for the ten exact research targets and all 41 supporting-proposition groups. The unchanged original full conjunction is also checked locally. Both official workflows invoke the pinned Palomar submission pipeline: [principal targets](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/workflows/lean.yml) and [supporting obligations](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/workflows/lean-support.yml).

Original Lean code: Apache-2.0. See [NOTICE](NOTICE) and [licenses/](licenses/) for sources and third-party terms.
