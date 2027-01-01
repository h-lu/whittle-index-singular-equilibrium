# Attraction and optimality gaps for Whittle’s index policy at a singular equilibrium

[![Official Lean CI: 10 principal targets passed](https://img.shields.io/badge/Lean_CI-10%2F10_passed-brightgreen)](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52328888301) [![Official Lean CI: 101 supporting obligations passed](https://img.shields.io/badge/Support_CI-101%2F101_passed-brightgreen)](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52329394164)

**Formalization scope:** 10 principal targets and 101 supporting obligations passed official verification in separate runs; see the exact goal-to-proof table. [official run 1](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52328888301) · [official run 2](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52329394164).

**Haibo Lu · Shanghai Institute of Technology**

 

[Read the paper (PDF, 37 pages)](paper.pdf) · [LaTeX source](src/paper.tex) · [Exact reproducibility materials](evidence/README.md)

**Published preprint:** [Zenodo DOI 10.5281/zenodo.25700180](https://doi.org/10.5281/zenodo.25700180) · [Hexagon 2612.09713v1](https://hexagonmath.org/2612.09713v1).

## Research question and motivation

Whittle's index policy is a widely used method of allocating a limited number of actions among many restless bandits. At each discrete time, exactly $K$ of $N$ identical finite-state arms must be activated. The policy ranks the states by their Whittle indices and acts on the highest-ranked arms.

At a *singular equilibrium*, the stationary mass of the states above an index cut is exactly the available activation fraction $q=K/N$. Random fluctuations can therefore create shortages and surpluses on either side of the cut. How fast does the finite-population loss disappear, and how much reward could an optimal feasible policy recover?

Gast, Gaujal and Yan conjectured an inverse-square-root rate at singular attracting equilibria ([2020 preprint](https://arxiv.org/abs/2012.09064v1), [Queueing Systems 2023](https://doi.org/10.1007/s11134-023-09875-x); references [3] and [4] in the paper). This work distinguishes uniform attraction from convergence of every individual deterministic trajectory, and characterizes the losses at their natural stationary fluctuation scales.

## Main results

Let $L_N^{\mathrm W}$ denote the per-arm loss of Whittle's index policy relative to the average-activity relaxation, $L_N^{\ast}$ that of the optimal hard-budget policy, and $G_N=L_N^{\mathrm W}-L_N^{\ast}$ the attainable improvement.

### 1. Uniform attraction gives the conjectured rate (Theorem 2.4)

Under uniform attraction at a reference $q$, at the implemented fraction $\alpha=K/N$,

$$
0\le G_N(\alpha)\le L_N^{\mathrm W}(\alpha)
\le C\bigl(N^{-1/2}+|\alpha-q|\bigr).
$$

At the exact quota $\alpha=q$, the loss is $O(N^{-1/2})$. At a regular equilibrium or a cut with equal adjacent indices, the bound improves to $Ce^{-cN}$. The proof also establishes a uniform Gaussian concentration bound for stationary population proportions.

### 2. Pointwise attraction alone is insufficient (Theorem 3.1)

There exists an indexable four-state arm with strictly positive rational transition probabilities and distinct indices. At $q=7/48$, every deterministic orbit converges to a singular but Lyapunov-unstable fixed point. For integers $N$ divisible by 48,

$$
L_N^{\mathrm W}=\Theta(1/\log N),\qquad
L_N^{\ast}=\Theta(N^{-1/2}),\qquad
G_N=\Theta(1/\log N).
$$

Thus a globally attracting fluid limit need not imply a fast stationary convergence rate or near-optimality of Whittle's index policy relative to feasible alternatives.

### 3. Leading constants and second-order terms (Theorems 4.1, 5.1, 7.1)

At a singular cut between distinct indices, consider the critical quota window

$$
\alpha_N=q+\frac{\beta_N}{\sqrt N},\qquad |\beta_N|\le b.
$$

Under uniform attraction, the stationary fluctuation law of Whittle's policy converges to the invariant law of a piecewise affine Gaussian recursion. Under strict single-arm optimality, a Gaussian average-cost control problem determines the corresponding leading coefficient for the hard-budget optimum, without requiring attraction under Whittle's policy.

Under the respective additional assumptions on the noise in budget-relevant directions, the two losses have expansions

$$
L_N^i(\alpha_N)
=t\bigl[J_i(\beta_N)-k_\nu(\beta_N)\bigr]
+t^2 S_i(\beta_N)+O(t^{2+\delta_i}),
\qquad t=N^{-1/2},\quad i\in\{\mathrm W,\ast\}.
$$

The functions and assumptions are given in Sections 4, 5 and 7. Integer quota rounding is retained in the actual value of $\beta_N$.

### 4. A strict second-order improvement (Theorem 8.1)

A separate four-state passive-set-indexable example exhibits a genuine variance-driven gain of order $N^{-1}$, even though both policies' losses to the relaxation have order $N^{-1/2}$.

| Example at a singular quota | Whittle loss | Optimal loss | Attainable gain |
| --- | --- | --- | --- |
| Two-state reset | $N^{-1/2}$ | $N^{-1/2}$ | $0$ |
| Three-state example | $N^{-1/2}$ | $N^{-1/2}$ | $N^{-1/2}$ |
| Variance reduction | $N^{-1/2}$ | $N^{-1/2}$ | $N^{-1}$ |
| Unstable cut | $(\log N)^{-1}$ | $N^{-1/2}$ | $(\log N)^{-1}$ |

The table summarizes the two-sided orders proved for the specified examples (Table 1 of the paper). The variance example uses passive-set indexability; the hypotheses of each result are stated separately in the paper.

## Proof roadmap

1. Establish the reward and a uniform contraction over a common finite block of deterministic fluid iterations.
2. Convert that contraction into stationary concentration under random population fluctuations.
3. Construct a singular unstable cut where small random errors can generate excursions of fixed size in logarithmic time, despite convergence of each deterministic trajectory.
4. Derive the limiting Gaussian recursions and average-cost controls; round the controls to feasible integer policies.
5. Identify when variance distinguishes policies at the next order.

## Reproducibility

The [paper](paper.pdf) contains the mathematical proofs, while the accompanying finite arithmetic checker reproduces the exact rational examples and figure data.

```sh
sha256sum -c SHA256SUMS
python3 -B evidence/check.py
sh build.sh          # optional: compile the LaTeX manuscript with pdfLaTeX
```

The checker uses the Python standard library. The optional build requires a TeX installation with the packages declared in [src/paper.tex](src/paper.tex). The published PDF is the checked 37-page final manuscript.

## Lean formalization

[Lean source and verification guide](formalization/README.md) · [Exact goal-to-proof table](formalization/verification/verification.tsv) · [Official CI workflow](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/workflows/lean.yml)

The Lean development proves **all 10 frozen research targets and all 101 supporting obligations** for the 37-page paper. This includes the full finite-population models with exact integer budgets, not a simulation or an asymptotic surrogate. The four-state logarithmic counterexample retains the quota $q=7/48$ and population sizes divisible by 48. The theorems preserve their original assumptions on attraction, indexability, noise, and initial distributions.

Local verification: a separate semantic review accepted the frozen statements; Lean accepted all 111 goals using only the three standard axioms. A separate source rebuild compiled 653 modules and reproduced 3,265 build products byte for byte. All 39 full export streams passed LeanChecker, Con-Ron and NanoDa. These are local results, not certification by Palomar. The ten principal results passed the pinned official comparator in [run 52328888301](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52328888301) (commit `7915765`). All 101 frozen supporting propositions also passed official verification in [run 52329394164](https://github.com/h-lu/whittle-index-singular-equilibrium/actions/runs/52329394164) (41 comparison groups, commit `1c4ae8a`). The [complete coverage map](formalization/verification/support-ci-coverage.tsv) records each original proposition and proof. All 51 mechanical reports were checked against the exact source and configuration, with Con-Ron and NanoDa both accepting every group. The unmodified full conjunction remains locally verified. These CI results are not Palomar registry acceptance.

The original Lean code is licensed under Apache-2.0; the manuscript and its original scholarly figures remain CC BY 4.0. See [original paper notice](PAPER-LICENSE), [license scope](LICENSE-SCOPE.md) and [third-party notices](formalization/NOTICE).

## Attribution and license

Copyright © 2026 Haibo Lu. The manuscript, its LaTeX source, and original scholarly figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Reproducibility scripts and numerical records are provided alongside the work to support verification; third-party licenses remain unaffected. The paper includes the author's AI-use disclosure.
