# Proof and Lean 4 Formalization of Conjecture 4.1(3) of Goswami, Jha, Kim, and Osburn

This repository contains a proof manuscript and a Lean 4 + Mathlib4 formalization of **Conjecture 4.1(3)** of Goswami, Jha, Kim, and Osburn (*Math. Z.* **304** (2023), Paper No. 57; [arXiv:2204.02628](https://arxiv.org/abs/2204.02628)):

> **Theorem 1.** For every integer $k \ge 1$, all coefficients of the formal power series
> $$G_k\!\left(\frac{1}{1+q}\right) \qquad\text{and}\qquad G_k\!\left(\frac{1-q}{1+q}\right)$$
> are strictly positive.

## Repository Contents

- `goswamijhakimosburnconj413.pdf` — Proof manuscript.
- `Conjecture413.lean` — Root Lean 4 entry module.
- `Conjecture413/` — Formalization modules (in dependency order):
  - `Basic.lean` — Core sequence definitions and exact values for $n = 0, 1$.
  - `FourierBounds.lean` — Uniform bounds on the Fourier sums $S_n(k)$ and ratios $S_j(k)/S_n(k)$.
  - `Stirling.lean` — Log-concavity and ratio bound for unsigned Stirling numbers of the first kind (Lemma 2) and their exponential generating function.
  - `GrowthBound.lean` — Uniform sandwich bounds and growth inequality $B_m / B_{m-1} > m(m-1)/2$ (Lemma 3).
  - `FormalPowerSeries.lean` — Formal power series substitutions $t = \ln(1+q)$ and $t = \ln\frac{1+q}{1-q}$.
  - `Main.lean` — Section 3 proofs and final theorems (`Conjecture413.theorem_1_taylor` and `Conjecture413.theorem_1`).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Lean 4 (`v4.37.1`) and Mathlib (`v4.37.1`) build configuration.

## Verification

This project builds with **Lean 4 `v4.37.1`** and **Mathlib `v4.37.1`**.

```bash
lake exe cache get
lake build
```

Both main theorems compile with **0 `sorry`s** and depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```lean
import Conjecture413.Main
#print axioms Conjecture413.theorem_1
#print axioms Conjecture413.theorem_1_taylor
```

### Formalization Scope

- `Conjecture413.theorem_1_taylor` is proved unconditionally for the formal Taylor series $G_k(e^{-t}) = \sum_{n=0}^{\infty} \frac{B_n}{n!} t^n$ under both substitutions $t = \ln(1+q)$ and $t = \ln\frac{1+q}{1-q}$.
- `Conjecture413.theorem_1` deduces strict positivity directly for `Gk_subst k q_inv_one_add` and `Gk_subst k q_one_sub_div_one_add`, taking the cited Mellin-transform Taylor expansion from Goswami, Jha, Kim, and Osburn [2, Section 2, Eqs. (2.4), (2.5), (2.20)] as an explicit hypothesis (`hGJKO`).

## AI Assistance Disclosure

AI tools were used to assist in developing the proof, preparing the manuscript, and writing the Lean 4 formalization. All formalized lemmas and theorems have been independently verified by the Lean 4 kernel with no `sorry`s and no custom axioms.

## References

1. S. Ahlgren, B. Kim, and J. Lovejoy, *Dissections of strange $q$-series*, Ann. Comb. **23** (2019), no. 3–4, 427–442, [arXiv:1812.02922](https://arxiv.org/abs/1812.02922).
2. A. Goswami, A. K. Jha, B. Kim, and R. Osburn, *Asymptotics and sign patterns for coefficients in expansions of Habiro elements*, Math. Z. **304** (2023), no. 4, Paper No. 57, [arXiv:2204.02628](https://arxiv.org/abs/2204.02628).
