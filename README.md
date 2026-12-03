# Mathoverflow178616

Lean 4 disproof of [MathOverflow question 178616](https://mathoverflow.net/questions/178616) (posed by Dunham, August 15, 2014; edited April 22, 2015) and characterization of positive and negative regimes for the projective partial-fraction residue problem with prescribed negative real parts, with a companion AMS LaTeX paper in [`paper/mathoverflow_178616.pdf`](paper/mathoverflow_178616.pdf).

## Main Results

For $p \ge 1$, $0 \le 2m \le p$, and an admissible left-half-plane tuple $s \in \mathbb{C}^p$ with $m$ leading complex-conjugate pairs and $p - 2m$ negative real entries having pairwise distinct real parts across blocks, set $K_i(s) = s_i \prod_{j \neq i} (s_j^2 - s_i^2)$, $c_i(s) = K_i(s)^{-1}$, and $Q_{s, t}(X) = \sum_{i = 0}^{p - 1} c_i(s) t_i \prod_{j \neq i} (X + t_j^2)$. All definitions and theorems live in `Mathoverflow178616.lean` (`namespace Mathoverflow178616`):

- `partial_fraction_identity`, `substitutedNumerator_eq_C_iff`, `exists_complex_ratio_iff_exists_real_ratio`, `ratio_pos_of_two_mul_lt` (together with `Admissible.sq_injective`, `Admissible.inverseCoefficient_ne_zero`, and `Admissible.inverseCoefficient_conjIdx`): partial-fraction expansion $1 / \prod_i (x + s_i^2) = \sum_i c_i(s) s_i / (x + s_i^2)$, equivalence of $Q_{s, t}(X) = c$ with real projective coincidence $K_i(s) = \sigma K_i(t)$ ($\sigma = c^{-1} \in \mathbb{R} \setminus \{0\}$), and automatic positivity $\sigma > 0$ when $2m < p$.
- `projective_injective_of_le_one`, `projective_injective_of_four_mul_lt`, `injective_of_four_mul_le`: fixed-real-part projective injectivity for $m \le 1$ and for $p > 4m$, and unscaled injectivity ($\sigma = 1$) for $p \ge 4m$.
- `limiting_equilibrium_no_off_diagonal_two`, `prescribed_real_parts_counterexample_six_three`, `not_mathoverflow_178616`: absence of off-diagonal $m = 2$ imaginary-axis limiting equilibria, construction of one-parameter counterexample families at $(p, m) = (6, 3)$ for every triple of distinct negative real parts $(a_0, a_1, a_2)$ bifurcating from $(1, (\sqrt{6} \pm 1)/\sqrt{19}, (\sqrt{6} \mp 1)/\sqrt{19})$ with $\sigma(\varepsilon) \to 1$, and disproof of MathOverflow 178616.
- `full_ratio_spectrum_six_three`, `full_constant_numerator_spectrum_six_three`: realization of every $\sigma \in (0, 1) \cup (1, \infty)$ as a projective ratio and every $c \in (0, 1) \cup (1, \infty)$ as a constant substituted numerator $Q_{s, t}(X) = c$ for distinct shared-real-part admissible pairs at $(p, m) = (6, 3)$.
- `counterexample_all_even_ge_three`: projective non-injectivity at $(p, m) = (2m, m)$ for every $m \ge 3$, realizing both $0 < \sigma < 1$ and $\sigma > 1$.

## Repository Layout

- `Mathoverflow178616.lean` — complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only challenge module, solution entry point, and `comparator` configuration for all sixteen exported theorems.
- `formalization.yaml` — project metadata and alignment between `paper/mathoverflow_178616.tex` and `Mathoverflow178616.lean`.
- `paper/mathoverflow_178616.tex`, `paper/mathoverflow_178616.pdf` — companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
