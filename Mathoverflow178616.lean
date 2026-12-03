module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Projective Non-Injectivity and Ratio Spectrum of Partial-Fraction Residue Maps

On MathOverflow (`https://mathoverflow.net/questions/178616`, asked August 15, 2014; edited
April 22, 2015), `Dunham` considers, for integers `p >= 1` and `0 <= 2m <= p`, a tuple
`s = (s_0, ..., s_{p - 1})` of complex numbers in the open left half-plane whose first `2m`
entries form `m` complex-conjugate pairs (positive imaginary part first) and whose remaining
`p - 2m` entries are negative real numbers, with pairwise distinct real parts across the `m`
conjugate pairs and the `p - 2m` real entries. Writing the partial-fraction expansion

`1 / prod_i (x + s_i^2) = sum_i c_i(s) s_i / (x + s_i^2)`,

where `c_i(s)^{-1} = s_i * prod_{j != i} (s_j^2 - s_i^2)`, and choosing a second admissible tuple
`t != s` with `(s_i).re = (t_i).re` for all `i`, the question asks whether the substituted
numerator polynomial `Q_{s, t}(X) = sum_i c_i(s) t_i prod_{j != i} (X + t_j^2)` can be constant,
or equivalently whether there can exist a nonzero real constant `sigma` such that
`c_i(s)^{-1} = sigma * c_i(t)^{-1}` for every `i`.

We resolve `Dunham`'s question in the negative and establish the surrounding positive and negative
structure of the partial-fraction inverse-coefficient map:

1. **Pole separation, partial-fraction equivalence, and reality/positivity of `sigma`**
   (`partial_fraction_identity`, `substitutedNumerator_eq_C_iff`,
   `exists_complex_ratio_iff_exists_real_ratio`, `ratio_pos_of_two_mul_lt`): for any admissible
   tuple `s`, the poles `-s_i^2` are pairwise distinct, `inverseCoefficient s i != 0`, and the
   partial-fraction decomposition holds; constancy of `Q_{s, t}` is equivalent to projective
   proportionality of inverse coefficients over `C` and over `R \ {0}` (giving constant
   `Q_{s, t} = C(sigma^{-1})`),
   and any ratio `sigma` is automatically strictly positive whenever `2m < p`.
2. **Low-rank projective injectivity (`m <= 1`)** (`projective_injective_of_le_one`): for all
   `m <= 1` and all `p >= 1` with `2m <= p`, projective injectivity holds (via first and third
   Lagrange odd-moment cancellation).
3. **Real-pole-dominated projective injectivity (`p > 4m`, and `p >= 4m` for `sigma = 1`)**
   (`projective_injective_of_four_mul_lt`, `injective_of_four_mul_le`): whenever `p > 4m`
   (or `p >= 4m` at `sigma = 1`), projective injectivity holds for every `m >= 0`.
4. **Universal prescribed-real-parts counterexample family at `(p, m) = (6, 3)` and disproof**
   (`limiting_equilibrium_no_off_diagonal_two`, `prescribed_real_parts_counterexample_six_three`,
   `not_mathoverflow_178616`): while the `m = 2` imaginary-axis
   logarithmic-potential limiting system admits no off-diagonal solution, for every triple of
   pairwise distinct negative reals `a_0, a_1, a_2 < 0` and all sufficiently small `eps > 0`,
   there exist distinct admissible tuples `s_eps, t_eps : Fin 6 -> C` with pair real parts
   `(a_0, a_1, a_2)` and positive real ratios `sigma_eps -> 1` such that
   `inverseCoefficient s_eps i = sigma_eps * inverseCoefficient t_eps i` for all `i`, with
   `eps * Im(s_eps)` and `eps * Im(t_eps)` converging to the closed-form equilibrium
   `(1, (sqrt 6 + 1) / sqrt 19, (sqrt 6 - 1) / sqrt 19)` and its `(1 2)`-transposition (whose
   normalized `6 x 6` Jacobian has exact determinant `7594065312 / 3125 != 0`).
5. **Complete positive non-unit ratio spectrum at `(p, m) = (6, 3)`**
   (`full_ratio_spectrum_six_three`, `full_constant_numerator_spectrum_six_three`): every
   `sigma > 0` with `sigma != 1` arises as the projective ratio of a distinct admissible pair
   `s, t : Fin 6 -> C` with shared real parts (via a closed-form `sqrt 15` dual-pair degeneration
   and a polynomial syzygy eliminating the one-dimensional cokernel), and hence every positive
   real constant `c != 1` is attained as a constant substituted numerator `Q_{s, t} = C(c)`.
6. **Projective non-injectivity for all `m >= 3` at `p = 2m`**
   (`counterexample_all_even_ge_three`): by a trigonometric cone-at-infinity implicit-function
   induction propagating transversal counterexamples from `(2m, m)` to `(2m + 2, m + 1)`,
   projective injectivity fails for every `(2m, m)` with `m >= 3`, with witnesses achieving both
   `0 < sigma < 1` and `sigma > 1`.
-/

@[expose] public section

open scoped BigOperators Polynomial Topology

namespace Mathoverflow178616

/-! ### Core definitions and basic properties of admissible tuples -/

/-- The real-part block index of entry `i` in a configuration with `m` conjugate pairs. -/
def realPartBlock (m i : ℕ) : ℕ :=
  if i < 2 * m then i / 2 else i - m

/-- Admissibility of a tuple `s : Fin p -> C` with `m` leading complex-conjugate pairs and `p - 2m`
trailing negative real entries, all blocks having pairwise distinct negative real parts. -/
def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartBlock m i.val = realPartBlock m j.val) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    0 < (s i).im ∧ s j = star (s i))

/-- The reciprocal `c_i(s)^{-1} = s_i * prod_{j != i} (s_j^2 - s_i^2)` of the coefficient
multiplying `s_i / (x + s_i^2)` in the partial-fraction expansion of `1 / prod_i (x + s_i^2)`. -/
noncomputable def inverseCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)

/-- The coefficient `c_i(s) = (inverseCoefficient s i)^{-1}` in `Dunham`'s partial-fraction
expansion `1 / prod_i (x + s_i^2) = sum_i c_i(s) s_i / (x + s_i^2)`. -/
noncomputable def pfCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  (inverseCoefficient s i)⁻¹

/-- `Dunham`'s substituted numerator polynomial
`Q_{s, t}(X) = sum_i c_i(s) t_i prod_{j != i} (X + t_j^2)` obtained by collecting
`sum_i c_i(s) t_i / (X + t_i^2)` over the common denominator `prod_i (X + t_i^2)`. -/
noncomputable def substitutedNumerator {p : ℕ} (s t : Fin p → ℂ) : ℂ[X] :=
  ∑ i : Fin p, Polynomial.C (pfCoefficient s i * t i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2))

/-- Build a purely complex-pair tuple `Fin (2 * m) -> C` from pair real parts `a : Fin m -> R` and
pair imaginary parts `b : Fin m -> R`, setting entry `2l` to `a_l + I * b_l` and entry `2l + 1` to
`a_l - I * b_l`. -/
def mkPairs {m : ℕ} (a b : Fin m → ℝ) (i : Fin (2 * m)) : ℂ :=
  let l : Fin m := ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
  if i.val % 2 = 0 then ⟨a l, b l⟩ else ⟨a l, -b l⟩

private lemma realPartBlock_eq_iff (m i j : ℕ) :
    realPartBlock m i = realPartBlock m j ↔
      i = j ∨ (i < 2 * m ∧ j < 2 * m ∧ i / 2 = j / 2) := by
  unfold realPartBlock
  split_ifs with hi hj hj <;> omega

private lemma mkPairs_even {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val, by omega⟩ = ⟨a l, b l⟩ := by
  have hdiv : 2 * l.val / 2 = l.val := by omega
  have hmod : 2 * l.val % 2 = 0 := by omega
  simp [mkPairs, hdiv, hmod]

private lemma mkPairs_odd {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val + 1, by omega⟩ = ⟨a l, -b l⟩ := by
  have hdiv : (2 * l.val + 1) / 2 = l.val := by omega
  have hmod : (2 * l.val + 1) % 2 = 1 := by omega
  simp [mkPairs, hdiv, hmod]

private lemma mkPairs_re {m : ℕ} (a b : Fin m → ℝ) (i : Fin (2 * m)) :
    (mkPairs a b i).re = a ⟨i.val / 2, by omega⟩ := by
  unfold mkPairs
  split_ifs <;> rfl

private lemma mkPairs_odd_eq_star {m : ℕ} (a b : Fin m → ℝ) (l : Fin m) :
    mkPairs a b ⟨2 * l.val + 1, by omega⟩ = star (mkPairs a b ⟨2 * l.val, by omega⟩) := by
  rw [mkPairs_odd, mkPairs_even]
  apply Complex.ext <;> simp

private lemma admissible_mkPairs {m : ℕ} {a b : Fin m → ℝ}
    (ha_neg : ∀ l, a l < 0) (ha_inj : Function.Injective a) (hb_pos : ∀ l, 0 < b l) :
    Admissible m (mkPairs a b) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i hi => by omega, fun i j hi hmod hj => ?_⟩
  · rw [mkPairs_re]
    exact ha_neg _
  · rw [mkPairs_re, mkPairs_re]
    have hi : i.val < 2 * m := i.isLt
    have hj : j.val < 2 * m := j.isLt
    simp only [realPartBlock, hi, hj, ↓reduceIte]
    exact ⟨fun h => congrArg Fin.val (ha_inj h), fun h => congrArg a (Fin.ext h)⟩
  · have hdiv : j.val / 2 = i.val / 2 := by omega
    have hjmod : j.val % 2 = 1 := by omega
    refine ⟨?_, ?_⟩
    · simp [mkPairs, hmod, hb_pos]
    · apply Complex.ext <;> simp [mkPairs, hmod, hjmod, hdiv]

private lemma mkPairs_ne_of_ne {m : ℕ} {a b b' : Fin m → ℝ} {l : Fin m} (h : b l ≠ b' l) :
    mkPairs a b ≠ mkPairs a b' := by
  intro heq
  have h1 := congrArg (fun f => (f ⟨2 * l.val, by omega⟩).im) heq
  simp only [mkPairs_even] at h1
  exact h h1

/-- The conjugate-symmetry partner of an index `i : Fin p` in an `m`-pair configuration. -/
def conjIdx {p : ℕ} (m : ℕ) (hm : 2 * m ≤ p) (i : Fin p) : Fin p :=
  if h : i.val < 2 * m then
    if he : i.val % 2 = 0 then
      ⟨i.val + 1,
        Nat.lt_of_lt_of_le
          (Eq.subst (motive := fun k => k + 1 < 2 * m)
            ((Nat.add_zero (2 * (i.val / 2))).symm.trans
              (Eq.subst (motive := fun r => 2 * (i.val / 2) + r = i.val) he
                (Nat.div_add_mod i.val 2)))
            (Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left Nat.one_lt_two (2 * (i.val / 2)))
              (Eq.subst (motive := fun k => k ≤ 2 * m) (Nat.mul_succ 2 (i.val / 2))
                (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul h))))))
          hm⟩
    else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
  else i

private lemma conjIdx_involutive {p : ℕ} (m : ℕ) (hm : 2 * m ≤ p) :
    Function.Involutive (conjIdx (p := p) m hm) := by
  intro i
  apply Fin.ext
  unfold conjIdx
  by_cases hi : i.val < 2 * m
  · by_cases he : i.val % 2 = 0
    · have h1 : i.val + 1 < 2 * m := by omega
      have h2 : (i.val + 1) % 2 ≠ 0 := by omega
      simp [hi, he, h1, h2]
    · have h1 : i.val - 1 < 2 * m := by omega
      have h2 : (i.val - 1) % 2 = 0 := by omega
      simp [hi, he, h1, h2]
      omega
  · simp [hi]

private lemma Admissible.apply_conjIdx {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    s (conjIdx m hm i) = star (s i) := by
  rcases hs with ⟨_, _, hreal, hpair⟩
  unfold conjIdx
  by_cases hi : i.val < 2 * m
  · by_cases he : i.val % 2 = 0
    · simp only [hi, he, ↓reduceDIte]
      exact (hpair i ⟨i.val + 1, by omega⟩ hi he rfl).2
    · simp only [hi, he, ↓reduceDIte]
      let i0 : Fin p := ⟨i.val - 1, by omega⟩
      have hi0_lt : i0.val < 2 * m := by dsimp [i0]; omega
      have hi0_ev : i0.val % 2 = 0 := by dsimp [i0]; omega
      have h0 := (hpair i0 i hi0_lt hi0_ev (by dsimp [i0]; omega)).2
      rw [h0, star_star]
  · simp only [hi, ↓reduceDIte]
    apply Complex.ext
    · simp
    · simp [hreal i (by omega)]

private lemma Admissible.im_pos_of_even {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) (he : i.val % 2 = 0) :
    0 < (s i).im :=
  (hs.2.2.2 i ⟨i.val + 1, by omega⟩ hi he rfl).1

private lemma Admissible.im_neg_of_odd {p m : ℕ} (_hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) (ho : i.val % 2 = 1) :
    (s i).im < 0 := by
  let i0 : Fin p := ⟨i.val - 1, by omega⟩
  have h := hs.2.2.2 i0 i (by dsimp [i0]; omega) (by dsimp [i0]; omega) (by dsimp [i0]; omega)
  have him : (s i).im = -(s i0).im := by rw [h.2]; simp
  linarith [h.1]

private lemma Admissible.im_ne_zero_of_lt {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {i : Fin p} (hi : i.val < 2 * m) :
    (s i).im ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
  · exact ne_of_gt (hs.im_pos_of_even hm hi he)
  · exact ne_of_lt (hs.im_neg_of_odd hm hi ho)

private lemma Admissible.entry_ne_zero {p m} {s : Fin p → ℂ} (hs : Admissible m s) (i : Fin p) :
    s i ≠ 0 := by
  intro h
  have hre := hs.1 i
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma Admissible.injective {p m} (hm : 2 * m ≤ p) {s : Fin p → ℂ} (hs : Admissible m s) :
    Function.Injective s := by
  intro i j hij
  have hblk := (hs.2.1 i j).mp (congrArg Complex.re hij)
  rcases (realPartBlock_eq_iff m i.val j.val).mp hblk with heq | ⟨hi, hj, hdiv⟩
  · exact Fin.ext heq
  · by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have him := congrArg Complex.im hij
    rcases Nat.mod_two_eq_zero_or_one i.val with hei | hoi
    · have hoj : j.val % 2 = 1 := by omega
      linarith [hs.im_pos_of_even hm hi hei, hs.im_neg_of_odd hm hj hoj]
    · have hej : j.val % 2 = 0 := by omega
      linarith [hs.im_neg_of_odd hm hi hoi, hs.im_pos_of_even hm hj hej]

/-- For an admissible tuple `s`, the squared entries `s_i^2` are pairwise distinct. -/
theorem Admissible.sq_injective {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) :
    Function.Injective (fun i : Fin p => s i ^ 2) := by
  intro i j hij
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h | h
  · exact hs.injective hm h
  · exfalso
    have hre : (s i).re = -(s j).re := by rw [h, Complex.neg_re]
    linarith [hs.1 i, hs.1 j]

/-- Every inverse partial-fraction coefficient of an admissible tuple is nonzero. -/
theorem Admissible.inverseCoefficient_ne_zero {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s i ≠ 0 := by
  refine mul_ne_zero (hs.entry_ne_zero i) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  exact sub_ne_zero.mpr fun heq => hne (hs.sq_injective hm heq)

/-- Conjugate equivariance of `inverseCoefficient` under the index involution `conjIdx`. -/
theorem Admissible.inverseCoefficient_conjIdx {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s (conjIdx m hm i) = star (inverseCoefficient s i) := by
  have hinv := conjIdx_involutive (p := p) m hm
  let e : Fin p ≃ Fin p := hinv.toPerm
  unfold inverseCoefficient
  rw [star_mul, mul_comm, ← hs.apply_conjIdx hm i, star_prod]
  refine congrArg (· * s (conjIdx m hm i)) (Finset.prod_bij (fun j _ => e j) ?_ ?_ ?_ ?_)
  · intro j hj
    have hne : e j ≠ i := fun h =>
      (Finset.ne_of_mem_erase hj) ((hinv j).symm.trans (congrArg e h))
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro k hk
    refine ⟨e k, ?_, hinv k⟩
    have hne : e k ≠ conjIdx m hm i := e.injective.ne (Finset.ne_of_mem_erase hk)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro j _
    change s j ^ 2 - s (conjIdx m hm i) ^ 2 = star (s (conjIdx m hm j) ^ 2 - s i ^ 2)
    simp [hs.apply_conjIdx hm]

/-- For `p = 2m`, proportionality of `inverseCoefficient` on all indices reduces to the `m` even
indices `2l` (`l < m`). -/
private lemma inverseCoefficient_eq_of_even {m : ℕ} {s t : Fin (2 * m) → ℂ} {σ : ℝ}
    (hs : Admissible m s) (ht : Admissible m t)
    (heven : ∀ l : Fin m, inverseCoefficient s ⟨2 * l.val, by omega⟩ =
      (σ : ℂ) * inverseCoefficient t ⟨2 * l.val, by omega⟩) :
    ∀ i : Fin (2 * m), inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  have hm : 2 * m ≤ 2 * m := le_rfl
  intro i
  let l : Fin m := ⟨i.val / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
  · have hi : i = ⟨2 * l.val, by omega⟩ := Fin.ext (by dsimp [l]; omega)
    rw [hi]
    exact heven l
  · let i0 : Fin (2 * m) := ⟨2 * l.val, by omega⟩
    have hi : i = conjIdx m hm i0 := by
      apply Fin.ext
      have h1 : i0.val < 2 * m := i0.isLt
      have h2 : i0.val % 2 = 0 := by dsimp [i0]; omega
      simp only [conjIdx, h1, h2, ↓reduceDIte]
      dsimp [i0, l]
      omega
    have hli0 : i0 = ⟨2 * l.val, by omega⟩ := rfl
    rw [hi, hs.inverseCoefficient_conjIdx hm, ht.inverseCoefficient_conjIdx hm, hli0, heven l]
    simp

/-! ### Section 1: Partial-fraction equivalence and automatic reality/positivity of `sigma` -/

/-- Lagrange interpolation identity for distinct nodes `u : Fin p -> C`: the polynomial
`sum_i (prod_{j != i} (X + u_j)) / (prod_{j != i} (u_j - u_i))` equals `1` when `p > 0`. -/
private lemma lagrange_numerator_eq_one {p} (hp : 0 < p) {u : Fin p → ℂ} (hu : u.Injective) :
    (∑ i : Fin p, Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))) = 1 := by
  let P : ℂ[X] := ∑ i : Fin p, Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))
  have heval : ∀ k : Fin p, P.eval (-u k) = 1 := by
    intro k
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have hprod : ∏ j ∈ Finset.univ.erase k, (-u k + u j) =
          ∏ j ∈ Finset.univ.erase k, (u j - u k) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hne : (∏ j ∈ Finset.univ.erase k, (u j - u k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hu h)
      rw [hprod, inv_mul_cancel₀ hne]
    · intro i _ hik
      have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have hz : (∏ j ∈ Finset.univ.erase i, (-u k + u j)) = 0 :=
        Finset.prod_eq_zero hk (by ring)
      rw [hz, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  by_contra hne
  have hQne : P - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_term : ∀ i : Fin p,
      (Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree < p := by
    intro i
    calc (Polynomial.C ((∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree
        ≤ (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (u j))).degree := by
          grw [Polynomial.degree_mul_le, Polynomial.degree_C_le, zero_add]
      _ ≤ ∑ j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Polynomial.degree_X_add_C]
      _ = ((p - 1 : ℕ) : WithBot ℕ) := by simp [Finset.card_erase_of_mem]
      _ < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.sub_lt hp Nat.one_pos)
  have hdegP : P.degree < p :=
    (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun i _ => hdeg_term i
  have hdeg1 : (1 : ℂ[X]).degree < p := by
    rw [Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr hp
  have hdegQ : (P - 1).natDegree < p := by
    have hd : (P - 1).degree < p := (Polynomial.degree_sub_le P 1).trans_lt (max_lt hdegP hdeg1)
    exact WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hQne).symm.trans_lt hd)
  let img : Finset ℂ := Finset.univ.image (fun k : Fin p => -u k)
  have hsub : img.val ⊆ (P - 1).roots := by
    rw [Multiset.subset_iff]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
    exact (Polynomial.mem_roots hQne).mpr (by simp [Polynomial.IsRoot, heval k])
  have hcard : p ≤ (P - 1).roots.card := by
    have hinj : Function.Injective (fun k : Fin p => -u k) := fun a b h => hu (neg_inj.mp h)
    calc p = img.card := by simp [img, Finset.card_image_of_injective _ hinj]
      _ ≤ (P - 1).roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
  exact not_lt_of_ge (hcard.trans (Polynomial.card_roots' (P - 1))) hdegQ

/-- **Theorem 1a (Partial-fraction decomposition)**: for every admissible `s : Fin p -> C` with
`p > 0` and `2m <= p`, `1 / prod_i (x + s_i^2) = sum_i c_i(s) s_i / (x + s_i^2)` on
`C \ {-s_i^2}`. -/
theorem partial_fraction_identity {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (x : ℂ) (hx : ∀ i, x + s i ^ 2 ≠ 0) :
    (∏ i : Fin p, (x + s i ^ 2))⁻¹ = ∑ i : Fin p, pfCoefficient s i * s i / (x + s i ^ 2) := by
  have hP := congrArg (Polynomial.eval x) (lagrange_numerator_eq_one hp (hs.sq_injective hm))
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hP
  have hprod_ne : (∏ i : Fin p, (x + s i ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hprod_ne, Finset.sum_mul]
  rw [← hP]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : (∏ j : Fin p, (x + s j ^ 2)) =
      (x + s i ^ 2) * ∏ j ∈ Finset.univ.erase i, (x + s j ^ 2) := by
    rw [Finset.mul_prod_erase Finset.univ (fun j => x + s j ^ 2) (Finset.mem_univ i)]
  have hsi : s i ≠ 0 := hs.entry_ne_zero i
  have hxi : x + s i ^ 2 ≠ 0 := hx i
  rw [hsplit]
  unfold pfCoefficient inverseCoefficient
  rw [mul_inv]
  field_simp [hsi, hxi]

/-- **Theorem 1b (Equivalence with constant substituted numerator)**: for admissible `s, t` and any
`c : C`, `Q_{s, t}(X) = C(c)` if and only if `c * inverseCoefficient s i = inverseCoefficient t i`
for all `i`; in particular `Q_{s, t} = C(sigma^{-1})` iff `inverseCoefficient s i = sigma *
inverseCoefficient t i` for every `i`. -/
theorem substitutedNumerator_eq_C_iff {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t) (c : ℂ) :
    substitutedNumerator s t = Polynomial.C c ↔
      ∀ i : Fin p, c * inverseCoefficient s i = inverseCoefficient t i := by
  have heval : ∀ i : Fin p, (substitutedNumerator s t).eval (-t i ^ 2) =
      pfCoefficient s i * inverseCoefficient t i := by
    intro i
    simp only [substitutedNumerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_eq_single i]
    · have hpr : ∏ j ∈ Finset.univ.erase i, (-t i ^ 2 + t j ^ 2) =
          ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hpr, mul_assoc]
      rfl
    · intro k _ hki
      have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hi (by ring), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  constructor
  · intro hQ i
    have hi := heval i
    rw [hQ, Polynomial.eval_C] at hi
    have hsne := hs.inverseCoefficient_ne_zero hm i
    unfold pfCoefficient at hi
    calc c * inverseCoefficient s i = inverseCoefficient s i * c := mul_comm _ _
      _ = inverseCoefficient s i * ((inverseCoefficient s i)⁻¹ * inverseCoefficient t i) := by
        rw [hi]
      _ = inverseCoefficient t i := by rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  · intro hrel
    have hcoeff : ∀ i : Fin p, pfCoefficient s i * t i =
        c * (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ := by
      intro i
      have hsne := hs.inverseCoefficient_ne_zero hm i
      have htne : (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (ht.sq_injective hm h)
      have hri := hrel i
      unfold inverseCoefficient at hri
      unfold pfCoefficient
      apply mul_left_cancel₀ hsne
      apply mul_right_cancel₀ htne
      calc inverseCoefficient s i * ((inverseCoefficient s i)⁻¹ * t i) *
            ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)
          = t i * ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
        _ = c * inverseCoefficient s i := hri.symm
        _ = inverseCoefficient s i *
            (c * (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹) *
            ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) := by
            have : (∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ *
                ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2) = 1 := inv_mul_cancel₀ htne
            calc c * inverseCoefficient s i
                = c * inverseCoefficient s i * 1 := (mul_one _).symm
              _ = c * inverseCoefficient s i *
                  ((∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹ *
                    ∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2)) := by rw [this]
              _ = _ := by ring
    unfold substitutedNumerator
    calc ∑ i : Fin p, Polynomial.C (pfCoefficient s i * t i) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2))
        = Polynomial.C c * ∑ i : Fin p,
            Polynomial.C ((∏ j ∈ Finset.univ.erase i, (t j ^ 2 - t i ^ 2))⁻¹) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcoeff i, map_mul, mul_assoc]
      _ = Polynomial.C c := by
          rw [lagrange_numerator_eq_one hp (ht.sq_injective hm), mul_one]

/-- **Theorem 1c (Automatic reality and nonvanishing of any complex ratio)**: for admissible `s, t`
with `p > 0` and `2m <= p`, the existence of a constant substituted numerator `Q_{s, t} = C(c)`,
the existence of `tau : C` with `inverseCoefficient s i = tau * inverseCoefficient t i`, and the
existence of a nonzero real `sigma : R` with `inverseCoefficient s i = sigma *
inverseCoefficient t i` are all equivalent. -/
theorem exists_complex_ratio_iff_exists_real_ratio {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t) :
    (∃ c : ℂ, substitutedNumerator s t = Polynomial.C c) ↔
      ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i : Fin p, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  let i0 : Fin p := ⟨0, hp⟩
  constructor
  · rintro ⟨c, hQ⟩
    have hrel := (substitutedNumerator_eq_C_iff hp hm hs ht c).mp hQ
    have hc_ne : c ≠ 0 := by
      intro hc
      have h0 := hrel i0
      rw [hc, zero_mul] at h0
      exact ht.inverseCoefficient_ne_zero hm i0 h0.symm
    have hconj : star c = c := by
      have h1 := congrArg star (hrel i0)
      rw [star_mul, mul_comm (star _), ← hs.inverseCoefficient_conjIdx hm,
        ← ht.inverseCoefficient_conjIdx hm, ← hrel (conjIdx m hm i0)] at h1
      exact mul_right_cancel₀ (hs.inverseCoefficient_ne_zero hm (conjIdx m hm i0)) h1
    have hcim : c.im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    let σ : ℝ := (c.re)⁻¹
    have hcre_ne : c.re ≠ 0 := fun hr => hc_ne (Complex.ext hr hcim)
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
    refine ⟨σ, inv_ne_zero hcre_ne, fun i => ?_⟩
    have hσc : (σ : ℂ) * c = 1 := by
      rw [hc_eq, ← Complex.ofReal_mul]
      simp [σ, inv_mul_cancel₀ hcre_ne]
    rw [← hrel i, ← mul_assoc, hσc, one_mul]
  · rintro ⟨σ, hσ, hrel⟩
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    refine ⟨((σ : ℂ))⁻¹, (substitutedNumerator_eq_C_iff hp hm hs ht _).mpr fun i => ?_⟩
    rw [hrel i, ← mul_assoc, inv_mul_cancel₀ hσc, one_mul]

/-- Pairwise conjugate product `prod_{i < 2m} (s_i^2 - r^2) = prod_{l < m} normSq(s_{2l}^2 - r^2)`
is a strictly positive real number for any admissible `s` and any real `r`. -/
private lemma prod_pairs_sub_real_sq_pos {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (r : ℝ) :
    ∃ x : ℝ, 0 < x ∧
      (∏ i : Fin (2 * m), (s ⟨i.val, by omega⟩ ^ 2 - (r : ℂ) ^ 2)) = (x : ℂ) := by
  let term : Fin m → ℝ := fun l =>
    Complex.normSq (s ⟨2 * l.val, by omega⟩ ^ 2 - (r : ℂ) ^ 2)
  refine ⟨∏ l : Fin m, term l, Finset.prod_pos fun l _ => ?_, ?_⟩
  · refine Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => ?_)
    have him := congrArg Complex.im h
    have hre_neg : (s ⟨2 * l.val, by omega⟩).re < 0 := hs.1 _
    have him_pos : 0 < (s ⟨2 * l.val, by omega⟩).im :=
      hs.im_pos_of_even hm (show 2 * l.val < 2 * m by omega) (show 2 * l.val % 2 = 0 by omega)
    simp only [sq, Complex.mul_im, ← Complex.ofReal_mul, Complex.ofReal_im] at him
    nlinarith
  · rw [Complex.ofReal_prod]
    have hpair : ∀ k : ℕ, (hk : 2 * k ≤ 2 * m) →
        (∏ i : Fin (2 * k), (s ⟨i.val, by omega⟩ ^ 2 - (r : ℂ) ^ 2)) =
        ∏ l : Fin k, (Complex.normSq (s ⟨2 * l.val, by omega⟩ ^ 2 - (r : ℂ) ^ 2) : ℂ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have hsplit : ∀ f : Fin (2 * (k + 1)) → ℂ,
              (∏ i : Fin (2 * (k + 1)), f i) =
                (∏ i : Fin (2 * k), f ⟨i.val, by omega⟩) *
                  (f ⟨2 * k, by omega⟩ * f ⟨2 * k + 1, by omega⟩) := by
            intro f
            have step1 : (∏ i : Fin (2 * (k + 1)), f i) =
                (∏ i : Fin (2 * k + 1), f ⟨i.val, by omega⟩) * f ⟨2 * k + 1, by omega⟩ :=
              Fin.prod_univ_castSucc (n := 2 * k + 1) (fun i => f ⟨i.val, by omega⟩)
            have step2 : (∏ i : Fin (2 * k + 1), f ⟨i.val, by omega⟩) =
                (∏ i : Fin (2 * k), f ⟨i.val, by omega⟩) * f ⟨2 * k, by omega⟩ :=
              Fin.prod_univ_castSucc (n := 2 * k) (fun i => f ⟨i.val, by omega⟩)
            rw [step1, step2, mul_assoc]
          rw [hsplit, Fin.prod_univ_castSucc, ih (by omega)]
          congr 1
          let e0 : Fin p := ⟨2 * k, by omega⟩
          let e1 : Fin p := ⟨2 * k + 1, by omega⟩
          have hconj : s e1 = star (s e0) :=
            (hs.2.2.2 e0 e1 (show 2 * k < 2 * m by omega) (show 2 * k % 2 = 0 by omega) rfl).2
          have hsub : s e1 ^ 2 - (r : ℂ) ^ 2 = star (s e0 ^ 2 - (r : ℂ) ^ 2) := by
            rw [hconj]
            simp
          change (s e0 ^ 2 - (r : ℂ) ^ 2) * (s e1 ^ 2 - (r : ℂ) ^ 2) =
            (Complex.normSq (s e0 ^ 2 - (r : ℂ) ^ 2) : ℂ)
          rw [hsub, Complex.star_def, Complex.mul_conj]
    exact hpair m le_rfl

/-- **Theorem 1d (Automatic strict positivity of `sigma` in the presence of a real entry)**: if
`2m < p` and `s, t : Fin p -> C` are admissible with shared real parts and
`inverseCoefficient s i = sigma * inverseCoefficient t i` for all `i`, then `sigma > 0`. -/
theorem ratio_pos_of_two_mul_lt {p m : ℕ} (hm : 2 * m < p) {s t : Fin p → ℂ}
    (hs : Admissible m s) (ht : Admissible m t) (hre : ∀ i, (s i).re = (t i).re) {σ : ℝ}
    (hrel : ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) :
    0 < σ := by
  have hmle : 2 * m ≤ p := hm.le
  have hreal_eq : ∀ j : Fin p, 2 * m ≤ j.val → s j = t j := fun j hj =>
    Complex.ext (hre j) (by rw [hs.2.2.1 j hj, ht.2.2.1 j hj])
  let k : Fin p := ⟨2 * m, hm⟩
  let S₁ : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => j.val < 2 * m)
  let S₂ : Finset (Fin p) := (Finset.univ.erase k).filter (fun j : Fin p => 2 * m ≤ j.val)
  have hunion : Finset.univ.erase k = S₁ ∪ S₂ := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true]
    constructor
    · intro hne
      exact (lt_or_ge j.val (2 * m)).imp_right fun h => ⟨hne, h⟩
    · rintro (hlt | ⟨hne, _⟩)
      · exact fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      · exact hne
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun j h1 h2 =>
      not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hfactor : ∀ u : Fin p → ℂ,
      inverseCoefficient u k =
        (u k * ∏ j ∈ S₂, (u j ^ 2 - u k ^ 2)) *
          ∏ i : Fin (2 * m), (u ⟨i.val, by omega⟩ ^ 2 - u k ^ 2) := by
    intro u
    unfold inverseCoefficient
    rw [hunion, Finset.prod_union hdisj]
    have hS₁ : (∏ j ∈ S₁, (u j ^ 2 - u k ^ 2)) =
        ∏ i : Fin (2 * m), (u ⟨i.val, by omega⟩ ^ 2 - u k ^ 2) := by
      symm
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    rw [hS₁]
    ring
  let C : ℂ := t k * ∏ j ∈ S₂, (t j ^ 2 - t k ^ 2)
  have hC_eq : s k * ∏ j ∈ S₂, (s j ^ 2 - s k ^ 2) = C := by
    dsimp [C]
    rw [hreal_eq k le_rfl]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hreal_eq j (Finset.mem_filter.mp hj).2]
  have hC_ne : C ≠ 0 :=
    mul_ne_zero (ht.entry_ne_zero k) (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h =>
        (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1) (ht.sq_injective hmle h))
  let r : ℝ := (t k).re
  have htk : t k = (r : ℂ) := Complex.ext rfl (by simp [ht.2.2.1 k le_rfl])
  have hsk : s k = (r : ℂ) := (hreal_eq k le_rfl).trans htk
  obtain ⟨xs, hxs_pos, hxs⟩ := prod_pairs_sub_real_sq_pos hmle hs r
  obtain ⟨xt, hxt_pos, hxt⟩ := prod_pairs_sub_real_sq_pos hmle ht r
  have hkrel := hrel k
  rw [hfactor s, hfactor t, hC_eq, hsk, htk, hxs, hxt] at hkrel
  have hcancel : (xs : ℂ) = ((σ * xt : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hC_ne
    have hC' : C = (r : ℂ) * ∏ j ∈ S₂, (t j ^ 2 - (r : ℂ) ^ 2) := by simp [C, htk]
    rw [hC'] at hkrel ⊢
    push_cast
    linear_combination hkrel
  have hreal_rel : xs = σ * xt := Complex.ofReal_injective hcancel
  nlinarith

/-! ### Section 2: Low-rank positive theorem (`m <= 1`, all `p >= 1` with `2m <= p`) -/

/-- Lagrange vanishing of power moments: for `p` pairwise distinct complex nodes `u_i` and any
`0 <= r <= p - 2`, `sum_i u_i^r * (prod_{j != i} (u_j - u_i))^{-1} = 0`. -/
private lemma lagrange_power_sum_eq_zero {p : ℕ} {u : Fin p → ℂ} (hu : Function.Injective u)
    {r : ℕ} (hr : r + 1 < p) :
    (∑ i : Fin p, u i ^ r * (∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) = 0 := by
  have hp : 0 < p := by omega
  let P : ℂ[X] := ∑ i : Fin p,
    Polynomial.C (u i ^ r * (∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (u j) - Polynomial.X)
  have hP_eq : P = Polynomial.X ^ r := by
    have heval : ∀ k : Fin p, P.eval (u k) = (Polynomial.X ^ r : ℂ[X]).eval (u k) := by
      intro k
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
      rw [Finset.sum_eq_single k]
      · have hne : (∏ j ∈ Finset.univ.erase k, (u j - u k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj =>
            sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hu h)
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      · intro i _ hik
        have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        have hz : (∏ j ∈ Finset.univ.erase i, (u j - u k)) = 0 :=
          Finset.prod_eq_zero hk (sub_self (u k))
        rw [hz, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    by_contra hne
    have hQne : P - Polynomial.X ^ r ≠ 0 := sub_ne_zero.mpr hne
    have hdegP : P.degree < p := by
      refine (Polynomial.degree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun i _ => ?_
      calc (Polynomial.C (u i ^ r * (∏ j ∈ Finset.univ.erase i, (u j - u i))⁻¹) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.C (u j) - Polynomial.X)).degree
          ≤ (∏ j ∈ Finset.univ.erase i, (Polynomial.C (u j) - Polynomial.X)).degree := by
            grw [Polynomial.degree_mul_le, Polynomial.degree_C_le, zero_add]
        _ ≤ ∑ j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := by
            refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            have hlin : Polynomial.C (u j) - Polynomial.X =
                -(Polynomial.X - Polynomial.C (u j)) := by ring
            rw [hlin, Polynomial.degree_neg, Polynomial.degree_X_sub_C]
        _ = ((p - 1 : ℕ) : WithBot ℕ) := by simp [Finset.card_erase_of_mem]
        _ < p := WithBot.coe_lt_coe.mpr (Nat.sub_lt hp Nat.one_pos)
    have hdegXr : (Polynomial.X ^ r : ℂ[X]).degree < p := by
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt hr)
    have hdegQ : (P - Polynomial.X ^ r).natDegree < p :=
      WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hQne).symm.trans_lt
        ((Polynomial.degree_sub_le _ _).trans_lt (max_lt hdegP hdegXr)))
    let img : Finset ℂ := Finset.univ.image u
    have hsub : img.val ⊆ (P - Polynomial.X ^ r).roots := by
      rw [Multiset.subset_iff]
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
      exact (Polynomial.mem_roots hQne).mpr (by simp [Polynomial.IsRoot, heval k])
    have hcard : p ≤ (P - Polynomial.X ^ r).roots.card := by
      have hci : img.card = p := by
        dsimp [img]
        rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
      rw [← hci]
      exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    exact not_lt_of_ge (hcard.trans (Polynomial.card_roots' _)) hdegQ
  have hcoeff := congrArg (fun Q : ℂ[X] => Q.coeff (p - 1)) hP_eq
  have hrhs : (Polynomial.X ^ r : ℂ[X]).coeff (p - 1) = 0 := by
    rw [Polynomial.coeff_X_pow]
    have hne : p - 1 ≠ r := by omega
    simp [hne]
  have hprod_coeff : ∀ i : Fin p,
      (∏ j ∈ Finset.univ.erase i, (Polynomial.C (u j) - Polynomial.X)).coeff (p - 1) =
        (-1 : ℂ) ^ (p - 1) := by
    intro i
    have hrew : (∏ j ∈ Finset.univ.erase i, (Polynomial.C (u j) - Polynomial.X)) =
        Polynomial.C ((-1 : ℂ) ^ (p - 1)) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j)) := by
      have hcard : (Finset.univ.erase i).card = p - 1 := by simp [Finset.card_erase_of_mem]
      rw [← hcard, map_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [map_neg, map_one]
      ring
    rw [hrew, Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hnd : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j))).natDegree =
        p - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      have h1 : ∀ j : Fin p, (Polynomial.X - Polynomial.C (u j)).natDegree = 1 :=
        fun j => Polynomial.natDegree_X_sub_C (u j)
      simp [h1, Finset.card_erase_of_mem]
    have hlc : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (u j))).coeff (p - 1) =
        1 := by rw [← hnd]; exact hmonic.leadingCoeff
    rw [hlc, mul_one]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hprod_coeff, hrhs] at hcoeff
  rw [← Finset.sum_mul] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero _ (by norm_num))

/-- Odd moment identity for admissible tuples: `sum_i s_i^{2r + 1} * pfCoefficient s i = 0` for
every `r` with `r + 1 < p`. -/
private lemma Admissible.odd_moment_eq_zero {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) {r : ℕ} (hr : r + 1 < p) :
    (∑ i : Fin p, s i ^ (2 * r + 1) * pfCoefficient s i) = 0 := by
  rw [← lagrange_power_sum_eq_zero (hs.sq_injective hm) hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsi : s i ≠ 0 := hs.entry_ne_zero i
  unfold pfCoefficient inverseCoefficient
  rw [mul_inv, pow_succ, pow_mul]
  calc (s i ^ 2) ^ r * s i * ((s i)⁻¹ * (∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2))⁻¹)
      = (s i ^ 2) ^ r * (s i * (s i)⁻¹) *
          (∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2))⁻¹ := by ring
    _ = (s i ^ 2) ^ r * (∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2))⁻¹ := by
        rw [mul_inv_cancel₀ hsi, mul_one]

/-- **Theorem 2 (Low-rank projective injectivity)**: `Dunham`'s projective injectivity holds for all
`m <= 1` and all `p >= 1` with `2m <= p`. -/
theorem projective_injective_of_le_one {p m : ℕ} (hm_le : m ≤ 1) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re) (hne : s ≠ t) :
    ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  have hreal_eq : ∀ i : Fin p, 2 * m ≤ i.val → s i = t i := fun i hi =>
    Complex.ext (hre i) (by rw [hs.2.2.1 i hi, ht.2.2.1 i hi])
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
  · exfalso
    exact hne (funext fun i => hreal_eq i (Nat.zero_le _))
  · rintro ⟨σ, hσ, hrel⟩
    have hpf : ∀ i : Fin p, pfCoefficient t i = (σ : ℂ) * pfCoefficient s i := by
      intro i
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      unfold pfCoefficient
      rw [hrel i, mul_inv]
      field_simp [hσc]
    have hmom : ∀ r : ℕ, r + 1 < p →
        (s ⟨0, by omega⟩ ^ (2 * r + 1) - t ⟨0, by omega⟩ ^ (2 * r + 1)) *
            pfCoefficient s ⟨0, by omega⟩ +
          (s ⟨1, by omega⟩ ^ (2 * r + 1) - t ⟨1, by omega⟩ ^ (2 * r + 1)) *
            pfCoefficient s ⟨1, by omega⟩ = 0 := by
      intro r hr
      have hs0 := hs.odd_moment_eq_zero hm hr
      have ht0 := ht.odd_moment_eq_zero hm hr
      have ht1 : (∑ i : Fin p, t i ^ (2 * r + 1) * pfCoefficient s i) = 0 := by
        have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
        apply mul_left_cancel₀ hσc
        rw [mul_zero, Finset.mul_sum, ← ht0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpf i]
        ring
      have hdiff : (∑ i : Fin p, (s i ^ (2 * r + 1) - t i ^ (2 * r + 1)) *
          pfCoefficient s i) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hs0, ht1, sub_self]
      let pair : Finset (Fin p) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hsum_eq : (∑ i : Fin p, (s i ^ (2 * r + 1) - t i ^ (2 * r + 1)) *
          pfCoefficient s i) =
          ∑ i ∈ pair, (s i ^ (2 * r + 1) - t i ^ (2 * r + 1)) * pfCoefficient s i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hge : 2 * 1 ≤ i.val := by
          by_contra hlt
          have h01 : i.val = 0 ∨ i.val = 1 := by omega
          rcases h01 with hv | hv
          · exact hi (by simp [pair, Fin.ext_iff, hv])
          · exact hi (by simp [pair, Fin.ext_iff, hv])
        rw [hreal_eq i hge, sub_self, zero_mul]
      have h01_ne : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := fun h =>
        by cases Fin.mk.inj h
      rw [hsum_eq, Finset.sum_pair h01_ne] at hdiff
      exact hdiff
    let i0 : Fin p := ⟨0, by omega⟩
    let i1 : Fin p := ⟨1, by omega⟩
    have hi0_lt : i0.val < 2 * 1 := by dsimp [i0]; omega
    have hs_conj : s i1 = star (s i0) := (hs.2.2.2 i0 i1 hi0_lt rfl rfl).2
    have ht_conj : t i1 = star (t i0) := (ht.2.2.2 i0 i1 hi0_lt rfl rfl).2
    have hc_conj : pfCoefficient s i1 = star (pfCoefficient s i0) := by
      have h1 : conjIdx 1 hm i0 = i1 := rfl
      unfold pfCoefficient
      rw [← h1, hs.inverseCoefficient_conjIdx hm, star_inv₀]
    let a : ℝ := (s i0).re
    let b : ℝ := (s i0).im
    let b' : ℝ := (t i0).im
    have ha_neg : a < 0 := hs.1 i0
    have hb_pos : 0 < b := (hs.2.2.2 i0 i1 hi0_lt rfl rfl).1
    have hb'_pos : 0 < b' := (ht.2.2.2 i0 i1 hi0_lt rfl rfl).1
    have hsi0 : s i0 = ⟨a, b⟩ := rfl
    have hti0 : t i0 = ⟨a, b'⟩ := Complex.ext (hre i0).symm rfl
    have hbb' : b ≠ b' := by
      intro heq
      apply hne
      funext i
      by_cases hi : 2 ≤ i.val
      · exact hreal_eq i hi
      · have h01 : i = i0 ∨ i = i1 := by
          have hv : i.val = 0 ∨ i.val = 1 := by omega
          rcases hv with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have h0eq : s i0 = t i0 := by rw [hsi0, hti0, heq]
        rcases h01 with rfl | rfl
        · exact h0eq
        · rw [hs_conj, ht_conj, h0eq]
    have hm0 := congrArg Complex.re (hmom 0 (by omega))
    simp only [Nat.mul_zero, zero_add, pow_one] at hm0
    have hcim : (pfCoefficient s i0).im = 0 := by
      change (((s i0 - t i0) * pfCoefficient s i0 +
        (s i1 - t i1) * pfCoefficient s i1).re = 0) at hm0
      rw [hs_conj, ht_conj, hc_conj, hsi0, hti0] at hm0
      simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.add_re,
        Complex.conj_re, Complex.conj_im] at hm0
      have : -2 * (b - b') * (pfCoefficient s i0).im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exfalso
        apply hbb'
        linarith
      · exact h
    have hcre_ne : (pfCoefficient s i0).re ≠ 0 := by
      intro hr
      exact inv_ne_zero (hs.inverseCoefficient_ne_zero hm i0) (Complex.ext hr hcim)
    by_cases hp2 : p = 2
    · subst hp2
      have hs0 := congrArg Complex.re (hs.odd_moment_eq_zero hm (r := 0) (by omega))
      rw [Fin.sum_univ_two] at hs0
      change ((s i0 ^ 1 * pfCoefficient s i0 + s i1 ^ 1 * pfCoefficient s i1).re = 0) at hs0
      rw [pow_one, pow_one, hs_conj, hc_conj] at hs0
      simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, hcim, mul_zero, sub_zero] at hs0
      have ha2 : 2 * (a * (pfCoefficient s i0).re) = 0 := by dsimp [a]; linarith
      exact hcre_ne ((mul_eq_zero.mp ((mul_eq_zero.mp ha2).resolve_left
        (by norm_num))).resolve_left ha_neg.ne)
    · have hp3 : 3 ≤ p := by omega
      have hm1 := congrArg Complex.re (hmom 1 (by omega))
      change (((s i0 ^ 3 - t i0 ^ 3) * pfCoefficient s i0 +
        (s i1 ^ 3 - t i1 ^ 3) * pfCoefficient s i1).re = 0) at hm1
      rw [hs_conj, ht_conj, hc_conj, hsi0, hti0] at hm1
      simp only [pow_succ, pow_zero, one_mul, Complex.star_def, Complex.add_re, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        hcim] at hm1
      have hlin : -6 * a * (b - b') * (b + b') * (pfCoefficient s i0).re = 0 := by linarith
      have hsub_ne : b - b' ≠ 0 := sub_ne_zero.mpr hbb'
      have hsum_ne : b + b' ≠ 0 := by linarith
      have ha_ne : a ≠ 0 := ne_of_lt ha_neg
      exact hcre_ne ((mul_eq_zero.mp hlin).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) hsub_ne) hsum_ne))

/-! ### Section 3: Real-pole-dominated positive theorem (`p > 4m`, and `p >= 4m` for `sigma = 1`) -/

/-- Equality of the complex-pair squared-pole polynomials `prod_{i < 2m} (X - s_i^2)` and
`prod_{i < 2m} (X - t_i^2)` implies `s = t` for admissible `s, t` sharing all real parts. -/
private lemma eq_of_pair_poly_eq {p m : ℕ} (hm : 2 * m ≤ p) {s t : Fin p → ℂ}
    (hs : Admissible m s) (ht : Admissible m t) (hre : ∀ i, (s i).re = (t i).re)
    (hQ : (∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (s ⟨i.val, by omega⟩ ^ 2))) =
      ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (t ⟨i.val, by omega⟩ ^ 2))) :
    s = t := by
  have heven_eq : ∀ i : Fin p, (hi : i.val < 2 * m) → i.val % 2 = 0 → s i = t i := by
    intro i hi he
    let Qt : ℂ[X] := ∏ j : Fin (2 * m), (Polynomial.X - Polynomial.C (t ⟨j.val, by omega⟩ ^ 2))
    have hev : Qt.eval (s i ^ 2) = 0 := by
      dsimp [Qt]
      rw [← hQ, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨i.val, hi⟩ : Fin (2 * m))) ?_
      simp
    rw [Polynomial.eval_prod] at hev
    rcases Finset.prod_eq_zero_iff.mp hev with ⟨j0, _, hj0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    let j : Fin p := ⟨j0.val, by omega⟩
    have hsq : s i ^ 2 = t j ^ 2 := hj0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hij | hij
    · have hrei : (t i).re = (t j).re := by rw [← hre i, hij]
      have hblk := (ht.2.1 i j).mp hrei
      have him : 0 < (t j).im := by rw [← hij]; exact hs.im_pos_of_even hm hi he
      have hj_even : j.val % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one j.val with h | h
        · exact h
        · exfalso
          linarith [ht.im_neg_of_odd hm j0.isLt h]
      have hij_eq : i = j := by
        apply Fin.ext
        rcases (realPartBlock_eq_iff m i.val j.val).mp hblk with h | ⟨_, _, hdiv⟩ <;> omega
      exact hij_eq ▸ hij
    · exfalso
      have := congrArg Complex.re hij
      simp only [Complex.neg_re] at this
      linarith [hs.1 i, ht.1 j]
  funext i
  by_cases hi : i.val < 2 * m
  · rcases Nat.mod_two_eq_zero_or_one i.val with he | ho
    · exact heven_eq i hi he
    · let i0 : Fin p := ⟨i.val - 1, by omega⟩
      have hi0_lt : i0.val < 2 * m := by dsimp [i0]; omega
      have hi0_ev : i0.val % 2 = 0 := by dsimp [i0]; omega
      have hs1 := (hs.2.2.2 i0 i hi0_lt hi0_ev (by dsimp [i0]; omega)).2
      have ht1 := (ht.2.2.2 i0 i hi0_lt hi0_ev (by dsimp [i0]; omega)).2
      rw [hs1, ht1, heven_eq i0 hi0_lt hi0_ev]
  · exact Complex.ext (hre i) (by rw [hs.2.2.1 i (by omega), ht.2.2.1 i (by omega)])

/-- Common polynomial-vanishing core for the real-pole-dominated regime: for every real index
`k >= 2m`, `t_k^2` is a root of `Q_s(X) - sigma * Q_t(X)`. -/
private lemma pair_poly_sub_eq_zero_of_real_poles {p m : ℕ} (hm : 2 * m ≤ p) {s t : Fin p → ℂ}
    (hs : Admissible m s) (ht : Admissible m t) (hre : ∀ i, (s i).re = (t i).re) {σ : ℝ}
    (hrel : ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) :
    let Qs : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (s ⟨i.val, by omega⟩ ^ 2))
    let Qt : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (t ⟨i.val, by omega⟩ ^ 2))
    ∀ k : Fin p, 2 * m ≤ k.val → (Qs - Polynomial.C (σ : ℂ) * Qt).eval (t k ^ 2) = 0 := by
  have hreal_eq : ∀ j : Fin p, 2 * m ≤ j.val → s j = t j := fun j hj =>
    Complex.ext (hre j) (by rw [hs.2.2.1 j hj, ht.2.2.1 j hj])
  intro Qs Qt k hk
  let S₁ : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => j.val < 2 * m)
  let S₂ : Finset (Fin p) := (Finset.univ.erase k).filter (fun j : Fin p => 2 * m ≤ j.val)
  have hunion : Finset.univ.erase k = S₁ ∪ S₂ := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true]
    exact ⟨fun hne => (lt_or_ge j.val (2 * m)).imp_right fun h => ⟨hne, h⟩,
      fun h => h.elim (fun hlt heq => by subst heq; omega) And.left⟩
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun j h1 h2 =>
      not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hfac : ∀ (u : Fin p → ℂ) (z : ℂ), u k = z →
      inverseCoefficient u k =
        (z * ∏ j ∈ S₂, (u j ^ 2 - z ^ 2)) *
          ((-1 : ℂ) ^ (2 * m) *
            (∏ i : Fin (2 * m),
              (Polynomial.X - Polynomial.C (u ⟨i.val, by omega⟩ ^ 2))).eval (z ^ 2)) := by
    intro u z huz
    unfold inverseCoefficient
    rw [hunion, Finset.prod_union hdisj, huz, Polynomial.eval_prod]
    have h1 : (∏ j ∈ S₁, (u j ^ 2 - z ^ 2)) =
        ∏ i : Fin (2 * m), (u ⟨i.val, by omega⟩ ^ 2 - z ^ 2) := by
      symm
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have h2 : (-1 : ℂ) ^ (2 * m) *
        (∏ i : Fin (2 * m),
          (Polynomial.X - Polynomial.C (u ⟨i.val, by omega⟩ ^ 2)).eval (z ^ 2)) =
        ∏ i : Fin (2 * m), (u ⟨i.val, by omega⟩ ^ 2 - z ^ 2) := by
      have hc : (-1 : ℂ) ^ (2 * m) = ∏ _i : Fin (2 * m), (-1 : ℂ) := by simp
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [h1, h2]
    ring
  have hS₂_eq : (∏ j ∈ S₂, (s j ^ 2 - t k ^ 2)) = ∏ j ∈ S₂, (t j ^ 2 - t k ^ 2) :=
    Finset.prod_congr rfl fun j hj => by rw [hreal_eq j (Finset.mem_filter.mp hj).2]
  have hC_ne : t k * (∏ j ∈ S₂, (t j ^ 2 - t k ^ 2)) ≠ 0 :=
    mul_ne_zero (ht.entry_ne_zero k) (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h =>
        (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1) (ht.sq_injective hm h))
  have hsign : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hkrel := hrel k
  rw [hfac s (t k) (hreal_eq k hk), hfac t (t k) rfl, hS₂_eq, hsign, one_mul, one_mul] at hkrel
  have heq : Qs.eval (t k ^ 2) = (σ : ℂ) * Qt.eval (t k ^ 2) :=
    mul_left_cancel₀ hC_ne (by simpa [Qs, Qt, mul_left_comm, mul_assoc] using hkrel)
  simp [heq]

/-- **Theorem 3a (Real-pole-dominated projective injectivity)**: for all `m >= 0` and `p > 4m`,
`Dunham`'s projective injectivity holds. -/
theorem projective_injective_of_four_mul_lt {p m : ℕ} (hp : 4 * m < p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re) (hne : s ≠ t) :
    ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  have hm : 2 * m ≤ p := by omega
  rintro ⟨σ, _, hrel⟩
  let Qs : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (s ⟨i.val, by omega⟩ ^ 2))
  let Qt : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (t ⟨i.val, by omega⟩ ^ 2))
  let P : ℂ[X] := Qs - Polynomial.C (σ : ℂ) * Qt
  have hroots := pair_poly_sub_eq_zero_of_real_poles hm hs ht hre hrel
  have hQs_mon : Qs.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hQt_mon : Qt.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hQs_nd : Qs.natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hQt_nd : Qt.natDegree = 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hP_zero : P = 0 := by
    by_contra hPne
    have hdegP : P.natDegree ≤ 2 * m := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hQs_nd.le ?_)
      exact Polynomial.natDegree_C_mul_le (σ : ℂ) Qt |>.trans hQt_nd.le
    let rset : Finset ℂ := (Finset.univ.filter (fun k : Fin p => 2 * m ≤ k.val)).image
      (fun k : Fin p => t k ^ 2)
    have hsub : rset.val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, hk, rfl⟩
      exact (Polynomial.mem_roots hPne).mpr (hroots k (Finset.mem_filter.mp hk).2)
    have hcard_filt : (Finset.univ.filter (fun k : Fin p => 2 * m ≤ k.val)).card = p - 2 * m := by
      have hbij : (Finset.univ.filter (fun k : Fin p => 2 * m ≤ k.val)).card =
          (Finset.univ : Finset (Fin (p - 2 * m))).card := by
        symm
        refine Finset.card_bij (fun i _ => (⟨2 * m + i.val, by omega⟩ : Fin p))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show 2 * m ≤ 2 * m + i.val by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun k hk => ⟨⟨k.val - 2 * m, by
            have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
      simpa using hbij
    have hcard : p - 2 * m ≤ P.roots.card := by
      calc p - 2 * m = rset.card := by
            rw [Finset.card_image_of_injective _ (ht.sq_injective hm), hcard_filt]
        _ ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hle := hcard.trans ((Polynomial.card_roots' P).trans hdegP)
    omega
  have hcoeff := congrArg (fun R : ℂ[X] => R.coeff (2 * m)) hP_zero
  have hQs_lc : Qs.coeff (2 * m) = 1 := by rw [← hQs_nd]; exact hQs_mon.leadingCoeff
  have hQt_lc : Qt.coeff (2 * m) = 1 := by rw [← hQt_nd]; exact hQt_mon.leadingCoeff
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQs_lc, hQt_lc, mul_one,
    Polynomial.coeff_zero, sub_eq_zero] at hcoeff
  have hQeq : Qs = Qt := by
    have := sub_eq_zero.mp hP_zero
    rwa [← hcoeff, map_one, one_mul] at this
  exact hne (eq_of_pair_poly_eq hm hs ht hre hQeq)

/-- **Theorem 3b (Unscaled injectivity for all `p >= 4m`)**: at `sigma = 1`, the inverse-coefficient
map is injective on shared-real-part admissible tuples whenever `p >= 4m`. -/
theorem injective_of_four_mul_le {p m : ℕ} (hp : 4 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re)
    (hrel : ∀ i, inverseCoefficient s i = inverseCoefficient t i) :
    s = t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · funext i
    exact Complex.ext (hre i) (by rw [hs.2.2.1 i (Nat.zero_le _), ht.2.2.1 i (Nat.zero_le _)])
  · have hm : 2 * m ≤ p := by omega
    let Qs : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (s ⟨i.val, by omega⟩ ^ 2))
    let Qt : ℂ[X] := ∏ i : Fin (2 * m), (Polynomial.X - Polynomial.C (t ⟨i.val, by omega⟩ ^ 2))
    have hrel1 : ∀ i, inverseCoefficient s i = ((1 : ℝ) : ℂ) * inverseCoefficient t i := by
      intro i; simp [hrel i]
    have hroots := pair_poly_sub_eq_zero_of_real_poles hm hs ht hre hrel1
    have hQs_mon : Qs.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQt_mon : Qt.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hQs_deg : Qs.degree = (2 * m : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hQs_mon.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hQt_deg : Qt.degree = (2 * m : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hQt_mon.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hP_zero : Qs - Qt = 0 := by
      by_contra hPne
      have hdeg_lt : (Qs - Qt).natDegree < 2 * m := by
        have hlt := Polynomial.degree_sub_lt_left (hQs_deg.trans hQt_deg.symm) hQs_mon.ne_zero
          (hQs_mon.leadingCoeff.trans hQt_mon.leadingCoeff.symm)
        rw [hQs_deg, Polynomial.degree_eq_natDegree hPne] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      let rset : Finset ℂ := (Finset.univ.filter (fun k : Fin p => 2 * m ≤ k.val)).image
        (fun k : Fin p => t k ^ 2)
      have hsub : rset.val ⊆ (Qs - Qt).roots := by
        rw [Multiset.subset_iff]
        intro z hz
        rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, hk, rfl⟩
        have hr := hroots k (Finset.mem_filter.mp hk).2
        simp only [Complex.ofReal_one, map_one, one_mul] at hr
        exact (Polynomial.mem_roots hPne).mpr hr
      have hcard_filt :
          (Finset.univ.filter (fun k : Fin p => 2 * m ≤ k.val)).card = p - 2 * m := by
        symm
        simpa using Finset.card_bij
          (s := (Finset.univ : Finset (Fin (p - 2 * m))))
          (fun i _ => (⟨2 * m + i.val, by omega⟩ : Fin p))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show 2 * m ≤ 2 * m + i.val by omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun k hk => ⟨⟨k.val - 2 * m, by
            have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
      have hcard : p - 2 * m ≤ (Qs - Qt).roots.card := by
        calc p - 2 * m = rset.card := by
              rw [Finset.card_image_of_injective _ (ht.sq_injective hm), hcard_filt]
          _ ≤ (Qs - Qt).roots.card :=
            Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      have hle := hcard.trans (Polynomial.card_roots' (Qs - Qt))
      omega
    exact eq_of_pair_poly_eq hm hs ht hre (sub_eq_zero.mp hP_zero)

/-! ### Finite-dimensional implicit-curve lemma -/

/-- One-parameter finite-dimensional implicit function theorem with automatic preservation of
Jacobian injectivity along the implicit curve. -/
private lemma exists_implicit_curve {k : ℕ} {F : ℝ × (Fin k → ℝ) → Fin k → ℝ}
    {x₀ : Fin k → ℝ}
    (hC : ContDiffAt ℝ 1 F (0, x₀)) (h0 : F (0, x₀) = 0)
    (hinj : Function.Injective (fderiv ℝ (fun x => F (0, x)) x₀)) :
    ∃ g : ℝ → Fin k → ℝ,
      g 0 = x₀ ∧
      ContinuousAt g 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, g ε) = 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), Function.Injective (fderiv ℝ (fun x => F (ε, x)) (g ε))) := by
  have hF : HasStrictFDerivAt F (fderiv ℝ F (0, x₀)) (0, x₀) :=
    hC.hasStrictFDerivAt one_ne_zero
  let D := fderiv ℝ F (0, x₀)
  let D₁ : ℝ →L[ℝ] Fin k → ℝ := D.comp (ContinuousLinearMap.inl ℝ ℝ (Fin k → ℝ))
  let D₂ : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := D.comp (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ))
  have hD₂_eq : fderiv ℝ (fun x => F (0, x)) x₀ = D₂ :=
    (hF.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (0 : ℝ) x₀)).fderiv
  have hD₂_inj : Function.Injective D₂.toLinearMap := by
    change Function.Injective D₂
    rwa [← hD₂_eq]
  let e₂ : (Fin k → ℝ) ≃L[ℝ] Fin k → ℝ :=
    (LinearEquiv.ofBijective D₂.toLinearMap
      ⟨hD₂_inj, LinearMap.injective_iff_surjective.mp hD₂_inj⟩).toContinuousLinearEquiv
  have he₂_apply : ∀ v : Fin k → ℝ, e₂ v = D (0, v) := fun _ => rfl
  have hD_decomp : ∀ p : ℝ × (Fin k → ℝ), D p = D₁ p.1 + e₂ p.2 := by
    intro ⟨r, v⟩
    have hsplit : (r, v) = (r, (0 : Fin k → ℝ)) + ((0 : ℝ), v) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add]
    rfl
  let L : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ) := (ContinuousLinearMap.fst ℝ ℝ _).prod D
  let Linv : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (e₂.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ _ - D₁.comp (ContinuousLinearMap.fst ℝ ℝ _)))
  let E : (ℝ × (Fin k → ℝ)) ≃L[ℝ] ℝ × (Fin k → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L Linv
      (fun ⟨r, v⟩ => by
        change (r, e₂.symm (D (r, v) - D₁ r)) = (r, v)
        rw [hD_decomp (r, v), add_sub_cancel_left, e₂.symm_apply_apply])
      (fun ⟨r, w⟩ => by
        change (r, D (r, e₂.symm (w - D₁ r))) = (r, w)
        rw [hD_decomp, e₂.apply_symm_apply, add_sub_cancel])
  let Φ : ℝ × (Fin k → ℝ) → ℝ × (Fin k → ℝ) := fun p => (p.1, F p)
  have hΦ : HasStrictFDerivAt Φ (E : (ℝ × (Fin k → ℝ)) →L[ℝ] ℝ × (Fin k → ℝ)) (0, x₀) :=
    hasStrictFDerivAt_fst.prodMk hF
  let ψ := hΦ.toOpenPartialHomeomorph Φ
  have hΦ0 : Φ (0, x₀) = (0, 0) := by simp [Φ, h0]
  let g : ℝ → Fin k → ℝ := fun ε => (ψ.symm (ε, 0)).2
  have hg0 : g 0 = x₀ := by
    have hsrc : (0, x₀) ∈ ψ.source := hΦ.mem_toOpenPartialHomeomorph_source
    have hlinv := ψ.left_inv hsrc
    have hcoe : ψ (0, x₀) = (0, 0) := hΦ0
    rw [hcoe] at hlinv
    exact congrArg Prod.snd hlinv
  have hcont_emb : ContinuousAt (fun ε : ℝ => (ε, (0 : Fin k → ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have htgt : ((0 : ℝ), (0 : Fin k → ℝ)) ∈ ψ.target := by
    rw [← hΦ0]
    exact hΦ.image_mem_toOpenPartialHomeomorph_target
  have hg_cont : ContinuousAt g 0 :=
    (ContinuousAt.comp (g := ψ.symm) (f := fun ε : ℝ => (ε, (0 : Fin k → ℝ)))
      (ψ.continuousAt_symm htgt) hcont_emb).snd
  have hzero : ∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, g ε) = 0 := by
    have hrinv0 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : Fin k → ℝ)), Φ (ψ.symm q) = q := by
      filter_upwards [ψ.open_target.mem_nhds htgt] with q hq
      exact ψ.right_inv hq
    have hrinv := hcont_emb.eventually hrinv0
    filter_upwards [hrinv] with ε hε
    have h1 : (ψ.symm (ε, 0)).1 = ε := congrArg Prod.fst hε
    have h2 : F (ψ.symm (ε, 0)) = 0 := congrArg Prod.snd hε
    have hpair : ψ.symm (ε, 0) = (ε, g ε) := Prod.ext h1 rfl
    rwa [hpair] at h2
  have hinj_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), Function.Injective (fderiv ℝ (fun x => F (ε, x)) (g ε)) := by
    let pmap : ℝ → ℝ × (Fin k → ℝ) := fun ε => (ε, g ε)
    have hp_cont : ContinuousAt pmap 0 := continuousAt_id.prodMk hg_cont
    have hp0 : pmap 0 = (0, x₀) := by simp [pmap, hg0]
    let inrL : (Fin k → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)
    let idL : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ContinuousLinearMap.id ℝ (Fin k → ℝ)
    let opMap : ℝ × (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] Fin k → ℝ := fun p =>
      e₂.symm.toContinuousLinearMap.comp ((fderiv ℝ F p).comp inrL) - idL
    have hop_cont : ContinuousAt opMap (0, x₀) := by
      have hfd : ContinuousAt (fderiv ℝ F) (0, x₀) := hC.continuousAt_fderiv one_ne_zero
      have hlin : Continuous (fun T : (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ =>
          e₂.symm.toContinuousLinearMap.comp (T.comp inrL)) := by
        let lm : ((ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →L[ℝ] Fin k → ℝ :=
          { toFun := fun T => e₂.symm.toContinuousLinearMap.comp (T.comp inrL)
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        exact lm.continuous_of_finiteDimensional
      exact (ContinuousAt.comp (g := fun T : (ℝ × (Fin k → ℝ)) →L[ℝ] Fin k → ℝ =>
        e₂.symm.toContinuousLinearMap.comp (T.comp inrL)) hlin.continuousAt hfd).sub
        continuousAt_const
    have hop0 : opMap (0, x₀) = 0 := by
      ext v i
      have h1 : e₂.symm (D₂ v) = v := e₂.symm_apply_apply v
      change (e₂.symm (D₂ v) - v) i = 0
      rw [h1, sub_self, Pi.zero_apply]
    have hnorm_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ‖opMap p‖ < 1 := by
      have hnc : ContinuousAt (fun p => ‖opMap p‖) (0, x₀) := hop_cont.norm
      exact hnc.eventually (Iio_mem_nhds (by simp [hop0]))
    have hdiff_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), DifferentiableAt ℝ F p :=
      (hC.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero
    have hp_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (pmap ε) :=
      hp_cont.eventually (hp0.symm ▸ hdiff_ev)
    have hp_norm : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖opMap (pmap ε)‖ < 1 :=
      hp_cont.eventually (hp0.symm ▸ hnorm_ev)
    filter_upwards [hp_diff, hp_norm] with ε hdiff hlt
    have hf_eq : fderiv ℝ (fun x => F (ε, x)) (g ε) = (fderiv ℝ F (ε, g ε)).comp inrL :=
      (hdiff.hasFDerivAt.comp (g ε) (hasFDerivAt_prodMk_right ε (g ε))).fderiv
    rw [hf_eq]
    intro v₁ v₂ hv
    by_contra hne
    have hv_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle := ContinuousLinearMap.le_opNorm (opMap (ε, g ε)) (v₁ - v₂)
    have happ : opMap (ε, g ε) (v₁ - v₂) = -(v₁ - v₂) := by
      dsimp [opMap, idL]
      rw [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hv, sub_self,
        map_zero, ContinuousLinearMap.id_apply, zero_sub]
    rw [happ, norm_neg] at hle
    linarith [mul_lt_mul_of_pos_right hlt hv_pos]
  exact ⟨g, hg0, hg_cont, hzero, hinj_ev⟩

/-! ### Section 4: Prescribed-real-parts disproof at `(p, m) = (6, 3)` -/

/-- No off-diagonal solution exists for the `m = 2` imaginary-axis logarithmic-potential limiting
system `u_l (u_l - u_{1-l})^2 = sigma * u'_l (u'_l - u'_{1-l})^2` and
`(5 u_l - u_{1-l}) / (b_l (u_l - u_{1-l})) = (5 u'_l - u'_{1-l}) / (b'_l (u'_l - u'_{1-l}))`,
explaining why `m = 3` is the sharp threshold of the imaginary-axis critical-transposition
mechanism. -/
theorem limiting_equilibrium_no_off_diagonal_two {b₀ b₁ b'₀ b'₁ σ : ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb'₀ : 0 < b'₀) (hb'₁ : 0 < b'₁)
    (hdb : b₀ ≠ b₁) (hdb' : b'₀ ≠ b'₁) (_hσ : 0 < σ)
    (hΦ₀ : b₀ ^ 2 * (b₀ ^ 2 - b₁ ^ 2) ^ 2 = σ * (b'₀ ^ 2 * (b'₀ ^ 2 - b'₁ ^ 2) ^ 2))
    (hΦ₁ : b₁ ^ 2 * (b₁ ^ 2 - b₀ ^ 2) ^ 2 = σ * (b'₁ ^ 2 * (b'₁ ^ 2 - b'₀ ^ 2) ^ 2))
    (hΨ₀ : (5 * b₀ ^ 2 - b₁ ^ 2) / (b₀ * (b₀ ^ 2 - b₁ ^ 2)) =
      (5 * b'₀ ^ 2 - b'₁ ^ 2) / (b'₀ * (b'₀ ^ 2 - b'₁ ^ 2)))
    (hΨ₁ : (5 * b₁ ^ 2 - b₀ ^ 2) / (b₁ * (b₁ ^ 2 - b₀ ^ 2)) =
      (5 * b'₁ ^ 2 - b'₀ ^ 2) / (b'₁ * (b'₁ ^ 2 - b'₀ ^ 2))) :
    b₀ = b'₀ ∧ b₁ = b'₁ := by
  have hd : b₀ ^ 2 - b₁ ^ 2 ≠ 0 := by
    intro h
    have : b₀ = b₁ := by nlinarith
    exact hdb this
  have hd' : b'₀ ^ 2 - b'₁ ^ 2 ≠ 0 := by
    intro h
    have : b'₀ = b'₁ := by nlinarith
    exact hdb' this
  have hprop : b₀ ^ 2 * b'₁ ^ 2 = b₁ ^ 2 * b'₀ ^ 2 := by
    have h1 : b₀ ^ 2 * (b₀ ^ 2 - b₁ ^ 2) ^ 2 * (b'₁ ^ 2 * (b'₀ ^ 2 - b'₁ ^ 2) ^ 2) =
        b₁ ^ 2 * (b₀ ^ 2 - b₁ ^ 2) ^ 2 * (b'₀ ^ 2 * (b'₀ ^ 2 - b'₁ ^ 2) ^ 2) := by
      have hΦ₁' : b₁ ^ 2 * (b₀ ^ 2 - b₁ ^ 2) ^ 2 = σ * (b'₁ ^ 2 * (b'₀ ^ 2 - b'₁ ^ 2) ^ 2) := by
        linear_combination hΦ₁
      rw [hΦ₀, hΦ₁']
      ring
    have hne : (b₀ ^ 2 - b₁ ^ 2) ^ 2 * (b'₀ ^ 2 - b'₁ ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')
    apply mul_right_cancel₀ hne
    linear_combination h1
  let r : ℝ := b'₀ / b₀
  have hr_pos : 0 < r := div_pos hb'₀ hb₀
  have hb'₀_eq : b'₀ = r * b₀ := by dsimp [r]; field_simp [hb₀.ne']
  have hb'₁_eq : b'₁ = r * b₁ := by
    have hsq : b'₁ ^ 2 = (r * b₁) ^ 2 := by
      rw [hb'₀_eq] at hprop
      have hb₀2 : b₀ ^ 2 ≠ 0 := pow_ne_zero 2 hb₀.ne'
      apply mul_left_cancel₀ hb₀2
      linear_combination hprop
    have hr_b1 : 0 < r * b₁ := mul_pos hr_pos hb₁
    nlinarith
  have hd'_eq : (r * b₀) ^ 2 - (r * b₁) ^ 2 = r ^ 2 * (b₀ ^ 2 - b₁ ^ 2) := by ring
  have h0 : (r - 1) * (5 * b₀ ^ 2 - b₁ ^ 2) = 0 := by
    have h := hΨ₀
    rw [hb'₀_eq, hb'₁_eq, hd'_eq] at h
    have hn1 : b₀ * (b₀ ^ 2 - b₁ ^ 2) ≠ 0 := mul_ne_zero hb₀.ne' hd
    have hn2 : r * b₀ * (r ^ 2 * (b₀ ^ 2 - b₁ ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hr_pos.ne' hb₀.ne') (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hd)
    rw [div_eq_div_iff hn1 hn2] at h
    have hcancel : (5 * b₀ ^ 2 - b₁ ^ 2) * (r - 1) *
        (r ^ 2 * b₀ * (b₀ ^ 2 - b₁ ^ 2)) = 0 := by linear_combination h
    have hn3 : r ^ 2 * b₀ * (b₀ ^ 2 - b₁ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hb₀.ne') hd
    have := (mul_eq_zero.mp hcancel).resolve_right hn3
    linarith
  have h1 : (r - 1) * (5 * b₁ ^ 2 - b₀ ^ 2) = 0 := by
    have h := hΨ₁
    have hnd : b₁ ^ 2 - b₀ ^ 2 ≠ 0 := fun hz => hd (by linarith)
    have hnd' : b'₁ ^ 2 - b'₀ ^ 2 = r ^ 2 * (b₁ ^ 2 - b₀ ^ 2) := by
      rw [hb'₀_eq, hb'₁_eq]; ring
    rw [hnd', hb'₀_eq, hb'₁_eq] at h
    have hn1 : b₁ * (b₁ ^ 2 - b₀ ^ 2) ≠ 0 := mul_ne_zero hb₁.ne' hnd
    have hn2 : r * b₁ * (r ^ 2 * (b₁ ^ 2 - b₀ ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hr_pos.ne' hb₁.ne') (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hnd)
    rw [div_eq_div_iff hn1 hn2] at h
    have hcancel : (5 * b₁ ^ 2 - b₀ ^ 2) * (r - 1) *
        (r ^ 2 * b₁ * (b₁ ^ 2 - b₀ ^ 2)) = 0 := by linear_combination h
    have hn3 : r ^ 2 * b₁ * (b₁ ^ 2 - b₀ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hb₁.ne') hnd
    have := (mul_eq_zero.mp hcancel).resolve_right hn3
    linarith
  have hr1 : r = 1 := by
    by_contra hne
    have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hne
    have ha := (mul_eq_zero.mp h0).resolve_left hsub
    have hb := (mul_eq_zero.mp h1).resolve_left hsub
    nlinarith [sq_pos_of_pos hb₀]
  exact ⟨by rw [hb'₀_eq, hr1, one_mul], by rw [hb'₁_eq, hr1, one_mul]⟩

/-- Pairwise real and imaginary polynomial factors of `inverseCoefficient` for three conjugate pairs
with entries `eps * a_l + I * b_l`. -/
private def rescaledPairRe (a b : Fin 3 → ℝ) (ε : ℝ) (l j₁ j₂ : Fin 3) : ℝ :=
  let d₁ := b l ^ 2 - b j₁ ^ 2 + ε ^ 2 * (a j₁ ^ 2 - a l ^ 2)
  let P₁ := d₁ ^ 2 + 4 * ε ^ 2 * (a j₁ ^ 2 * b j₁ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₁ := 4 * b l * d₁
  let d₂ := b l ^ 2 - b j₂ ^ 2 + ε ^ 2 * (a j₂ ^ 2 - a l ^ 2)
  let P₂ := d₂ ^ 2 + 4 * ε ^ 2 * (a j₂ ^ 2 * b j₂ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₂ := 4 * b l * d₂
  let ea := ε ^ 2 * a l ^ 2
  b l * (b l * (P₁ * P₂ - ea * Q₁ * Q₂) - ea * (P₁ * Q₂ + P₂ * Q₁))

/-- Pairwise imaginary polynomial factor of `inverseCoefficient` for three conjugate pairs with
entries `eps * a_l + I * b_l`. -/
private def rescaledPairIm (a b : Fin 3 → ℝ) (ε : ℝ) (l j₁ j₂ : Fin 3) : ℝ :=
  let d₁ := b l ^ 2 - b j₁ ^ 2 + ε ^ 2 * (a j₁ ^ 2 - a l ^ 2)
  let P₁ := d₁ ^ 2 + 4 * ε ^ 2 * (a j₁ ^ 2 * b j₁ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₁ := 4 * b l * d₁
  let d₂ := b l ^ 2 - b j₂ ^ 2 + ε ^ 2 * (a j₂ ^ 2 - a l ^ 2)
  let P₂ := d₂ ^ 2 + 4 * ε ^ 2 * (a j₂ ^ 2 * b j₂ ^ 2 - a l ^ 2 * b l ^ 2)
  let Q₂ := 4 * b l * d₂
  let ea := ε ^ 2 * a l ^ 2
  b l * (P₁ * P₂ - ea * Q₁ * Q₂ + b l * (P₁ * Q₂ + P₂ * Q₁))

/-- Exact polynomial factorization of `inverseCoefficient` for three conjugate pairs. -/
private lemma inverseCoefficient_mkPairs_three (a b : Fin 3 → ℝ) :
    inverseCoefficient (mkPairs a (fun l => b l)) 0 =
        ⟨4 * a 0 * rescaledPairRe a b 1 0 1 2, -4 * a 0 ^ 2 * rescaledPairIm a b 1 0 1 2⟩ ∧
      inverseCoefficient (mkPairs a (fun l => b l)) 2 =
        ⟨4 * a 1 * rescaledPairRe a b 1 1 0 2, -4 * a 1 ^ 2 * rescaledPairIm a b 1 1 0 2⟩ ∧
      inverseCoefficient (mkPairs a (fun l => b l)) 4 =
        ⟨4 * a 2 * rescaledPairRe a b 1 2 0 1, -4 * a 2 ^ 2 * rescaledPairIm a b 1 2 0 1⟩ := by
  have hprod : ∀ i : Fin 6, ∀ f : Fin 6 → ℂ,
      (∏ j ∈ Finset.univ.erase i, f j) =
        ∏ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)).erase i, f j := fun _ _ => rfl
  have hm0 : mkPairs a b 0 = ⟨a 0, b 0⟩ := rfl
  have hm1 : mkPairs a b 1 = ⟨a 0, -b 0⟩ := rfl
  have hm2 : mkPairs a b 2 = ⟨a 1, b 1⟩ := rfl
  have hm3 : mkPairs a b 3 = ⟨a 1, -b 1⟩ := rfl
  have hm4 : mkPairs a b 4 = ⟨a 2, b 2⟩ := rfl
  have hm5 : mkPairs a b 5 = ⟨a 2, -b 2⟩ := rfl
  have hpair : ∀ (ar ai br bi : ℝ),
      ((⟨br, bi⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) *
        ((⟨br, -bi⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) =
        ⟨(ai ^ 2 - bi ^ 2 + (br ^ 2 - ar ^ 2)) ^ 2 + 4 * (br ^ 2 * bi ^ 2 - ar ^ 2 * ai ^ 2),
          -4 * ar * ai * (ai ^ 2 - bi ^ 2 + (br ^ 2 - ar ^ 2))⟩ := by
    intro ar ai br bi
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]; ring
  have hself : ∀ (ar ai : ℝ),
      (⟨ar, ai⟩ : ℂ) * ((⟨ar, -ai⟩ : ℂ) ^ 2 - (⟨ar, ai⟩ : ℂ) ^ 2) =
        ⟨4 * ar * ai ^ 2, -4 * ar ^ 2 * ai⟩ := by
    intro ar ai
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · have herase : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 0, b 0⟩ : ℂ) *
        (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            (((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
              (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
                ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2))))) =
        ((⟨a 0, b 0⟩ : ℂ) * ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) *
          (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2) *
            ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 0, b 0⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · have herase : (Finset.univ.erase (2 : Fin 6)) = {3, 0, 1, 4, 5} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 1, b 1⟩ : ℂ) *
        (((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
              (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
                ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2))))) =
        ((⟨a 1, b 1⟩ : ℂ) * ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) *
          (((⟨a 2, b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2) *
            ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 1, b 1⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring
  · have herase : (Finset.univ.erase (4 : Fin 6)) = {5, 0, 1, 2, 3} := by
      ext j; fin_cases j <;> simp
    unfold inverseCoefficient rescaledPairRe rescaledPairIm
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, hm0, hm1, hm2, hm3, hm4, hm5]
    have hcalc : (⟨a 2, b 2⟩ : ℂ) *
        (((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            (((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
              (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
                ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2))))) =
        ((⟨a 2, b 2⟩ : ℂ) * ((⟨a 2, -b 2⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) *
          (((⟨a 0, b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            ((⟨a 0, -b 0⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) *
          (((⟨a 1, b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2) *
            ((⟨a 1, -b 1⟩ : ℂ) ^ 2 - (⟨a 2, b 2⟩ : ℂ) ^ 2)) := by ring
    rw [hcalc, hself, hpair, hpair]
    apply Complex.ext
    · simp; ring
    · simp; ring

private lemma rescaledPair_scale (a b : Fin 3 → ℝ) {ε : ℝ} (hε : ε ≠ 0) (l j₁ j₂ : Fin 3) :
    rescaledPairRe a (fun k => b k / ε) 1 l j₁ j₂ = ε⁻¹ ^ 10 * rescaledPairRe a b ε l j₁ j₂ ∧
      rescaledPairIm a (fun k => b k / ε) 1 l j₁ j₂ = ε⁻¹ ^ 9 * rescaledPairIm a b ε l j₁ j₂ := by
  unfold rescaledPairRe rescaledPairIm
  constructor <;> field_simp [hε]

/-- The smooth polynomial rescaled map `F_a : R x (Fin 6 -> R) -> (Fin 6 -> R)` for the `(6, 3)`
imaginary-axis equilibrium, with unknowns `(b_1, b_2, b'_0, b'_1, b'_2, sigma)` and `b_0 = 1`. -/
private def sixThreeMap (a : Fin 3 → ℝ) (p : ℝ × (Fin 6 → ℝ)) : Fin 6 → ℝ :=
  let ε := p.1
  let x := p.2
  let b : Fin 3 → ℝ := ![1, x 0, x 1]
  let b' : Fin 3 → ℝ := ![x 2, x 3, x 4]
  let σ := x 5
  ![rescaledPairRe a b ε 0 1 2 - σ * rescaledPairRe a b' ε 0 1 2,
    rescaledPairRe a b ε 1 0 2 - σ * rescaledPairRe a b' ε 1 0 2,
    rescaledPairRe a b ε 2 0 1 - σ * rescaledPairRe a b' ε 2 0 1,
    rescaledPairIm a b ε 0 1 2 - σ * rescaledPairIm a b' ε 0 1 2,
    rescaledPairIm a b ε 1 0 2 - σ * rescaledPairIm a b' ε 1 0 2,
    rescaledPairIm a b ε 2 0 1 - σ * rescaledPairIm a b' ε 2 0 1]

/-- The explicit closed-form critical-transposition equilibrium
`((sqrt 6 + 1) / sqrt 19, (sqrt 6 - 1) / sqrt 19, 1, (sqrt 6 - 1) / sqrt 19,
(sqrt 6 + 1) / sqrt 19, 1)` of the `(p, m) = (6, 3)` limiting logarithmic potential. -/
private noncomputable def sixThreeBase : Fin 6 → ℝ :=
  ![(Real.sqrt 6 + 1) / Real.sqrt 19,
    (Real.sqrt 6 - 1) / Real.sqrt 19,
    1,
    (Real.sqrt 6 - 1) / Real.sqrt 19,
    (Real.sqrt 6 + 1) / Real.sqrt 19,
    1]

private lemma sixThreeMap_contDiff (a : Fin 3 → ℝ) : ContDiff ℝ ⊤ (sixThreeMap a) := by
  rw [contDiff_pi]
  intro i
  have hb : ∀ k : Fin 3,
      ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => (![1, p.2 0, p.2 1] : Fin 3 → ℝ) k) := by
    intro k
    fin_cases k
    · exact contDiff_const
    · exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  have hb' : ∀ k : Fin 3,
      ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => (![p.2 2, p.2 3, p.2 4] : Fin 3 → ℝ) k) := by
    intro k
    fin_cases k
    · exact (contDiff_apply ℝ ℝ 2).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 3).comp contDiff_snd
    · exact (contDiff_apply ℝ ℝ 4).comp contDiff_snd
  have hσ : ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => p.2 5) :=
    (contDiff_apply ℝ ℝ 5).comp contDiff_snd
  have hre : ∀ (f : (ℝ × (Fin 6 → ℝ)) → Fin 3 → ℝ), (∀ k, ContDiff ℝ ⊤ (fun p => f p k)) →
      ∀ l j₁ j₂, ContDiff ℝ ⊤ (fun p => rescaledPairRe a (f p) p.1 l j₁ j₂) := by
    intro f hf l j₁ j₂
    unfold rescaledPairRe
    fun_prop
  have him : ∀ (f : (ℝ × (Fin 6 → ℝ)) → Fin 3 → ℝ), (∀ k, ContDiff ℝ ⊤ (fun p => f p k)) →
      ∀ l j₁ j₂, ContDiff ℝ ⊤ (fun p => rescaledPairIm a (f p) p.1 l j₁ j₂) := by
    intro f hf l j₁ j₂
    unfold rescaledPairIm
    fun_prop
  fin_cases i
  · exact (hre _ hb 0 1 2).sub (hσ.mul (hre _ hb' 0 1 2))
  · exact (hre _ hb 1 0 2).sub (hσ.mul (hre _ hb' 1 0 2))
  · exact (hre _ hb 2 0 1).sub (hσ.mul (hre _ hb' 2 0 1))
  · exact (him _ hb 0 1 2).sub (hσ.mul (him _ hb' 0 1 2))
  · exact (him _ hb 1 0 2).sub (hσ.mul (him _ hb' 1 0 2))
  · exact (him _ hb 2 0 1).sub (hσ.mul (him _ hb' 2 0 1))

/-- Exact directional derivatives of the `m = 3` limiting polynomials `Phi_0` and `Phi_0 * Psi_0`
along a perturbation `v` at a point `b`. -/
private def phiZero (x y z : ℝ) : ℝ := x ^ 2 * (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 - z ^ 2) ^ 2

/-- Limiting polynomial `Phi_0 * Psi_0` at `(x, y, z)`. -/
private def chiZero (x y z : ℝ) : ℝ :=
  x * (x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) *
    ((x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) + 4 * x ^ 2 * (x ^ 2 - z ^ 2) +
      4 * x ^ 2 * (x ^ 2 - y ^ 2))

/-- Directional derivative of `phiZero` at `(x, y, z)` along `(dx, dy, dz)`. -/
private def dPhiZero (x y z dx dy dz : ℝ) : ℝ :=
  2 * x * (x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) *
    ((x ^ 2 - y ^ 2) * (x ^ 2 - z ^ 2) * dx +
      2 * x * (x ^ 2 - z ^ 2) * (x * dx - y * dy) +
      2 * x * (x ^ 2 - y ^ 2) * (x * dx - z * dz))

/-- Directional derivative of `chiZero` at `(x, y, z)` along `(dx, dy, dz)`. -/
private def dChiZero (x y z dx dy dz : ℝ) : ℝ :=
  let u := x ^ 2 - y ^ 2
  let w := x ^ 2 - z ^ 2
  let du := 2 * (x * dx - y * dy)
  let dw := 2 * (x * dx - z * dz)
  let S := u * w + 4 * x ^ 2 * w + 4 * x ^ 2 * u
  let dS := du * w + u * dw + 8 * x * dx * (w + u) + 4 * x ^ 2 * (dw + du)
  (dx * u * w + x * du * w + x * u * dw) * S + x * u * w * dS

private lemma hasDerivAt_phiZero {f g h : ℝ → ℝ} {fx gx hx df dg dh : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (hh : HasDerivAt h dh 0)
    (hfx : f 0 = fx) (hgx : g 0 = gx) (hhx : h 0 = hx) :
    HasDerivAt (fun t => phiZero (f t) (g t) (h t)) (dPhiZero fx gx hx df dg dh) 0 := by
  unfold phiZero dPhiZero
  have hu : HasDerivAt (fun t => f t ^ 2 - g t ^ 2) (2 * (fx * df - gx * dg)) 0 := by
    have h0 := (hf.pow 2).sub (hg.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * g 0 ^ (2 - 1) * dg =
        2 * (fx * df - gx * dg) := by rw [hfx, hgx]; push_cast; ring
    exact he ▸ h0
  have hw : HasDerivAt (fun t => f t ^ 2 - h t ^ 2) (2 * (fx * df - hx * dh)) 0 := by
    have h0 := (hf.pow 2).sub (hh.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * h 0 ^ (2 - 1) * dh =
        2 * (fx * df - hx * dh) := by rw [hfx, hhx]; push_cast; ring
    exact he ▸ h0
  have hraw := ((hf.pow 2).mul (hu.pow 2)).mul (hw.pow 2)
  have heq : (((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df * ((f 0 ^ 2 - g 0 ^ 2) ^ 2) +
        f 0 ^ 2 * (((2 : ℕ) : ℝ) * (f 0 ^ 2 - g 0 ^ 2) ^ (2 - 1) *
          (2 * (fx * df - gx * dg)))) * ((f 0 ^ 2 - h 0 ^ 2) ^ 2) +
      f 0 ^ 2 * (f 0 ^ 2 - g 0 ^ 2) ^ 2 *
        (((2 : ℕ) : ℝ) * (f 0 ^ 2 - h 0 ^ 2) ^ (2 - 1) * (2 * (fx * df - hx * dh))) =
      2 * fx * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) *
        ((fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) * df +
          2 * fx * (fx ^ 2 - hx ^ 2) * (fx * df - gx * dg) +
          2 * fx * (fx ^ 2 - gx ^ 2) * (fx * df - hx * dh)) := by
    rw [hfx, hgx, hhx]; push_cast; ring
  exact heq ▸ hraw

private lemma hasDerivAt_chiZero {f g h : ℝ → ℝ} {fx gx hx df dg dh : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) (hh : HasDerivAt h dh 0)
    (hfx : f 0 = fx) (hgx : g 0 = gx) (hhx : h 0 = hx) :
    HasDerivAt (fun t => chiZero (f t) (g t) (h t)) (dChiZero fx gx hx df dg dh) 0 := by
  unfold chiZero dChiZero
  have hu : HasDerivAt (fun t => f t ^ 2 - g t ^ 2) (2 * (fx * df - gx * dg)) 0 := by
    have h0 := (hf.pow 2).sub (hg.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * g 0 ^ (2 - 1) * dg =
        2 * (fx * df - gx * dg) := by rw [hfx, hgx]; push_cast; ring
    exact he ▸ h0
  have hw : HasDerivAt (fun t => f t ^ 2 - h t ^ 2) (2 * (fx * df - hx * dh)) 0 := by
    have h0 := (hf.pow 2).sub (hh.pow 2)
    have he : ((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df - ((2 : ℕ) : ℝ) * h 0 ^ (2 - 1) * dh =
        2 * (fx * df - hx * dh) := by rw [hfx, hhx]; push_cast; ring
    exact he ▸ h0
  have hf2 : HasDerivAt (fun t => 4 * f t ^ 2) (8 * fx * df) 0 := by
    have hp := (hf.pow 2).const_mul 4
    have he : 4 * (((2 : ℕ) : ℝ) * f 0 ^ (2 - 1) * df) = 8 * fx * df := by
      rw [hfx]; push_cast; ring
    exact he ▸ hp
  have hP : HasDerivAt (fun t => f t * (f t ^ 2 - g t ^ 2) * (f t ^ 2 - h t ^ 2))
      (df * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) +
        fx * (2 * (fx * df - gx * dg)) * (fx ^ 2 - hx ^ 2) +
        fx * (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh))) 0 := by
    have hraw := (hf.mul hu).mul hw
    have he : (df * (f 0 ^ 2 - g 0 ^ 2) + f 0 * (2 * (fx * df - gx * dg))) *
          (f 0 ^ 2 - h 0 ^ 2) +
        f 0 * (f 0 ^ 2 - g 0 ^ 2) * (2 * (fx * df - hx * dh)) =
        df * (fx ^ 2 - gx ^ 2) * (fx ^ 2 - hx ^ 2) +
          fx * (2 * (fx * df - gx * dg)) * (fx ^ 2 - hx ^ 2) +
          fx * (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) := by
      rw [hfx, hgx, hhx]; ring
    exact he ▸ hraw
  have hS : HasDerivAt (fun t => (f t ^ 2 - g t ^ 2) * (f t ^ 2 - h t ^ 2) +
        4 * f t ^ 2 * (f t ^ 2 - h t ^ 2) + 4 * f t ^ 2 * (f t ^ 2 - g t ^ 2))
      (2 * (fx * df - gx * dg) * (fx ^ 2 - hx ^ 2) +
        (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) +
        8 * fx * df * (fx ^ 2 - hx ^ 2 + (fx ^ 2 - gx ^ 2)) +
        4 * fx ^ 2 * (2 * (fx * df - hx * dh) + 2 * (fx * df - gx * dg))) 0 := by
    have hraw := ((hu.mul hw).add (hf2.mul hw)).add (hf2.mul hu)
    have he : 2 * (fx * df - gx * dg) * (f 0 ^ 2 - h 0 ^ 2) +
          (f 0 ^ 2 - g 0 ^ 2) * (2 * (fx * df - hx * dh)) +
          (8 * fx * df * (f 0 ^ 2 - h 0 ^ 2) +
            4 * f 0 ^ 2 * (2 * (fx * df - hx * dh))) +
          (8 * fx * df * (f 0 ^ 2 - g 0 ^ 2) +
            4 * f 0 ^ 2 * (2 * (fx * df - gx * dg))) =
        2 * (fx * df - gx * dg) * (fx ^ 2 - hx ^ 2) +
          (fx ^ 2 - gx ^ 2) * (2 * (fx * df - hx * dh)) +
          8 * fx * df * (fx ^ 2 - hx ^ 2 + (fx ^ 2 - gx ^ 2)) +
          4 * fx ^ 2 * (2 * (fx * df - hx * dh) + 2 * (fx * df - gx * dg)) := by
      rw [hfx, hgx, hhx]; ring
    exact he ▸ hraw
  have hraw := hP.mul hS
  rw [hfx, hgx, hhx] at hraw
  exact hraw

/-- Exact normalized derivative evaluations of `phiZero` and `chiZero` at the equilibrium
`(1, (sqrt 6 + 1) / sqrt 19, (sqrt 6 - 1) / sqrt 19)`. -/
private lemma sixThree_deriv_eval :
    let s6 := Real.sqrt 6
    let s19 := Real.sqrt 19
    let β₁ := (s6 + 1) / s19
    let β₂ := (s6 - 1) / s19
    (∀ dx dy dz : ℝ, (130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz =
      (86 / 5) * dx + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dy +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz =
      (38 / 5 + (19 / 15) * s6) * dy + (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx +
        (-s19 + (1 / 6) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz =
      (38 / 5 - (19 / 15) * s6) * dy + (s19 + (1 / 6) * (s6 * s19)) * dz +
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx) ∧
    (∀ dx dy dz : ℝ,
      (130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ dx dy dz -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz) =
      -(3989 / 75) * dx + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dz) ∧
    (∀ dx dy dz : ℝ,
      (2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ dx dy dz +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz) =
      ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (-(12749 / 300) - (171 / 25) * s6) * dx + (95 / 12) * dz) ∧
    (∀ dx dy dz : ℝ,
      (2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ dx dy dz +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz) =
      (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * dy +
        (95 / 12) * dz + (-(12749 / 300) + (171 / 25) * s6) * dx) := by
  intro s6 s19 β₁ β₂
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by linear_combination s6 * hs6_sq
  have hs6_4 : s6 ^ 4 = 36 := by linear_combination (s6 ^ 2 + 6) * hs6_sq
  have hs6_5 : s6 ^ 5 = 36 * s6 := by linear_combination s6 * hs6_4
  have hβ₁ : β₁ = (s6 * s19 + s19) / 19 := by
    dsimp [β₁]; rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 + 1) * hs19_sq
  have hβ₂ : β₂ = (s6 * s19 - s19) / 19 := by
    dsimp [β₂]; rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 - 1) * hs19_sq
  have hu1 : β₁ ^ 2 = (7 + 2 * s6) / 19 := by
    rw [hβ₁]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hu2 : β₂ ^ 2 = (7 - 2 * s6) / 19 := by
    rw [hβ₂]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hP0 : ∀ dx dy dz : ℝ, (130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ dx dy dz =
      (86 / 5) * dx + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dy +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * dz := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_4, hs6_3, hs6_sq]; ring
  have hP1 : ∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ dx dy dz =
      (38 / 5 + (19 / 15) * s6) * dy + (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx +
        (-s19 + (1 / 6) * (s6 * s19)) * dz := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]
    have hs6_6 : s6 ^ 6 = 216 := by linear_combination s6 ^ 2 * hs6_4 + 36 * hs6_sq
    have h19_3 : s19 ^ 3 = 19 * s19 := by linear_combination s19 * hs19_sq
    ring_nf; simp only [hs6_6, hs6_5, hs6_4, hs6_3, hs6_sq, h19_3, hs19_sq]; ring
  have hP2 : ∀ dx dy dz : ℝ, (2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ dx dy dz =
      (38 / 5 - (19 / 15) * s6) * dy + (s19 + (1 / 6) * (s6 * s19)) * dz +
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * dx := by
    intro dx dy dz; unfold dPhiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]
    have hs6_6 : s6 ^ 6 = 216 := by linear_combination s6 ^ 2 * hs6_4 + 36 * hs6_sq
    have h19_3 : s19 ^ 3 = 19 * s19 := by linear_combination s19 * hs19_sq
    ring_nf; simp only [hs6_6, hs6_5, hs6_4, hs6_3, hs6_sq, h19_3, hs19_sq]; ring
  refine ⟨hP0, hP1, hP2, fun dx dy dz => ?_, fun dx dy dz => ?_, fun dx dy dz => ?_⟩
  · rw [hP0]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_4, hs6_3, hs6_sq]; ring
  · rw [hP1]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq, hs19_sq]; ring
  · rw [hP2]; unfold dChiZero; simp only [one_pow, one_mul, hu1, hu2]
    rw [hβ₁, hβ₂]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq, hs19_sq]; ring

/-- Rational block-diagonal elimination for the `6 x 6` vertical Jacobian of `sixThreeMap`. -/
private lemma sixThree_linear_solve (v : Fin 6 → ℝ) :
    let s6 := Real.sqrt 6
    let s19 := Real.sqrt 19
    (86 / 5) * (-v 2) + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 0 - v 4) +
        ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 1 - v 3) - v 5 = 0 →
    (38 / 5 - (19 / 15) * s6) * (-v 2) +
        (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 0 + (-s19 + (1 / 6) * (s6 * s19)) * v 1 -
        ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 3 - (s19 + (1 / 6) * (s6 * s19)) * v 4 -
        v 5 = 0 →
    (38 / 5 + (19 / 15) * s6) * (-v 2) +
        (s19 + (1 / 6) * (s6 * s19)) * v 0 + ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 1 -
        (-s19 + (1 / 6) * (s6 * s19)) * v 3 - (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 4 -
        v 5 = 0 →
    -(3989 / 75) * (-v 2) + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 0 - v 4) +
        (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 1 - v 3) = 0 →
    (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
        (-(12749 / 300) - (171 / 25) * s6) * v 0 + (95 / 12) * v 1 -
        (-(12749 / 300) + (171 / 25) * s6) * v 3 - (95 / 12) * v 4 = 0 →
    ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
        (95 / 12) * v 0 + (-(12749 / 300) + (171 / 25) * s6) * v 1 -
        (95 / 12) * v 3 - (-(12749 / 300) - (171 / 25) * s6) * v 4 = 0 →
    v = 0 := by
  intro s6 s19 hA0 hA1 hA2 hB0 hB1 hB2
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have h114 : (s6 * s19) ^ 2 = 114 := by rw [mul_pow, hs6_sq, hs19_sq]; norm_num
  let p0 : ℝ := -v 2
  let p1 : ℝ := v 0 - v 4
  let p2 : ℝ := v 1 - v 3
  let q1 : ℝ := s19 * (p1 - p2)
  let q2 : ℝ := s6 * s19 * (p1 + p2)
  have hr1 : (96 / 5) * p0 - (12 / 5) * q1 - (6 / 5) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]; linear_combination 2 * hA0 - hA1 - hA2
  have hr2 : -(3989 / 75) * p0 + (361 / 75) * q1 + (57 / 25) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]; linear_combination hB0
  have hr3 : (12996 / 25) * p0 - (1026 / 25) * q1 - (1729 / 50) * q2 = 0 := by
    dsimp [p0, p1, p2, q1, q2]
    linear_combination (s6 * s19) * (hB1 + hB2) - (114 / 25) * (-v 2) * h114 +
      (171 / 25) * s19 * (v 0 - v 4 - (v 1 - v 3)) * hs6_sq
  have hp0 : p0 = 0 := by linarith only [hr1, hr2, hr3]
  have hq1 : q1 = 0 := by linarith only [hr1, hr2, hr3]
  have hq2 : q2 = 0 := by linarith only [hr1, hr2, hr3]
  have hv2 : v 2 = 0 := by change -v 2 = 0 at hp0; linarith only [hp0]
  have hp_diff : v 0 - v 4 - (v 1 - v 3) = 0 := (mul_eq_zero.mp hq1).resolve_left hs19_pos.ne'
  have hp_sum : v 0 - v 4 + (v 1 - v 3) = 0 :=
    (mul_eq_zero.mp hq2).resolve_left (mul_ne_zero hs6_pos.ne' hs19_pos.ne')
  have hv4 : v 4 = v 0 := by linarith only [hp_diff, hp_sum]
  have hv3 : v 3 = v 1 := by linarith only [hp_diff, hp_sum]
  have hv5 : v 5 = 0 := by
    have h0' : (86 / 5) * (-v 2) - v 5 = 0 := by
      rw [hv3, hv4] at hA0; ring_nf at hA0 ⊢; exact hA0
    rw [hv2] at h0'; linarith only [h0']
  let r1 : ℝ := s19 * (v 0 + v 1)
  let r2 : ℝ := s6 * s19 * (v 0 - v 1)
  have hs1 : -(6 / 5) * r1 - (1 / 15) * r2 = 0 := by
    rw [hv2, hv3, hv4, hv5] at hA1; dsimp [r1, r2]; linear_combination hA1
  have hs2 : -(1026 / 25) * r1 - (3781 / 75) * r2 = 0 := by
    rw [hv2, hv3, hv4] at hB1; dsimp [r1, r2]
    linear_combination (s6 * s19) * hB1 + (171 / 25) * s19 * (v 0 + v 1) * hs6_sq
  have hr1z : r1 = 0 := by linarith only [hs1, hs2]
  have hr2z : r2 = 0 := by linarith only [hs1, hs2]
  have hv_sum : v 0 + v 1 = 0 := (mul_eq_zero.mp hr1z).resolve_left hs19_pos.ne'
  have hv_diff : v 0 - v 1 = 0 :=
    (mul_eq_zero.mp hr2z).resolve_left (mul_ne_zero hs6_pos.ne' hs19_pos.ne')
  have hv0 : v 0 = 0 := by linarith only [hv_sum, hv_diff]
  have hv1 : v 1 = 0 := by linarith only [hv_sum, hv_diff]
  ext ⟨k, hk⟩
  match k with
  | 0 => exact hv0
  | 1 => exact hv1
  | 2 => exact hv2
  | 3 => exact hv3.trans hv1
  | 4 => exact hv4.trans hv0
  | 5 => exact hv5
  | n + 6 => omega

/-- Vanishing of `sixThreeMap a` at `(0, sixThreeBase)` and non-singularity of its `6 x 6`
vertical Jacobian (whose normalized determinant equals `7594065312 / 3125 != 0`). -/
private lemma sixThreeMap_zero_and_injective (a : Fin 3 → ℝ) :
    sixThreeMap a (0, sixThreeBase) = 0 ∧
      Function.Injective (fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase) := by
  let s6 : ℝ := Real.sqrt 6
  let s19 : ℝ := Real.sqrt 19
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs19_pos : 0 < s19 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs19_sq : s19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hs6_3 : s6 ^ 3 = 6 * s6 := by linear_combination s6 * hs6_sq
  have hs6_4 : s6 ^ 4 = 36 := by linear_combination (s6 ^ 2 + 6) * hs6_sq
  have hs6_5 : s6 ^ 5 = 36 * s6 := by linear_combination s6 * hs6_4
  let β₁ : ℝ := (s6 + 1) / s19
  let β₂ : ℝ := (s6 - 1) / s19
  have hβ₁ : β₁ = (s6 * s19 + s19) / 19 := by
    dsimp [β₁]
    rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 + 1) * hs19_sq
  have hβ₂ : β₂ = (s6 * s19 - s19) / 19 := by
    dsimp [β₂]
    rw [div_eq_div_iff hs19_pos.ne' (by norm_num)]
    linear_combination -(s6 - 1) * hs19_sq
  have hre0 : ∀ b : Fin 3 → ℝ, ∀ l j₁ j₂,
      rescaledPairRe a b 0 l j₁ j₂ = phiZero (b l) (b j₁) (b j₂) := by
    intro b l j₁ j₂; unfold rescaledPairRe phiZero; ring
  have him0 : ∀ b : Fin 3 → ℝ, ∀ l j₁ j₂,
      rescaledPairIm a b 0 l j₁ j₂ = chiZero (b l) (b j₁) (b j₂) := by
    intro b l j₁ j₂; unfold rescaledPairIm chiZero; ring
  have hu1 : β₁ ^ 2 = (7 + 2 * s6) / 19 := by
    rw [hβ₁]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hu2 : β₂ ^ 2 = (7 - 2 * s6) / 19 := by
    rw [hβ₂]; ring_nf; simp only [hs6_sq, hs19_sq]; ring
  have hphi0 : phiZero 1 β₁ β₂ = 14400 / 130321 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_4, hs6_sq]; ring
  have hphi1 : phiZero β₁ 1 β₂ = 57600 / 2476099 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hphi2 : phiZero β₂ 1 β₁ = 57600 / 2476099 := by
    unfold phiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hchi0 : chiZero 1 β₁ β₂ = 233280 / 130321 := by
    unfold chiZero; rw [hu1, hu2]; ring_nf; simp only [hs6_4, hs6_sq]; ring
  have hchi1 : chiZero β₁ 1 β₂ = -(5760 / 2476099) * (s6 * s19) := by
    unfold chiZero; rw [hu1, hu2]; rw [hβ₁]
    ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hchi2 : chiZero β₂ 1 β₁ = -(5760 / 2476099) * (s6 * s19) := by
    unfold chiZero; rw [hu1, hu2]; rw [hβ₂]
    ring_nf; simp only [hs6_5, hs6_4, hs6_3, hs6_sq]; ring
  have hzero : sixThreeMap a (0, sixThreeBase) = 0 := by
    ext i
    fin_cases i <;>
      simp only [sixThreeMap, sixThreeBase, hre0, him0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, one_mul]
    · change phiZero 1 β₁ β₂ - phiZero 1 β₂ β₁ = 0
      unfold phiZero; ring
    · change phiZero β₁ 1 β₂ - phiZero β₂ 1 β₁ = 0
      rw [hphi1, hphi2, sub_self]
    · change phiZero β₂ 1 β₁ - phiZero β₁ 1 β₂ = 0
      rw [hphi1, hphi2, sub_self]
    · change chiZero 1 β₁ β₂ - chiZero 1 β₂ β₁ = 0
      unfold chiZero; ring
    · change chiZero β₁ 1 β₂ - chiZero β₂ 1 β₁ = 0
      rw [hchi1, hchi2, sub_self]
    · change chiZero β₂ 1 β₁ - chiZero β₁ 1 β₂ = 0
      rw [hchi1, hchi2, sub_self]
  refine ⟨hzero, ?_⟩
  -- Prove injectivity of the vertical Jacobian at sixThreeBase.
  have hdiff : DifferentiableAt ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase :=
    (((sixThreeMap_contDiff a).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp
      sixThreeBase (hasFDerivAt_prodMk_right (0 : ℝ) sixThreeBase).differentiableAt
  intro v₁ v₂ hfv
  let v : Fin 6 → ℝ := v₁ - v₂
  have hfv0 : fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase v = 0 := by
    simp [v, map_sub, hfv]
  have hdir : ∀ i : Fin 6,
      HasDerivAt (fun t : ℝ => sixThreeMap a (0, sixThreeBase + t • v) i) 0 0 := by
    intro i
    have hcurve : HasDerivAt (fun t : ℝ => sixThreeBase + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add sixThreeBase
    have hdiff' : HasFDerivAt (fun x => sixThreeMap a (0, x))
        (fderiv ℝ (fun x => sixThreeMap a (0, x)) sixThreeBase) (sixThreeBase + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := hdiff'.comp_hasDerivAt (0 : ℝ) hcurve
    have hi := (hasDerivAt_pi.mp hcomp) i
    simpa [hfv0] using hi
  have hlin : ∀ k : Fin 6, HasDerivAt (fun t : ℝ => sixThreeBase k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (sixThreeBase k)
  have hc1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have hsub_phi : ∀ (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃ : ℝ),
      HasDerivAt f₁ df₁ 0 → HasDerivAt f₂ df₂ 0 → HasDerivAt f₃ df₃ 0 →
      HasDerivAt g₁ dg₁ 0 → HasDerivAt g₂ dg₂ 0 → HasDerivAt g₃ dg₃ 0 →
      f₁ 0 = x₁ → f₂ 0 = x₂ → f₃ 0 = x₃ → g₁ 0 = y₁ → g₂ 0 = y₂ → g₃ 0 = y₃ →
      HasDerivAt (fun t => phiZero (f₁ t) (f₂ t) (f₃ t) -
          (sixThreeBase 5 + t * v 5) * phiZero (g₁ t) (g₂ t) (g₃ t))
        (dPhiZero x₁ x₂ x₃ df₁ df₂ df₃ - v 5 * phiZero y₁ y₂ y₃ -
          dPhiZero y₁ y₂ y₃ dg₁ dg₂ dg₃) 0 := by
    intro f₁ f₂ f₃ g₁ g₂ g₃ x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃
      hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ hx₁ hx₂ hx₃ hy₁ hy₂ hy₃
    have hA := hasDerivAt_phiZero hf₁ hf₂ hf₃ hx₁ hx₂ hx₃
    have hB := hasDerivAt_phiZero hg₁ hg₂ hg₃ hy₁ hy₂ hy₃
    have hraw := hA.sub ((hlin 5).mul hB)
    have h5 : sixThreeBase 5 = 1 := rfl
    rw [h5, zero_mul, add_zero, one_mul, hy₁, hy₂, hy₃, ← sub_sub] at hraw
    exact hraw
  have hsub_chi : ∀ (f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃ : ℝ),
      HasDerivAt f₁ df₁ 0 → HasDerivAt f₂ df₂ 0 → HasDerivAt f₃ df₃ 0 →
      HasDerivAt g₁ dg₁ 0 → HasDerivAt g₂ dg₂ 0 → HasDerivAt g₃ dg₃ 0 →
      f₁ 0 = x₁ → f₂ 0 = x₂ → f₃ 0 = x₃ → g₁ 0 = y₁ → g₂ 0 = y₂ → g₃ 0 = y₃ →
      HasDerivAt (fun t => chiZero (f₁ t) (f₂ t) (f₃ t) -
          (sixThreeBase 5 + t * v 5) * chiZero (g₁ t) (g₂ t) (g₃ t))
        (dChiZero x₁ x₂ x₃ df₁ df₂ df₃ - v 5 * chiZero y₁ y₂ y₃ -
          dChiZero y₁ y₂ y₃ dg₁ dg₂ dg₃) 0 := by
    intro f₁ f₂ f₃ g₁ g₂ g₃ x₁ x₂ x₃ y₁ y₂ y₃ df₁ df₂ df₃ dg₁ dg₂ dg₃
      hf₁ hf₂ hf₃ hg₁ hg₂ hg₃ hx₁ hx₂ hx₃ hy₁ hy₂ hy₃
    have hA := hasDerivAt_chiZero hf₁ hf₂ hf₃ hx₁ hx₂ hx₃
    have hB := hasDerivAt_chiZero hg₁ hg₂ hg₃ hy₁ hy₂ hy₃
    have hraw := hA.sub ((hlin 5).mul hB)
    have h5 : sixThreeBase 5 = 1 := rfl
    rw [h5, zero_mul, add_zero, one_mul, hy₁, hy₂, hy₃, ← sub_sub] at hraw
    exact hraw
  have eq0 : dPhiZero 1 β₁ β₂ 0 (v 0) (v 1) - v 5 * phiZero 1 β₂ β₁ -
      dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = 0 :=
    (hsub_phi _ _ _ _ _ _ 1 β₁ β₂ 1 β₂ β₁ 0 (v 0) (v 1) (v 2) (v 3) (v 4)
      hc1 (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4)
      rfl (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 0)
  have eq1 : dPhiZero β₁ 1 β₂ (v 0) 0 (v 1) - v 5 * phiZero β₂ 1 β₁ -
      dPhiZero β₂ 1 β₁ (v 3) (v 2) (v 4) = 0 :=
    (hsub_phi _ _ _ _ _ _ β₁ 1 β₂ β₂ 1 β₁ (v 0) 0 (v 1) (v 3) (v 2) (v 4)
      (hlin 0) hc1 (hlin 1) (hlin 3) (hlin 2) (hlin 4)
      (by simp [sixThreeBase, β₁, s6, s19]) rfl (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₂, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 1)
  have eq2 : dPhiZero β₂ 1 β₁ (v 1) 0 (v 0) - v 5 * phiZero β₁ 1 β₂ -
      dPhiZero β₁ 1 β₂ (v 4) (v 2) (v 3) = 0 :=
    (hsub_phi _ _ _ _ _ _ β₂ 1 β₁ β₁ 1 β₂ (v 1) 0 (v 0) (v 4) (v 2) (v 3)
      (hlin 1) hc1 (hlin 0) (hlin 4) (hlin 2) (hlin 3)
      (by simp [sixThreeBase, β₂, s6, s19]) rfl (by simp [sixThreeBase, β₁, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₂, s6, s19])).unique (by
        simpa [sixThreeMap, hre0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 2)
  have eq3 : dChiZero 1 β₁ β₂ 0 (v 0) (v 1) - v 5 * chiZero 1 β₂ β₁ -
      dChiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = 0 :=
    (hsub_chi _ _ _ _ _ _ 1 β₁ β₂ 1 β₂ β₁ 0 (v 0) (v 1) (v 2) (v 3) (v 4)
      hc1 (hlin 0) (hlin 1) (hlin 2) (hlin 3) (hlin 4)
      rfl (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase]) (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 3)
  have eq4 : dChiZero β₁ 1 β₂ (v 0) 0 (v 1) - v 5 * chiZero β₂ 1 β₁ -
      dChiZero β₂ 1 β₁ (v 3) (v 2) (v 4) = 0 :=
    (hsub_chi _ _ _ _ _ _ β₁ 1 β₂ β₂ 1 β₁ (v 0) 0 (v 1) (v 3) (v 2) (v 4)
      (hlin 0) hc1 (hlin 1) (hlin 3) (hlin 2) (hlin 4)
      (by simp [sixThreeBase, β₁, s6, s19]) rfl (by simp [sixThreeBase, β₂, s6, s19])
      (by simp [sixThreeBase, β₂, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₁, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 4)
  have eq5 : dChiZero β₂ 1 β₁ (v 1) 0 (v 0) - v 5 * chiZero β₁ 1 β₂ -
      dChiZero β₁ 1 β₂ (v 4) (v 2) (v 3) = 0 :=
    (hsub_chi _ _ _ _ _ _ β₂ 1 β₁ β₁ 1 β₂ (v 1) 0 (v 0) (v 4) (v 2) (v 3)
      (hlin 1) hc1 (hlin 0) (hlin 4) (hlin 2) (hlin 3)
      (by simp [sixThreeBase, β₂, s6, s19]) rfl (by simp [sixThreeBase, β₁, s6, s19])
      (by simp [sixThreeBase, β₁, s6, s19]) (by simp [sixThreeBase])
      (by simp [sixThreeBase, β₂, s6, s19])).unique (by
        simpa [sixThreeMap, him0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hdir 5)
  -- Normalize dPhiZero and dChiZero into the exact A and B coefficients.
  obtain ⟨hdP0, hdP1, hdP2, hdB0, hdB1, hdB2⟩ := sixThree_deriv_eval
  -- Form the 6 normalized linear equations in v 0..v 5.
  have hphi0' : phiZero 1 β₂ β₁ = 14400 / 130321 := by
    rw [← hphi0]; unfold phiZero; ring
  have hchi0' : chiZero 1 β₂ β₁ = 233280 / 130321 := by
    rw [← hchi0]; unfold chiZero; ring
  have hA0 : (86 / 5) * (-v 2) + (-(4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 0 - v 4) +
      ((4 / 5) * s19 - (7 / 15) * (s6 * s19)) * (v 1 - v 3) - v 5 = 0 := by
    have h := congrArg ((130321 / 14400 : ℝ) * ·) eq0
    have hswap : dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dPhiZero; ring
    rw [mul_zero, mul_sub, mul_sub, hswap, hdP0, hdP0, hphi0'] at h
    linear_combination h
  have hA1 : (38 / 5 - (19 / 15) * s6) * (-v 2) +
      (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 0 + (-s19 + (1 / 6) * (s6 * s19)) * v 1 -
      ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 3 - (s19 + (1 / 6) * (s6 * s19)) * v 4 -
      v 5 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq1
    rw [mul_zero, mul_sub, mul_sub, hdP1, hdP2, hphi2] at h
    linear_combination h
  have hA2 : (38 / 5 + (19 / 15) * s6) * (-v 2) +
      (s19 + (1 / 6) * (s6 * s19)) * v 0 + ((1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 1 -
      (-s19 + (1 / 6) * (s6 * s19)) * v 3 - (-(1 / 5) * s19 + (1 / 10) * (s6 * s19)) * v 4 -
      v 5 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq2
    rw [mul_zero, mul_sub, mul_sub, hdP2, hdP1, hphi1] at h
    linear_combination h
  have hB0 : -(3989 / 75) * (-v 2) + ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 0 - v 4) +
      (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (v 1 - v 3) = 0 := by
    have h := congrArg ((130321 / 14400 : ℝ) * ·) eq3
    have h0 := congrArg ((130321 / 14400 : ℝ) * ·) eq0
    have hswapP : dPhiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dPhiZero; ring
    have hswapC : dChiZero 1 β₂ β₁ (v 2) (v 3) (v 4) = dChiZero 1 β₁ β₂ (v 2) (v 4) (v 3) := by
      unfold dChiZero; ring
    have hcomb : ((130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ 0 (v 0) (v 1) -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ 0 (v 0) (v 1))) -
      ((130321 / 14400 : ℝ) * dChiZero 1 β₁ β₂ (v 2) (v 4) (v 3) -
        (81 / 5) * ((130321 / 14400 : ℝ) * dPhiZero 1 β₁ β₂ (v 2) (v 4) (v 3))) = 0 := by
      rw [mul_zero, hswapC, mul_sub, mul_sub, hchi0'] at h
      rw [mul_zero, hswapP, mul_sub, mul_sub, hphi0'] at h0
      linear_combination h - (81 / 5) * h0
    rw [hdB0, hdB0] at hcomb
    linear_combination hcomb
  have hB1 : (-(361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
      (-(12749 / 300) - (171 / 25) * s6) * v 0 + (95 / 12) * v 1 -
      (-(12749 / 300) + (171 / 25) * s6) * v 3 - (95 / 12) * v 4 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq4
    have h0 := congrArg ((2476099 / 57600 : ℝ) * ·) eq1
    have hcomb : ((2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ (v 0) 0 (v 1) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ (v 0) 0 (v 1))) -
      ((2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ (v 3) (v 2) (v 4) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ (v 3) (v 2) (v 4))) = 0 := by
      rw [mul_zero, mul_sub, mul_sub, hchi2] at h
      rw [mul_zero, mul_sub, mul_sub, hphi2] at h0
      linear_combination h + (s6 * s19 / 10) * h0
    rw [hdB1, hdB2] at hcomb
    linear_combination hcomb
  have hB2 : ((361 / 75) * s19 + (57 / 25) * (s6 * s19)) * (-v 2) +
      (95 / 12) * v 0 + (-(12749 / 300) + (171 / 25) * s6) * v 1 -
      (95 / 12) * v 3 - (-(12749 / 300) - (171 / 25) * s6) * v 4 = 0 := by
    have h := congrArg ((2476099 / 57600 : ℝ) * ·) eq5
    have h0 := congrArg ((2476099 / 57600 : ℝ) * ·) eq2
    have hcomb : ((2476099 / 57600 : ℝ) * dChiZero β₂ 1 β₁ (v 1) 0 (v 0) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₂ 1 β₁ (v 1) 0 (v 0))) -
      ((2476099 / 57600 : ℝ) * dChiZero β₁ 1 β₂ (v 4) (v 2) (v 3) +
        (s6 * s19 / 10) * ((2476099 / 57600 : ℝ) * dPhiZero β₁ 1 β₂ (v 4) (v 2) (v 3))) = 0 := by
      rw [mul_zero, mul_sub, mul_sub, hchi1] at h
      rw [mul_zero, mul_sub, mul_sub, hphi1] at h0
      linear_combination h + (s6 * s19 / 10) * h0
    rw [hdB2, hdB1] at hcomb
    linear_combination hcomb
  exact sub_eq_zero.mp (sixThree_linear_solve v hA0 hA1 hA2 hB0 hB1 hB2)

/-- **Theorem 4 (Universal prescribed-real-parts counterexample family at `(p, m) = (6, 3)`)**:
for every triple of pairwise distinct negative real numbers `a_0, a_1, a_2 < 0`, there exists
`eps_0 > 0` such that for all `eps in (0, eps_0)` there exist distinct admissible tuples
`s, t : Fin 6 -> C` with pair real parts `a_0, a_1, a_2` and a positive real `sigma` satisfying
`inverseCoefficient s i = sigma * inverseCoefficient t i` for all `i`, with `sigma -> 1` and
`eps * Im(s), eps * Im(t)` converging to `(1, (sqrt 6 +- 1) / sqrt 19, (sqrt 6 -+ 1) / sqrt 19)`.
Consequently `Q_{s, t}(X) = C(sigma^{-1})` is a nonzero constant polynomial. -/
theorem prescribed_real_parts_counterexample_six_three (a : Fin 3 → ℝ)
    (ha_neg : ∀ l, a l < 0) (ha_inj : Function.Injective a) :
    ∃ (ε₀ : ℝ) (S T : ℝ → Fin 6 → ℂ) (σ : ℝ → ℝ),
      0 < ε₀ ∧
      Filter.Tendsto σ (𝓝[>] 0) (𝓝 1) ∧
      Filter.Tendsto (fun ε => ε * (S ε 2).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 + 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (S ε 4).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 - 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (T ε 2).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 - 1) / Real.sqrt 19)) ∧
      Filter.Tendsto (fun ε => ε * (T ε 4).im) (𝓝[>] 0)
        (𝓝 ((Real.sqrt 6 + 1) / Real.sqrt 19)) ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        Admissible 3 (S ε) ∧ Admissible 3 (T ε) ∧
        (∀ l : Fin 3, (S ε ⟨2 * l.val, Nat.mul_lt_mul_of_pos_left l.isLt Nat.zero_lt_two⟩).re =
          a l) ∧
        (∀ i : Fin 6, (S ε i).re = (T ε i).re) ∧
        S ε ≠ T ε ∧ 0 < σ ε ∧
        (∀ i : Fin 6, inverseCoefficient (S ε) i = (σ ε : ℂ) * inverseCoefficient (T ε) i) ∧
        substitutedNumerator (S ε) (T ε) = Polynomial.C (((σ ε : ℂ))⁻¹) := by
  obtain ⟨h0, hinj⟩ := sixThreeMap_zero_and_injective a
  obtain ⟨g, hg0, hg_cont, hg_zero, _⟩ := exists_implicit_curve
    (((sixThreeMap_contDiff a).contDiffAt).of_le le_top) h0 hinj
  have hs6_gt1 : 1 < Real.sqrt 6 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs19_pos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  have hβ₁_pos : 0 < (Real.sqrt 6 + 1) / Real.sqrt 19 := div_pos (by linarith) hs19_pos
  have hβ₂_pos : 0 < (Real.sqrt 6 - 1) / Real.sqrt 19 := div_pos (by linarith) hs19_pos
  have hβ_lt : (Real.sqrt 6 - 1) / Real.sqrt 19 < (Real.sqrt 6 + 1) / Real.sqrt 19 :=
    div_lt_div_of_pos_right (by linarith) hs19_pos
  have hc : ∀ k : Fin 6, ContinuousAt (fun ε => g ε k) 0 :=
    fun k => ContinuousAt.comp (g := fun x : Fin 6 → ℝ => x k) (continuousAt_apply k _) hg_cont
  have hpos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < g ε 0 ∧ 0 < g ε 1 ∧ 0 < g ε 2 ∧ 0 < g ε 3 ∧ 0 < g ε 4 ∧ 0 < g ε 5 ∧ g ε 3 < g ε 0 := by
    have h0p := (hc 0).eventually (Ioi_mem_nhds (show 0 < g 0 0 by rw [hg0]; exact hβ₁_pos))
    have h1p := (hc 1).eventually (Ioi_mem_nhds (show 0 < g 0 1 by rw [hg0]; exact hβ₂_pos))
    have h2p := (hc 2).eventually (Ioi_mem_nhds (show (0 : ℝ) < g 0 2 by simp [hg0, sixThreeBase]))
    have h3p := (hc 3).eventually (Ioi_mem_nhds (show 0 < g 0 3 by rw [hg0]; exact hβ₂_pos))
    have h4p := (hc 4).eventually (Ioi_mem_nhds (show 0 < g 0 4 by rw [hg0]; exact hβ₁_pos))
    have h5p := (hc 5).eventually (Ioi_mem_nhds (show (0 : ℝ) < g 0 5 by simp [hg0, sixThreeBase]))
    have hlt := ((hc 0).sub (hc 3)).eventually (Ioi_mem_nhds
      (show (0 : ℝ) < g 0 0 - g 0 3 by rw [hg0]; exact sub_pos.mpr hβ_lt))
    filter_upwards [h0p, h1p, h2p, h3p, h4p, h5p, hlt] with ε h0' h1' h2' h3' h4' h5' hlt'
    change 0 < g ε 0 - g ε 3 at hlt'
    exact ⟨h0', h1', h2', h3', h4', h5', by linarith⟩
  rcases Metric.eventually_nhds_iff.mp (hg_zero.and hpos_ev) with ⟨ε₀, hε₀, hball⟩
  let bs : ℝ → Fin 3 → ℝ := fun ε => ![1 / ε, g ε 0 / ε, g ε 1 / ε]
  let bt : ℝ → Fin 3 → ℝ := fun ε => ![g ε 2 / ε, g ε 3 / ε, g ε 4 / ε]
  let S : ℝ → Fin 6 → ℂ := fun ε => mkPairs a (bs ε)
  let T : ℝ → Fin 6 → ℂ := fun ε => mkPairs a (bt ε)
  let σ : ℝ → ℝ := fun ε => g ε 5
  have hmul_div : ∀ (f : ℝ → ℝ) (L : ℝ), ContinuousAt f 0 → f 0 = L →
      Filter.Tendsto (fun ε : ℝ => ε * (f ε / ε)) (𝓝[>] 0) (𝓝 L) := by
    intro f L hf hL
    have htend : Filter.Tendsto f (𝓝[>] 0) (𝓝 L) :=
      hL ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (mul_div_cancel₀ (f ε) hε.ne').symm
  refine ⟨ε₀, S, T, σ, hε₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : g 0 5 = 1 := by simp [hg0, sixThreeBase]
    exact h5 ▸ (hc 5).tendsto.mono_left nhdsWithin_le_nhds
  · exact hmul_div (fun ε => g ε 0) _ (hc 0) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 1) _ (hc 1) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 3) _ (hc 3) (by simp [hg0, sixThreeBase])
  · exact hmul_div (fun ε => g ε 4) _ (hc 4) (by simp [hg0, sixThreeBase])
  · intro ε hε_pos hε_lt
    have hdist : dist ε 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt
    obtain ⟨hF, hg0p, hg1p, hg2p, hg3p, hg4p, hg5p, hg30⟩ := hball hdist
    have hbs_pos : ∀ l : Fin 3, 0 < bs ε l := fun l => by
      fin_cases l <;> dsimp [bs]
      · exact div_pos zero_lt_one hε_pos
      · exact div_pos hg0p hε_pos
      · exact div_pos hg1p hε_pos
    have hbt_pos : ∀ l : Fin 3, 0 < bt ε l := fun l => by
      fin_cases l <;> dsimp [bt]
      · exact div_pos hg2p hε_pos
      · exact div_pos hg3p hε_pos
      · exact div_pos hg4p hε_pos
    have hS_adm : Admissible 3 (S ε) := admissible_mkPairs ha_neg ha_inj hbs_pos
    have hT_adm : Admissible 3 (T ε) := admissible_mkPairs ha_neg ha_inj hbt_pos
    have hST_ne : S ε ≠ T ε :=
      mkPairs_ne_of_ne (l := 1) (ne_of_gt (div_lt_div_of_pos_right hg30 hε_pos))
    have hrel : ∀ i : Fin 6,
        inverseCoefficient (S ε) i = (σ ε : ℂ) * inverseCoefficient (T ε) i := by
      refine inverseCoefficient_eq_of_even hS_adm hT_adm fun l => ?_
      obtain ⟨hs0, hs1, hs2⟩ := inverseCoefficient_mkPairs_three a (bs ε)
      obtain ⟨ht0, ht1, ht2⟩ := inverseCoefficient_mkPairs_three a (bt ε)
      let b0 : Fin 3 → ℝ := ![1, g ε 0, g ε 1]
      let b0' : Fin 3 → ℝ := ![g ε 2, g ε 3, g ε 4]
      have hbs_eq : bs ε = fun k => b0 k / ε := by ext k; fin_cases k <;> rfl
      have hbt_eq : bt ε = fun k => b0' k / ε := by ext k; fin_cases k <;> rfl
      have hF_coord : ∀ k : Fin 6, sixThreeMap a (ε, g ε) k = 0 :=
        fun k => congrFun hF k
      fin_cases l
      · change inverseCoefficient (S ε) 0 = (σ ε : ℂ) * inverseCoefficient (T ε) 0
        rw [hs0, ht0, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 0 1 2).1,
          (rescaledPair_scale a b0 hε_pos.ne' 0 1 2).2,
          (rescaledPair_scale a b0' hε_pos.ne' 0 1 2).1,
          (rescaledPair_scale a b0' hε_pos.ne' 0 1 2).2]
        have hr : rescaledPairRe a b0 ε 0 1 2 = σ ε * rescaledPairRe a b0' ε 0 1 2 :=
          sub_eq_zero.mp (hF_coord 0)
        have hi : rescaledPairIm a b0 ε 0 1 2 = σ ε * rescaledPairIm a b0' ε 0 1 2 :=
          sub_eq_zero.mp (hF_coord 3)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
      · change inverseCoefficient (S ε) 2 = (σ ε : ℂ) * inverseCoefficient (T ε) 2
        rw [hs1, ht1, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 1 0 2).1,
          (rescaledPair_scale a b0 hε_pos.ne' 1 0 2).2,
          (rescaledPair_scale a b0' hε_pos.ne' 1 0 2).1,
          (rescaledPair_scale a b0' hε_pos.ne' 1 0 2).2]
        have hr : rescaledPairRe a b0 ε 1 0 2 = σ ε * rescaledPairRe a b0' ε 1 0 2 :=
          sub_eq_zero.mp (hF_coord 1)
        have hi : rescaledPairIm a b0 ε 1 0 2 = σ ε * rescaledPairIm a b0' ε 1 0 2 :=
          sub_eq_zero.mp (hF_coord 4)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
      · change inverseCoefficient (S ε) 4 = (σ ε : ℂ) * inverseCoefficient (T ε) 4
        rw [hs2, ht2, hbs_eq, hbt_eq, (rescaledPair_scale a b0 hε_pos.ne' 2 0 1).1,
          (rescaledPair_scale a b0 hε_pos.ne' 2 0 1).2,
          (rescaledPair_scale a b0' hε_pos.ne' 2 0 1).1,
          (rescaledPair_scale a b0' hε_pos.ne' 2 0 1).2]
        have hr : rescaledPairRe a b0 ε 2 0 1 = σ ε * rescaledPairRe a b0' ε 2 0 1 :=
          sub_eq_zero.mp (hF_coord 2)
        have hi : rescaledPairIm a b0 ε 2 0 1 = σ ε * rescaledPairIm a b0' ε 2 0 1 :=
          sub_eq_zero.mp (hF_coord 5)
        apply Complex.ext
        · simp [hr]; ring
        · simp [hi]; ring
    have hQ : substitutedNumerator (S ε) (T ε) = Polynomial.C (((σ ε : ℂ))⁻¹) := by
      rw [substitutedNumerator_eq_C_iff (by omega) (by omega) hS_adm hT_adm]
      intro i
      have hσc : (σ ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg5p.ne'
      rw [hrel i, ← mul_assoc, inv_mul_cancel₀ hσc, one_mul]
    refine ⟨hS_adm, hT_adm, fun l => by simp [S, mkPairs_even],
      fun i => by simp [S, T, mkPairs_re], hST_ne, hg5p, hrel, hQ⟩

/-- **Main Disproof (`Mathoverflow178616`)**: `Dunham`'s partial-fraction projective-injectivity
claim is false (already at `p = 6`, `m = 3`, e.g. for pair real parts `(-1, -2, -3)`). -/
theorem not_mathoverflow_178616 :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
      ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
      (∀ i, (s i).re = (t i).re) → s ≠ t →
      ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) := by
  intro hall
  let a : Fin 3 → ℝ := ![-1, -2, -3]
  have ha_neg : ∀ l : Fin 3, a l < 0 := fun l => by fin_cases l <;> norm_num [a]
  have ha_inj : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [a] at h ⊢
  obtain ⟨ε₀, S, T, σ, hε₀, _, _, _, _, _, hspec⟩ :=
    prescribed_real_parts_counterexample_six_three a ha_neg ha_inj
  obtain ⟨hS, hT, _, hre, hne, hσ_pos, hrel, _⟩ :=
    hspec (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  exact hall 6 3 (by omega) (by omega) (S (ε₀ / 2)) (T (ε₀ / 2)) hS hT hre hne
    ⟨σ (ε₀ / 2), hσ_pos.ne', hrel⟩

/-! ### Section 5: Complete positive non-unit ratio spectrum at `(p, m) = (6, 3)` -/

/-- A pair `(v0, v1)` representing a polynomial decomposition `v0 + q * v1` in a scale parameter
`q`, allowing exact singularity-free extraction of `O(q)` terms without division by `q`. -/
private abbrev QSplit := ℝ × ℝ

namespace QSplit

/-- Evaluate `(v0, v1)` at `q` as `v0 + q * v1`. -/
private def ev (q : ℝ) (x : QSplit) : ℝ := x.1 + q * x.2

/-- Constant split `(c, 0)`. -/
private def cst (c : ℝ) : QSplit := (c, 0)

/-- Multiple of `q`: `(0, c)`, evaluating to `q * c`. -/
private def qm (c : ℝ) : QSplit := (0, c)

/-- Addition of `QSplit` pairs. -/
private def add (x y : QSplit) : QSplit := (x.1 + y.1, x.2 + y.2)

/-- Subtraction of `QSplit` pairs. -/
private def sub (x y : QSplit) : QSplit := (x.1 - y.1, x.2 - y.2)

/-- Negation of a `QSplit` pair. -/
private def neg (x : QSplit) : QSplit := (-x.1, -x.2)

/-- Scalar multiplication of a `QSplit` pair. -/
private def smul (c : ℝ) (x : QSplit) : QSplit := (c * x.1, c * x.2)

/-- Multiplication of `QSplit` pairs at parameter `q`. -/
private def mul (q : ℝ) (x y : QSplit) : QSplit :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + q * x.2 * y.2)

/-- Square of a `QSplit` pair at parameter `q`. -/
private def sq (q : ℝ) (x : QSplit) : QSplit := mul q x x

private lemma ev_cst (q c : ℝ) : ev q (cst c) = c := by simp [ev, cst]
private lemma ev_qm (q c : ℝ) : ev q (qm c) = q * c := by simp [ev, qm]
private lemma ev_add (q : ℝ) (x y : QSplit) : ev q (add x y) = ev q x + ev q y := by
  simp [ev, add]; ring
private lemma ev_sub (q : ℝ) (x y : QSplit) : ev q (sub x y) = ev q x - ev q y := by
  simp [ev, sub]; ring
private lemma ev_neg (q : ℝ) (x : QSplit) : ev q (neg x) = -ev q x := by
  simp [ev, neg]; ring
private lemma ev_smul (q c : ℝ) (x : QSplit) : ev q (smul c x) = c * ev q x := by
  simp [ev, smul]; ring
private lemma ev_mul (q : ℝ) (x y : QSplit) : ev q (mul q x y) = ev q x * ev q y := by
  simp [ev, mul]; ring
private lemma ev_sq (q : ℝ) (x : QSplit) : ev q (sq q x) = ev q x ^ 2 := by
  rw [sq, ev_mul, _root_.sq]

end QSplit

/-- Exact `QSplit` decomposition of the six rescaled `inverseCoefficient` components of the first
tuple `s` in the `sqrt 15` dual-pair family (`q = eps^2`, `ir = rho^{-1}`). -/
private noncomputable def dualSplitS (ir q ν d b₂ u : ℝ) : Fin 6 → QSplit :=
  let m₁ := QSplit.add (QSplit.cst ν) (QSplit.qm (d * ir))
  let m₁v := ν + q * (d * ir)
  let s₀r := QSplit.cst (-ν ^ 2)
  let s₀i := QSplit.qm (-ν * ir)
  let E₀₁ := QSplit.add (QSplit.cst (-2 * ν * d)) (QSplit.qm ((q ^ 4 - d ^ 2 - 1) * ir))
  let p₀₁r := QSplit.add (QSplit.sub (QSplit.sq q E₀₁) (QSplit.cst (4 * ν ^ 2)))
    (QSplit.qm (4 * q ^ 3 * m₁v ^ 2))
  let p₀₁i := QSplit.smul (4 * ν) E₀₁
  let E₀₂ := QSplit.add (QSplit.cst (ν ^ 2)) (QSplit.qm (q * (u ^ 2 * q - b₂ ^ 2 - 1) * ir ^ 2))
  let E₀₂v := ν ^ 2 + q ^ 2 * (u ^ 2 * q - b₂ ^ 2 - 1) * ir ^ 2
  let p₀₂r := QSplit.add (QSplit.sq q E₀₂)
    (QSplit.qm (4 * q ^ 4 * u ^ 2 * b₂ ^ 2 * ir ^ 4 - 4 * q * ν ^ 2 * ir ^ 2))
  let p₀₂i := QSplit.qm (4 * ν * E₀₂v * ir)
  let t₀r := QSplit.sub (QSplit.mul q s₀r p₀₁r) (QSplit.mul q s₀i p₀₁i)
  let t₀i := QSplit.add (QSplit.mul q s₀r p₀₁i) (QSplit.mul q s₀i p₀₁r)
  let c₀r := QSplit.sub (QSplit.mul q t₀r p₀₂r) (QSplit.mul q t₀i p₀₂i)
  let c₀i := QSplit.add (QSplit.mul q t₀r p₀₂i) (QSplit.mul q t₀i p₀₂r)
  let s₁r := QSplit.neg (QSplit.sq q m₁)
  let s₁i := QSplit.qm (-m₁v * ir)
  let p₁₀r := QSplit.sub (QSplit.add (QSplit.sq q E₀₁) (QSplit.cst (4 * ν ^ 2)))
    (QSplit.qm (4 * q ^ 3 * m₁v ^ 2))
  let p₁₀i := QSplit.smul (-4) (QSplit.mul q m₁ E₀₁)
  let E₁₂ := QSplit.add (QSplit.sq q m₁) (QSplit.qm (q * (u ^ 2 * q - b₂ ^ 2 - q ^ 4) * ir ^ 2))
  let E₁₂v := m₁v ^ 2 + q ^ 2 * (u ^ 2 * q - b₂ ^ 2 - q ^ 4) * ir ^ 2
  let p₁₂r := QSplit.add (QSplit.sq q E₁₂)
    (QSplit.qm (4 * q ^ 4 * u ^ 2 * b₂ ^ 2 * ir ^ 4 - 4 * q ^ 5 * m₁v ^ 2 * ir ^ 2))
  let p₁₂i := QSplit.qm (4 * m₁v * E₁₂v * ir)
  let A₁ := QSplit.sub (QSplit.mul q p₁₀r p₁₂r)
    (QSplit.mul q (QSplit.qm (q ^ 3)) (QSplit.mul q p₁₀i p₁₂i))
  let B₁ := QSplit.add (QSplit.mul q p₁₀r p₁₂i) (QSplit.mul q p₁₀i p₁₂r)
  let c₁r := QSplit.sub (QSplit.mul q s₁r A₁)
    (QSplit.mul q (QSplit.qm (q ^ 3)) (QSplit.mul q s₁i B₁))
  let c₁i := QSplit.add (QSplit.mul q s₁r B₁) (QSplit.mul q s₁i A₁)
  let p₂₀r := QSplit.add (QSplit.sq q E₀₂)
    (QSplit.qm (4 * q * ν ^ 2 * ir ^ 2 - 4 * q ^ 4 * u ^ 2 * b₂ ^ 2 * ir ^ 4))
  let p₂₀i := QSplit.qm (-4 * b₂ * E₀₂v * ir ^ 2)
  let p₂₁r := QSplit.add (QSplit.sq q E₁₂)
    (QSplit.qm (4 * q ^ 5 * m₁v ^ 2 * ir ^ 2 - 4 * q ^ 4 * u ^ 2 * b₂ ^ 2 * ir ^ 4))
  let p₂₁i := QSplit.qm (-4 * b₂ * E₁₂v * ir ^ 2)
  let A₂ := QSplit.sub (QSplit.mul q p₂₀r p₂₁r)
    (QSplit.mul q (QSplit.qm (u ^ 2 * q ^ 2)) (QSplit.mul q p₂₀i p₂₁i))
  let B₂ := QSplit.add (QSplit.mul q p₂₀r p₂₁i) (QSplit.mul q p₂₀i p₂₁r)
  let c₂r := QSplit.add (QSplit.smul (-b₂ ^ 2) A₂)
    (QSplit.mul q (QSplit.qm (u ^ 2 * q * b₂)) B₂)
  let c₂i := QSplit.sub (QSplit.mul q (QSplit.qm (-b₂ ^ 2)) B₂) (QSplit.smul b₂ A₂)
  ![QSplit.smul (1 / 4) c₀r, QSplit.smul (1 / 4) c₀i,
    QSplit.smul (1 / 4) c₁r, QSplit.smul (1 / 4) c₁i,
    QSplit.smul (1 / 4) c₂r, QSplit.smul (1 / 4) c₂i]

/-- Exact `QSplit` decomposition of the six rescaled `inverseCoefficient` components of the second
tuple `t` in the `sqrt 15` dual-pair family (`q = eps^2`). -/
private noncomputable def dualSplitT (q w t₁ u : ℝ) : Fin 6 → QSplit :=
  let m₂ := QSplit.add (QSplit.cst 1) (QSplit.qm w)
  let m₂v := 1 + q * w
  let s₀r := QSplit.cst (-1)
  let s₀i := QSplit.qm (-1)
  let E₀₂ := QSplit.add (QSplit.cst (-2 * w)) (QSplit.qm (u ^ 2 * q - w ^ 2 - 1))
  let p₀₂r := QSplit.add (QSplit.sub (QSplit.sq q E₀₂) (QSplit.cst 4))
    (QSplit.qm (4 * u ^ 2 * m₂v ^ 2))
  let p₀₂i := QSplit.smul 4 E₀₂
  let E₀₁ := QSplit.add (QSplit.cst 1) (QSplit.qm (q * (q ^ 4 - t₁ ^ 2 - 1)))
  let E₀₁v := 1 + q ^ 2 * (q ^ 4 - t₁ ^ 2 - 1)
  let p₀₁r := QSplit.add (QSplit.sq q E₀₁) (QSplit.qm (4 * q ^ 7 * t₁ ^ 2 - 4 * q))
  let p₀₁i := QSplit.qm (4 * E₀₁v)
  let t₀r := QSplit.sub (QSplit.mul q s₀r p₀₂r) (QSplit.mul q s₀i p₀₂i)
  let t₀i := QSplit.add (QSplit.mul q s₀r p₀₂i) (QSplit.mul q s₀i p₀₂r)
  let c₀r := QSplit.sub (QSplit.mul q t₀r p₀₁r) (QSplit.mul q t₀i p₀₁i)
  let c₀i := QSplit.add (QSplit.mul q t₀r p₀₁i) (QSplit.mul q t₀i p₀₁r)
  let p₁₀r := QSplit.add (QSplit.sq q E₀₁) (QSplit.qm (4 * q - 4 * q ^ 7 * t₁ ^ 2))
  let p₁₀i := QSplit.smul (-4 * t₁) E₀₁
  let E₁₂ := QSplit.add (QSplit.sq q m₂) (QSplit.qm (q * (q ^ 4 - t₁ ^ 2 - u ^ 2 * q)))
  let p₁₂r := QSplit.add (QSplit.sq q E₁₂)
    (QSplit.qm (4 * q ^ 2 * u ^ 2 * m₂v ^ 2 - 4 * q ^ 7 * t₁ ^ 2))
  let p₁₂i := QSplit.smul (-4 * t₁) E₁₂
  let A₁ := QSplit.sub (QSplit.mul q p₁₀r p₁₂r)
    (QSplit.mul q (QSplit.qm (q ^ 7)) (QSplit.mul q p₁₀i p₁₂i))
  let B₁ := QSplit.add (QSplit.mul q p₁₀r p₁₂i) (QSplit.mul q p₁₀i p₁₂r)
  let c₁r := QSplit.add (QSplit.smul (-t₁ ^ 2) A₁) (QSplit.mul q (QSplit.qm (q ^ 5 * t₁)) B₁)
  let c₁i := QSplit.sub (QSplit.mul q (QSplit.qm (-q * t₁ ^ 2)) B₁) (QSplit.smul t₁ A₁)
  let p₂₀r := QSplit.sub (QSplit.add (QSplit.sq q E₀₂) (QSplit.cst 4))
    (QSplit.qm (4 * u ^ 2 * m₂v ^ 2))
  let p₂₀i := QSplit.smul (-4) (QSplit.mul q m₂ E₀₂)
  let p₂₁r := QSplit.add (QSplit.sq q E₁₂)
    (QSplit.qm (4 * q ^ 7 * t₁ ^ 2 - 4 * q ^ 2 * u ^ 2 * m₂v ^ 2))
  let p₂₁i := QSplit.smul 4 (QSplit.mul q m₂ E₁₂)
  let A₂ := QSplit.sub (QSplit.mul q p₂₀r p₂₁r)
    (QSplit.mul q (QSplit.qm (u ^ 2 * q)) (QSplit.mul q p₂₀i p₂₁i))
  let B₂ := QSplit.add (QSplit.mul q p₂₀r (QSplit.mul q (QSplit.qm 1) p₂₁i))
    (QSplit.mul q p₂₀i p₂₁r)
  let c₂r := QSplit.add (QSplit.mul q (QSplit.neg (QSplit.sq q m₂)) A₂)
    (QSplit.mul q (QSplit.qm (u ^ 2 * q)) (QSplit.mul q m₂ B₂))
  let c₂i := QSplit.sub (QSplit.mul q (QSplit.neg (QSplit.sq q m₂)) B₂)
    (QSplit.mul q (QSplit.qm 1) (QSplit.mul q m₂ A₂))
  ![QSplit.smul (1 / 4) c₀r, QSplit.smul (1 / 4) c₀i,
    QSplit.smul (1 / 4) c₁r, QSplit.smul (1 / 4) c₁i,
    QSplit.smul (1 / 4) c₂r, QSplit.smul (1 / 4) c₂i]

/-- Linear polynomial syzygy annihilating the `q = 0` leading part of `dualSplitS - dualSplitT`
identically in all variables `(nu, d, b_2, w, t_1)`. -/
private noncomputable def dualSyzygy (ν d b₂ w t₁ : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  let n := ν ^ 8
  ((y 2 - y 3 * (t₁ + 8 * n * d) + n * y 4 - y 5 * (n * b₂ + 8 * w) -
      (8 - n / 2) * y 1 * (w + n * d)) * (1 + n * d ^ 2)) -
    n * (n + 1) * d ^ 2 * (y 0 + (1 / 2) * y 1 * (w + n * d))

/-- Regularized smooth `6`-component map for the `sqrt 15` dual-pair scaling family: components
`0..4` are the rescaled differences `f_0, ..., f_4`, and component `5` is the exact `O(q)` slope of
`dualSyzygy(f_0, ..., f_5)`, with unknowns `x = (d, b_2, w, t_1, nu, u)`. -/
private noncomputable def dualMap (ir : ℝ) (p : ℝ × (Fin 6 → ℝ)) : Fin 6 → ℝ :=
  let q := p.1
  let x := p.2
  let sp : Fin 6 → QSplit := fun i =>
    QSplit.sub (dualSplitS ir q (x 4) (x 0) (x 1) (x 5) i) (dualSplitT q (x 2) (x 3) (x 5) i)
  ![QSplit.ev q (sp 0), QSplit.ev q (sp 1), QSplit.ev q (sp 2),
    QSplit.ev q (sp 3), QSplit.ev q (sp 4),
    dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) (fun i => (sp i).2)]

private lemma dualSyzygy_leading_eq_zero (ir q ν d b₂ w t₁ u : ℝ) :
    dualSyzygy ν d b₂ w t₁ (fun i =>
      (QSplit.sub (dualSplitS ir q ν d b₂ u i) (dualSplitT q w t₁ u i)).1) = 0 := by
  simp only [dualSyzygy, dualSplitS, dualSplitT, QSplit.sub, QSplit.add, QSplit.neg, QSplit.smul,
    QSplit.sq, QSplit.mul, QSplit.cst, QSplit.qm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dualSyzygy_ev_eq_q_mul (ir : ℝ) (p : ℝ × (Fin 6 → ℝ)) :
    let q := p.1
    let x := p.2
    let f : Fin 6 → ℝ := fun i =>
      QSplit.ev q (QSplit.sub (dualSplitS ir q (x 4) (x 0) (x 1) (x 5) i)
        (dualSplitT q (x 2) (x 3) (x 5) i))
    dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) f = q * dualMap ir p 5 := by
  intro q x f
  have hlin : dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) f =
      dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) (fun i =>
        (QSplit.sub (dualSplitS ir q (x 4) (x 0) (x 1) (x 5) i)
          (dualSplitT q (x 2) (x 3) (x 5) i)).1) +
      q * dualMap ir p 5 := by
    simp only [f, dualMap, dualSyzygy, QSplit.ev, Matrix.cons_val]
    ring
  rw [hlin, dualSyzygy_leading_eq_zero, zero_add]

/-- Exact relation between `dualSplitS - dualSplitT` and `inverseCoefficient` for `eps > 0`,
`q = eps^2`, `rho > 0`, `ir = rho^{-1}`, `sigma = rho^8`, and `u != 0`. -/
private lemma dualSplit_eq_inverseCoefficient {ρ ε ν d b₂ w t₁ u : ℝ}
    (hρ : ρ ≠ 0) (hε : ε ≠ 0) :
    let q := ε ^ 2
    let a : Fin 3 → ℝ := ![-1, -ε ^ 4, -u * ε]
    let bs : Fin 3 → ℝ := ![ν * ρ / q, ν * ρ / q + d, b₂]
    let bt : Fin 3 → ℝ := ![1 / q, t₁, 1 / q + w]
    let s := mkPairs a bs
    let t := mkPairs a bt
    let σ := ρ ^ 8
    let f : Fin 6 → ℝ := fun i =>
      QSplit.ev q (QSplit.sub (dualSplitS ρ⁻¹ q ν d b₂ u i) (dualSplitT q w t₁ u i))
    (inverseCoefficient s 0 - (σ : ℂ) * inverseCoefficient t 0 =
        ⟨16 * σ / ε ^ 16 * f 0, 16 * σ / ε ^ 16 * f 1⟩) ∧
      (inverseCoefficient s 2 - (σ : ℂ) * inverseCoefficient t 2 =
        ⟨16 * σ / ε ^ 12 * f 2, 16 * σ / ε ^ 8 * f 3⟩) ∧
      (inverseCoefficient s 4 - (σ : ℂ) * inverseCoefficient t 4 =
        ⟨16 * σ * u / ε ^ 15 * f 4, 16 * σ * u ^ 2 / ε ^ 14 * f 5⟩) := by
  intro q a bs bt s t σ f
  obtain ⟨hs0, hs1, hs2⟩ := inverseCoefficient_mkPairs_three a bs
  obtain ⟨ht0, ht1, ht2⟩ := inverseCoefficient_mkPairs_three a bt
  have hq : q ≠ 0 := pow_ne_zero 2 hε
  have hstep : ∀ i : Fin 6, f i =
      QSplit.ev q (dualSplitS ρ⁻¹ q ν d b₂ u i) - QSplit.ev q (dualSplitT q w t₁ u i) :=
    fun i => QSplit.ev_sub _ _ _
  refine ⟨?_, ?_, ?_⟩
  · change inverseCoefficient (mkPairs a bs) 0 - (σ : ℂ) * inverseCoefficient (mkPairs a bt) 0 = _
    rw [hs0, ht0]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hstep 0, dualSplitS, dualSplitT, Matrix.cons_val_zero, QSplit.ev_smul, QSplit.ev_add,
        QSplit.ev_sub, QSplit.ev_mul, QSplit.ev_sq, QSplit.ev_cst, QSplit.ev_qm,
        rescaledPairRe, a, bs, bt, σ, q, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρ, hε]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, hstep 1, dualSplitS, dualSplitT, Matrix.cons_val_one, Matrix.cons_val_zero,
        QSplit.ev_smul, QSplit.ev_add, QSplit.ev_sub, QSplit.ev_mul, QSplit.ev_sq,
        QSplit.ev_cst, QSplit.ev_qm, rescaledPairIm, a, bs, bt, σ, q, Matrix.cons_val]
      field_simp [hρ, hε]
      ring
  · change inverseCoefficient (mkPairs a bs) 2 - (σ : ℂ) * inverseCoefficient (mkPairs a bt) 2 = _
    rw [hs1, ht1]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hstep 2, dualSplitS, dualSplitT, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, QSplit.ev_smul, QSplit.ev_add, QSplit.ev_sub, QSplit.ev_neg,
        QSplit.ev_mul, QSplit.ev_sq, QSplit.ev_cst, QSplit.ev_qm, rescaledPairRe, a, bs, bt, σ, q]
      field_simp [hρ, hε]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, hstep 3, dualSplitS, dualSplitT, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, QSplit.ev_smul, QSplit.ev_add, QSplit.ev_sub, QSplit.ev_neg,
        QSplit.ev_mul, QSplit.ev_sq, QSplit.ev_cst, QSplit.ev_qm, rescaledPairIm, a, bs, bt, σ, q]
      field_simp [hρ, hε]
      ring
  · change inverseCoefficient (mkPairs a bs) 4 - (σ : ℂ) * inverseCoefficient (mkPairs a bt) 4 = _
    rw [hs2, ht2]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hstep 4, dualSplitS, dualSplitT, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, QSplit.ev_smul, QSplit.ev_add, QSplit.ev_sub, QSplit.ev_neg,
        QSplit.ev_mul, QSplit.ev_sq, QSplit.ev_cst, QSplit.ev_qm, rescaledPairRe, a, bs, bt, σ, q]
      field_simp [hρ, hε]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, hstep 5, dualSplitS, dualSplitT, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, QSplit.ev_smul, QSplit.ev_add, QSplit.ev_sub, QSplit.ev_neg,
        QSplit.ev_mul, QSplit.ev_sq, QSplit.ev_cst, QSplit.ev_qm, rescaledPairIm, a, bs, bt, σ, q]
      field_simp [hρ, hε]
      ring

private lemma dualSplit_ev_contDiff (ir : ℝ) :
    (∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      QSplit.ev p.1 (QSplit.sub (dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i)
        (dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i)))) ∧
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => dualMap ir p 5) := by
  have hadd : ∀ {f g : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ (fun p => QSplit.add (f p) (g p)) :=
    fun hf hg => (hf.fst.add hg.fst).prodMk (hf.snd.add hg.snd)
  have hsub : ∀ {f g : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ (fun p => QSplit.sub (f p) (g p)) :=
    fun hf hg => (hf.fst.sub hg.fst).prodMk (hf.snd.sub hg.snd)
  have hneg : ∀ {f : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun p => QSplit.neg (f p)) :=
    fun hf => hf.fst.neg.prodMk hf.snd.neg
  have hsmul : ∀ {c : ℝ × (Fin 6 → ℝ) → ℝ} {f : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ c → ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun p => QSplit.smul (c p) (f p)) :=
    fun hc hf => (hc.mul hf.fst).prodMk (hc.mul hf.snd)
  have hmul : ∀ {f g : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ (fun p => QSplit.mul p.1 (f p) (g p)) :=
    fun hf hg => (hf.fst.mul hg.fst).prodMk
      (((hf.fst.mul hg.snd).add (hf.snd.mul hg.fst)).add ((contDiff_fst.mul hf.snd).mul hg.snd))
  have hsq : ∀ {f : ℝ × (Fin 6 → ℝ) → QSplit},
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun p => QSplit.sq p.1 (f p)) := fun hf => hmul hf hf
  have hcst : ∀ {c : ℝ × (Fin 6 → ℝ) → ℝ},
      ContDiff ℝ ⊤ c → ContDiff ℝ ⊤ (fun p => QSplit.cst (c p)) :=
    fun hc => hc.prodMk contDiff_const
  have hqm : ∀ {c : ℝ × (Fin 6 → ℝ) → ℝ},
      ContDiff ℝ ⊤ c → ContDiff ℝ ⊤ (fun p => QSplit.qm (c p)) :=
    fun hc => contDiff_const.prodMk hc
  have hx : ∀ k : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) => p.2 k) :=
    fun k => (contDiff_apply ℝ ℝ k).comp contDiff_snd
  have hspS : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i) := by
    intro i
    fin_cases i <;> dsimp only [dualSplitS, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
      repeat first
        | apply hadd | apply hsub | apply hneg | apply hsmul | apply hmul | apply hsq
        | apply hcst | apply hqm | fun_prop
  have hspT : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i) := by
    intro i
    fin_cases i <;> dsimp only [dualSplitT, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
      repeat first
        | apply hadd | apply hsub | apply hneg | apply hsmul | apply hmul | apply hsq
        | apply hcst | apply hqm | fun_prop
  have hsp : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      QSplit.sub (dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i)
        (dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i)) := fun i => hsub (hspS i) (hspT i)
  have hev : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      QSplit.ev p.1 (QSplit.sub (dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i)
        (dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i))) :=
    fun i => (hsp i).fst.add (contDiff_fst.mul (hsp i).snd)
  have hsl : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
      (QSplit.sub (dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i)
        (dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i)).2) := fun i => (hsp i).snd
  refine ⟨fun i => hev i, ?_⟩
  change ContDiff ℝ ⊤ (fun p : ℝ × (Fin 6 → ℝ) =>
    dualSyzygy (p.2 4) (p.2 0) (p.2 1) (p.2 2) (p.2 3) fun i =>
      (QSplit.sub (dualSplitS ir p.1 (p.2 4) (p.2 0) (p.2 1) (p.2 5) i)
        (dualSplitT p.1 (p.2 2) (p.2 3) (p.2 5) i)).2)
  dsimp only [dualSyzygy]
  have h0 := hsl 0; have h1 := hsl 1; have h2 := hsl 2
  have h3 := hsl 3; have h4 := hsl 4; have h5 := hsl 5
  have k0 := hx 0; have k1 := hx 1; have k2 := hx 2; have k3 := hx 3; have k4 := hx 4
  fun_prop

private lemma dualMap_contDiff (ir : ℝ) : ContDiff ℝ ⊤ (dualMap ir) := by
  obtain ⟨hev, h6⟩ := dualSplit_ev_contDiff ir
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hev 0
  · exact hev 1
  · exact hev 2
  · exact hev 3
  · exact hev 4
  · exact h6

/-- Explicit closed-form base point `(1/sqrt 15, 8/sqrt 15, 1/sqrt 15, 8/sqrt 15, 1,
sqrt((128 / (5 * sqrt 15)) * (ir - 1)))` of `dualMap ir` for `ir = rho^{-1} > 1`. -/
private noncomputable def dualBase (ir : ℝ) : Fin 6 → ℝ :=
  let s15 := Real.sqrt 15
  ![1 / s15, 8 / s15, 1 / s15, 8 / s15, 1, Real.sqrt (128 / (5 * s15) * (ir - 1))]

/-- Simplified `q = 0` evaluation of `dualMap ir (0, x)` on the first five coordinates and on the
sixth coordinate along the fiber `(1/sqrt 15, 8/sqrt 15, 1/sqrt 15, 8/sqrt 15, 1, u)`. -/
private lemma dualMap_at_zero (ir : ℝ) :
    (∀ x : Fin 6 → ℝ,
      dualMap ir (0, x) 0 = x 4 ^ 8 * (1 - x 0 ^ 2) - (1 - x 2 ^ 2) ∧
      dualMap ir (0, x) 1 = 2 * (x 4 ^ 8 * x 0 - x 2) ∧
      dualMap ir (0, x) 2 = -x 4 ^ 8 * (1 + x 0 ^ 2) + (1 / 4) * x 3 ^ 2 ∧
      dualMap ir (0, x) 3 = -2 * x 4 ^ 8 * x 0 + (1 / 4) * x 3 ∧
      dualMap ir (0, x) 4 = -(1 / 4) * x 4 ^ 8 * x 1 ^ 2 + (1 + x 2 ^ 2)) ∧
    (∀ u : ℝ,
      dualMap ir (0, ![1 / Real.sqrt 15, 8 / Real.sqrt 15, 1 / Real.sqrt 15,
        8 / Real.sqrt 15, 1, u]) 5 =
        -(6 / 5) * u ^ 2 + 768 / (25 * Real.sqrt 15) * (ir - 1)) := by
  refine ⟨fun x => ?_, fun u => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [dualMap, dualSplitS, dualSplitT, QSplit.ev, QSplit.sub, QSplit.add, QSplit.neg,
        QSplit.smul, QSplit.mul, QSplit.sq, QSplit.cst, QSplit.qm, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero] <;>
      ring
  · let s15 : ℝ := Real.sqrt 15
    have hs15_pos : 0 < s15 := Real.sqrt_pos.mpr (by norm_num)
    have hs15_sq : s15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hd : (1 : ℝ) / Real.sqrt 15 = s15 / 15 := by
      change 1 / s15 = s15 / 15
      rw [div_eq_div_iff hs15_pos.ne' (by norm_num)]
      linear_combination -hs15_sq
    have hb : (8 : ℝ) / Real.sqrt 15 = 8 * s15 / 15 := by
      change 8 / s15 = 8 * s15 / 15
      rw [div_eq_div_iff hs15_pos.ne' (by norm_num)]
      linear_combination -8 * hs15_sq
    have hrhs : 768 / (25 * Real.sqrt 15) = (256 / 125) * s15 := by
      change 768 / (25 * s15) = (256 / 125) * s15
      rw [div_eq_iff (mul_ne_zero (by norm_num) hs15_pos.ne')]
      linear_combination -(256 / 5) * hs15_sq
    rw [hd, hb, hrhs]
    simp only [dualMap, dualSyzygy, dualSplitS, dualSplitT, QSplit.sub, QSplit.add, QSplit.neg,
      QSplit.smul, QSplit.mul, QSplit.sq, QSplit.cst, QSplit.qm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hs3 : s15 ^ 3 = 15 * s15 := by linear_combination s15 * hs15_sq
    have hs5 : s15 ^ 5 = 225 * s15 := by linear_combination (s15 ^ 2 + 15) * s15 * hs15_sq
    ring_nf
    simp only [hs5, hs3, hs15_sq]
    ring

private lemma dualMap_zero_and_injective {ir : ℝ} (hir : 1 < ir) :
    dualMap ir (0, dualBase ir) = 0 ∧
      Function.Injective (fderiv ℝ (fun x => dualMap ir (0, x)) (dualBase ir)) := by
  obtain ⟨hfirst, hsixth⟩ := dualMap_at_zero ir
  let s15 : ℝ := Real.sqrt 15
  have hs15_pos : 0 < s15 := Real.sqrt_pos.mpr (by norm_num)
  have hs15_sq : s15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hd_sq : (1 / s15) ^ 2 = 1 / 15 := by rw [div_pow, hs15_sq]; norm_num
  have hb_sq : (8 / s15) ^ 2 = 64 / 15 := by rw [div_pow, hs15_sq]; norm_num
  let u₀ : ℝ := Real.sqrt (128 / (5 * s15) * (ir - 1))
  have hu₀_arg : 0 < 128 / (5 * s15) * (ir - 1) :=
    mul_pos (div_pos (by norm_num) (by positivity)) (sub_pos.mpr hir)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr hu₀_arg
  have hu₀_sq : u₀ ^ 2 = 128 / (5 * s15) * (ir - 1) := Real.sq_sqrt hu₀_arg.le
  have hzero : dualMap ir (0, dualBase ir) = 0 := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hfirst (dualBase ir)
    have h5 := hsixth u₀
    ext i
    fin_cases i
    · change dualMap ir (0, dualBase ir) 0 = 0
      rw [h0]; change (1 : ℝ) ^ 8 * (1 - (1 / s15) ^ 2) - (1 - (1 / s15) ^ 2) = 0; ring
    · change dualMap ir (0, dualBase ir) 1 = 0
      rw [h1]; change 2 * ((1 : ℝ) ^ 8 * (1 / s15) - 1 / s15) = 0; ring
    · change dualMap ir (0, dualBase ir) 2 = 0
      rw [h2]; change -(1 : ℝ) ^ 8 * (1 + (1 / s15) ^ 2) + 1 / 4 * (8 / s15) ^ 2 = 0
      rw [hd_sq, hb_sq]; norm_num
    · change dualMap ir (0, dualBase ir) 3 = 0
      rw [h3]; change -2 * (1 : ℝ) ^ 8 * (1 / s15) + 1 / 4 * (8 / s15) = 0; ring
    · change dualMap ir (0, dualBase ir) 4 = 0
      rw [h4]; change -(1 / 4 : ℝ) * 1 ^ 8 * (8 / s15) ^ 2 + (1 + (1 / s15) ^ 2) = 0
      rw [hd_sq, hb_sq]; norm_num
    · change dualMap ir (0, ![1 / Real.sqrt 15, 8 / Real.sqrt 15, 1 / Real.sqrt 15,
        8 / Real.sqrt 15, 1, u₀]) 5 = 0
      rw [h5, hu₀_sq]
      change -(6 / 5) * (128 / (5 * s15) * (ir - 1)) + 768 / (25 * s15) * (ir - 1) = 0
      field_simp [hs15_pos.ne']
      ring
  refine ⟨hzero, ?_⟩
  have hdiff : DifferentiableAt ℝ (fun x => dualMap ir (0, x)) (dualBase ir) :=
    (((dualMap_contDiff ir).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp
      (dualBase ir) (hasFDerivAt_prodMk_right (0 : ℝ) (dualBase ir)).differentiableAt
  intro v₁ v₂ hfv
  let v : Fin 6 → ℝ := v₁ - v₂
  have hfv0 : fderiv ℝ (fun x => dualMap ir (0, x)) (dualBase ir) v = 0 := by
    simp [v, map_sub, hfv]
  have hdir : ∀ i : Fin 6,
      HasDerivAt (fun t : ℝ => dualMap ir (0, dualBase ir + t • v) i) 0 0 := by
    intro i
    have hc : HasDerivAt (fun t : ℝ => dualBase ir + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (dualBase ir)
    have hdiff' : HasFDerivAt (fun x => dualMap ir (0, x))
        (fderiv ℝ (fun x => dualMap ir (0, x)) (dualBase ir)) (dualBase ir + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    simpa [hfv0] using (hasDerivAt_pi.mp (hdiff'.comp_hasDerivAt (0 : ℝ) hc)) i
  have hl : ∀ k : Fin 6, HasDerivAt (fun t : ℝ => dualBase ir k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (dualBase ir k)
  have h0_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 0) = fun t =>
      (dualBase ir 4 + t * v 4) ^ 8 * (1 - (dualBase ir 0 + t * v 0) ^ 2) -
        (1 - (dualBase ir 2 + t * v 2) ^ 2) :=
    funext fun t => (hfirst _).1
  have h1_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 1) = fun t =>
      2 * ((dualBase ir 4 + t * v 4) ^ 8 * (dualBase ir 0 + t * v 0) -
        (dualBase ir 2 + t * v 2)) :=
    funext fun t => (hfirst _).2.1
  have h2_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 2) = fun t =>
      -(dualBase ir 4 + t * v 4) ^ 8 * (1 + (dualBase ir 0 + t * v 0) ^ 2) +
        (1 / 4) * (dualBase ir 3 + t * v 3) ^ 2 :=
    funext fun t => (hfirst _).2.2.1
  have h3_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 3) = fun t =>
      -2 * (dualBase ir 4 + t * v 4) ^ 8 * (dualBase ir 0 + t * v 0) +
        (1 / 4) * (dualBase ir 3 + t * v 3) :=
    funext fun t => (hfirst _).2.2.2.1
  have h4_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 4) = fun t =>
      -(1 / 4) * (dualBase ir 4 + t * v 4) ^ 8 * (dualBase ir 1 + t * v 1) ^ 2 +
        (1 + (dualBase ir 2 + t * v 2) ^ 2) :=
    funext fun t => (hfirst _).2.2.2.2
  have hb0 : dualBase ir 0 = 1 / s15 := rfl
  have hb1 : dualBase ir 1 = 8 / s15 := rfl
  have hb2 : dualBase ir 2 = 1 / s15 := rfl
  have hb3 : dualBase ir 3 = 8 / s15 := rfl
  have hb4 : dualBase ir 4 = 1 := rfl
  have e0 : (112 / 15) * v 4 - (2 / s15) * v 0 + (2 / s15) * v 2 = 0 := by
    have hd := (((hl 4).pow 8).mul (((hl 0).pow 2).const_sub 1)).sub (((hl 2).pow 2).const_sub 1)
    have hu := hd.unique (h0_eq ▸ hdir 0)
    simp only [Pi.pow_apply, zero_mul, add_zero, hb0, hb2, hb4, hd_sq, one_pow] at hu
    push_cast at hu
    linear_combination hu
  have e1 : (16 / s15) * v 4 + 2 * v 0 - 2 * v 2 = 0 := by
    have hd := ((((hl 4).pow 8).mul (hl 0)).sub (hl 2)).const_mul 2
    have hu := hd.unique (h1_eq ▸ hdir 1)
    simp only [Pi.pow_apply, zero_mul, add_zero, hb0, hb4, one_pow] at hu
    push_cast at hu
    linear_combination hu
  have e2 : -(128 / 15) * v 4 - (2 / s15) * v 0 + (4 / s15) * v 3 = 0 := by
    have hd := (((hl 4).pow 8).neg.mul (((hl 0).pow 2).const_add 1)).add
      (((hl 3).pow 2).const_mul (1 / 4))
    have hu := hd.unique (h2_eq ▸ hdir 2)
    simp only [Pi.neg_apply, Pi.pow_apply, zero_mul, add_zero, hb0, hb3, hb4, hd_sq, one_pow] at hu
    push_cast at hu
    linear_combination hu
  have e3 : -(16 / s15) * v 4 - 2 * v 0 + (1 / 4) * v 3 = 0 := by
    have hd := ((((hl 4).pow 8).const_mul (-2)).mul (hl 0)).add ((hl 3).const_mul (1 / 4))
    have hu := hd.unique (h3_eq ▸ hdir 3)
    simp only [zero_mul, add_zero, hb0, hb4] at hu
    norm_num at hu
    linear_combination hu
  have e4 : -(128 / 15) * v 4 - (4 / s15) * v 1 + (2 / s15) * v 2 = 0 := by
    have hd := ((((hl 4).pow 8).const_mul (-(1 / 4))).mul ((hl 1).pow 2)).add
      (((hl 2).pow 2).const_add 1)
    have hu := hd.unique (h4_eq ▸ hdir 4)
    simp only [zero_mul, add_zero, hb1, hb2, hb4] at hu
    norm_num [hb_sq] at hu
    linear_combination hu
  -- Five-line triangular elimination of v 4, v 2, v 3, v 0, v 1:
  have hv4 : v 4 = 0 := by
    have hcomb : (128 / 15) * v 4 = 0 := by
      have h16 : (1 / s15) * (16 / s15) = 16 / 15 := by
        rw [div_mul_div_comm, one_mul, ← sq, hs15_sq]
      linear_combination e0 + (1 / s15) * e1 - v 4 * h16
    linarith
  have hv2 : v 2 = v 0 := by rw [hv4] at e1; linarith
  have hv3 : v 3 = 8 * v 0 := by rw [hv4] at e3; linarith
  have hv0 : v 0 = 0 := by
    rw [hv4, hv3] at e2
    have : (30 / s15) * v 0 = 0 := by linear_combination e2
    exact (mul_eq_zero.mp this).resolve_left (div_ne_zero (by norm_num) hs15_pos.ne')
  have hv2z : v 2 = 0 := by rw [hv2, hv0]
  have hv3z : v 3 = 0 := by rw [hv3, hv0, mul_zero]
  have hv1 : v 1 = 0 := by
    rw [hv4, hv2z] at e4
    have : -(4 / s15) * v 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left
      (neg_ne_zero.mpr (div_ne_zero (by norm_num) hs15_pos.ne'))
  -- Finally, with v 0..v 4 = 0, equation 5 collapses to -(12/5) * u_0 * v 5 = 0.
  have h5_eq : (fun t => dualMap ir (0, dualBase ir + t • v) 5) = fun t =>
      -(6 / 5) * (u₀ + t * v 5) ^ 2 + 768 / (25 * Real.sqrt 15) * (ir - 1) := by
    ext t
    have hpt : dualBase ir + t • v =
        ![1 / Real.sqrt 15, 8 / Real.sqrt 15, 1 / Real.sqrt 15, 8 / Real.sqrt 15, 1,
          u₀ + t * v 5] := by
      ext k
      fin_cases k <;> simp [dualBase, s15, u₀, hv0, hv1, hv2z, hv3z, hv4]
    rw [hpt, hsixth]
  have hv5 : v 5 = 0 := by
    have hlu : HasDerivAt (fun t : ℝ => u₀ + t * v 5) (v 5) 0 := hl 5
    have hd := ((hlu.pow 2).const_mul (-(6 / 5))).add_const
      (768 / (25 * Real.sqrt 15) * (ir - 1))
    have hu := hd.unique (h5_eq ▸ hdir 5)
    simp only [zero_mul, add_zero, Nat.add_one_sub_one, pow_one] at hu
    have : -(12 / 5) * u₀ * v 5 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu₀_pos.ne')
  have hv_all : v = 0 := by
    ext k; fin_cases k <;> simp [hv0, hv1, hv2z, hv3z, hv4, hv5]
  exact sub_eq_zero.mp hv_all

/-- A ratio `sigma` is *transversally realized* for `m` conjugate pairs (`p = 2m`) if there exists a
`C^1` `2m`-parameter family `(a(y), b(y), b'(y))` of shared-real-part admissible pairs whose even
`inverseCoefficient` residual `invC(s(y), 2l) - sigma * invC(t(y), 2l)` vanishes at `y = 0` with
injective (hence invertible) real `2m x 2m` Jacobian. -/
private def SigmaRegular (m : ℕ) (σ : ℝ) : Prop :=
  ∃ (a b b' : (Fin (2 * m) → ℝ) → Fin m → ℝ),
    ContDiffAt ℝ 1 a 0 ∧ ContDiffAt ℝ 1 b 0 ∧ ContDiffAt ℝ 1 b' 0 ∧
    (∀ l, a 0 l < 0) ∧ Function.Injective (a 0) ∧
    (∀ l, 0 < b 0 l) ∧ (∀ l, 0 < b' 0 l) ∧ b 0 ≠ b' 0 ∧
    (∀ l : Fin m, inverseCoefficient (mkPairs (a 0) (b 0)) ⟨2 * l.val, by omega⟩ =
      (σ : ℂ) * inverseCoefficient (mkPairs (a 0) (b' 0)) ⟨2 * l.val, by omega⟩) ∧
    Function.Injective (fderiv ℝ (fun y : Fin (2 * m) → ℝ => fun i : Fin (2 * m) =>
      let l : Fin m := ⟨i.val / 2, by omega⟩
      let z := inverseCoefficient (mkPairs (a y) (b y)) ⟨2 * l.val, by omega⟩ -
        (σ : ℂ) * inverseCoefficient (mkPairs (a y) (b' y)) ⟨2 * l.val, by omega⟩
      if i.val % 2 = 0 then z.re else z.im) 0)

private lemma SigmaRegular.exists_counterexample {m : ℕ} {σ : ℝ} (h : SigmaRegular m σ) :
    ∃ s t : Fin (2 * m) → ℂ,
      Admissible m s ∧ Admissible m t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  rcases h with ⟨a, b, b', _, _, _, ha_neg, ha_inj, hb_pos, hb'_pos, hbb', heven, _⟩
  have hne_l : ∃ l, b 0 l ≠ b' 0 l := by
    by_contra hall
    exact hbb' (funext fun l => Classical.not_not.mp fun h => hall ⟨l, h⟩)
  rcases hne_l with ⟨l, hl⟩
  have hs := admissible_mkPairs ha_neg ha_inj hb_pos
  have ht := admissible_mkPairs ha_neg ha_inj hb'_pos
  exact ⟨mkPairs (a 0) (b 0), mkPairs (a 0) (b' 0), hs, ht,
    fun i => by simp [mkPairs_re], mkPairs_ne_of_ne hl,
    inverseCoefficient_eq_of_even hs ht heven⟩

/-- First-order vanishing of every coordinate of `f` at `0` implies first-order vanishing of
`dualSyzygy` along any smooth curve `x`. -/
private lemma dualSyzygy_hasDerivAt_zero (x f : ℝ → Fin 6 → ℝ)
    (hx : ∀ k : Fin 6, DifferentiableAt ℝ (fun t => x t k) 0)
    (hf0 : ∀ i : Fin 6, f 0 i = 0)
    (hfd : ∀ i : Fin 6, HasDerivAt (fun t => f t i) 0 0) :
    HasDerivAt (fun t => dualSyzygy (x t 4) (x t 0) (x t 1) (x t 2) (x t 3) (f t)) 0 0 := by
  have hml : ∀ {a b : ℝ → ℝ}, b 0 = 0 → DifferentiableAt ℝ a 0 → HasDerivAt b 0 0 →
      HasDerivAt (fun t => a t * b t) 0 0 := fun hb0 ha hb => by
    have h := ha.hasDerivAt.mul hb; rw [hb0, mul_zero, mul_zero, add_zero] at h; exact h
  have hmr : ∀ {a b : ℝ → ℝ}, a 0 = 0 → HasDerivAt a 0 0 → DifferentiableAt ℝ b 0 →
      HasDerivAt (fun t => a t * b t) 0 0 := fun ha0 ha hb => by
    have h := ha.mul hb.hasDerivAt; rw [ha0, zero_mul, zero_mul, add_zero] at h; exact h
  have ha0 : ∀ {a b : ℝ → ℝ}, HasDerivAt a 0 0 → HasDerivAt b 0 0 →
      HasDerivAt (fun t => a t + b t) 0 0 := fun ha hb => by
    have h := ha.add hb; rw [add_zero] at h; exact h
  have hs0 : ∀ {a b : ℝ → ℝ}, HasDerivAt a 0 0 → HasDerivAt b 0 0 →
      HasDerivAt (fun t => a t - b t) 0 0 := fun ha hb => by
    have h := ha.sub hb; rw [sub_zero] at h; exact h
  unfold dualSyzygy
  have hn : DifferentiableAt ℝ (fun t => x t 4 ^ 8) 0 := (hx 4).pow 8
  have hwd : DifferentiableAt ℝ (fun t => x t 2 + x t 4 ^ 8 * x t 0) 0 :=
    (hx 2).add (hn.mul (hx 0))
  have k3 := hmr (hf0 3) (hfd 3) ((hx 3).add (((differentiableAt_const 8).mul hn).mul (hx 0)))
  have k4 := hml (hf0 4) hn (hfd 4)
  have k5 := hmr (hf0 5) (hfd 5) ((hn.mul (hx 1)).add ((differentiableAt_const 8).mul (hx 2)))
  have k1 := hmr (by rw [hf0 1, mul_zero])
    (hml (hf0 1) ((differentiableAt_const 8).sub (hn.div_const 2)) (hfd 1)) hwd
  have k1' := hmr (by rw [hf0 1, mul_zero])
    (hml (hf0 1) (differentiableAt_const (1 / 2 : ℝ)) (hfd 1)) hwd
  have hsum0 : f 0 2 - f 0 3 * (x 0 3 + 8 * x 0 4 ^ 8 * x 0 0) + x 0 4 ^ 8 * f 0 4 -
      f 0 5 * (x 0 4 ^ 8 * x 0 1 + 8 * x 0 2) -
      (8 - x 0 4 ^ 8 / 2) * f 0 1 * (x 0 2 + x 0 4 ^ 8 * x 0 0) = 0 := by
    simp only [hf0, mul_zero, zero_mul, add_zero, sub_zero]
  have p1 := hmr hsum0 (hs0 (hs0 (ha0 (hs0 (hfd 2) k3) k4) k5) k1)
    ((differentiableAt_const 1).add (hn.mul ((hx 0).pow 2)))
  have p2 := hml (by simp only [hf0, mul_zero, zero_mul, add_zero])
    ((hn.mul (hn.add (differentiableAt_const 1))).mul ((hx 0).pow 2)) (ha0 (hfd 0) k1')
  exact hs0 p1 p2

/-- First-order vanishing of the raw `6`-component residual implies injectivity of its Jacobian
whenever `dualMap` has injective vertical Jacobian at `(q, xq)` with `q > 0`. -/
private lemma dualRaw_injective {ir q σ ε : ℝ} {xq : Fin 6 → ℝ} {rawMap : (Fin 6 → ℝ) → Fin 6 → ℝ}
    (hq_pos : 0 < q) (hσ_pos : 0 < σ) (hε_pos : 0 < ε) (hu_pos : 0 < xq 5)
    (hinjq : Function.Injective (fderiv ℝ (fun x => dualMap ir (q, x)) xq))
    (fAt : (Fin 6 → ℝ) → Fin 6 → ℝ)
    (hfC : ∀ i : Fin 6, ContDiff ℝ ⊤ (fun y : Fin 6 → ℝ => fAt (xq + y) i))
    (hf_fst : ∀ (x : Fin 6 → ℝ), dualMap ir (q, x) 0 = fAt x 0 ∧ dualMap ir (q, x) 1 = fAt x 1 ∧
      dualMap ir (q, x) 2 = fAt x 2 ∧ dualMap ir (q, x) 3 = fAt x 3 ∧
      dualMap ir (q, x) 4 = fAt x 4 ∧
      dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) (fAt x) = q * dualMap ir (q, x) 5)
    (hf_zero : ∀ i : Fin 6, fAt xq i = 0)
    (hraw_eq : ∀ y : Fin 6 → ℝ,
      rawMap y 0 = 16 * σ / ε ^ 16 * fAt (xq + y) 0 ∧
      rawMap y 1 = 16 * σ / ε ^ 16 * fAt (xq + y) 1 ∧
      rawMap y 2 = 16 * σ / ε ^ 12 * fAt (xq + y) 2 ∧
      rawMap y 3 = 16 * σ / ε ^ 8 * fAt (xq + y) 3 ∧
      rawMap y 4 = 16 * σ * (xq 5 + y 5) / ε ^ 15 * fAt (xq + y) 4 ∧
      rawMap y 5 = 16 * σ * (xq 5 + y 5) ^ 2 / ε ^ 14 * fAt (xq + y) 5) :
    Function.Injective (fderiv ℝ rawMap 0) := by
  let cFn : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i y =>
    match i.val with
    | 0 => 16 * σ / ε ^ 16
    | 1 => 16 * σ / ε ^ 16
    | 2 => 16 * σ / ε ^ 12
    | 3 => 16 * σ / ε ^ 8
    | 4 => 16 * σ * (xq 5 + y 5) / ε ^ 15
    | _ => 16 * σ * (xq 5 + y 5) ^ 2 / ε ^ 14
  have hcC : ∀ i : Fin 6, ContDiff ℝ ⊤ (cFn i) := by
    have hy5 : ContDiff ℝ ⊤ (fun y : Fin 6 → ℝ => xq 5 + y 5) :=
      contDiff_const.add (contDiff_apply ℝ ℝ 5)
    intro ⟨k, hk⟩
    match k with
    | 0 => exact contDiff_const
    | 1 => exact contDiff_const
    | 2 => exact contDiff_const
    | 3 => exact contDiff_const
    | 4 => exact (contDiff_const.mul hy5).div_const _
    | 5 => exact (contDiff_const.mul (hy5.pow 2)).div_const _
    | n + 6 => omega
  have hc0_ne : ∀ i : Fin 6, cFn i 0 ≠ 0 := by
    intro ⟨k, hk⟩
    match k with
    | 0 => change 16 * σ / ε ^ 16 ≠ 0; positivity
    | 1 => change 16 * σ / ε ^ 16 ≠ 0; positivity
    | 2 => change 16 * σ / ε ^ 12 ≠ 0; positivity
    | 3 => change 16 * σ / ε ^ 8 ≠ 0; positivity
    | 4 => change 16 * σ * (xq 5 + 0) / ε ^ 15 ≠ 0; rw [add_zero]; positivity
    | 5 => change 16 * σ * (xq 5 + 0) ^ 2 / ε ^ 14 ≠ 0; rw [add_zero]; positivity
    | n + 6 => omega
  have hraw_cf : ∀ (i : Fin 6) (y : Fin 6 → ℝ), rawMap y i = cFn i y * fAt (xq + y) i := by
    intro ⟨k, hk⟩ y
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hraw_eq y
    match k with
    | 0 => exact r0
    | 1 => exact r1
    | 2 => exact r2
    | 3 => exact r3
    | 4 => exact r4
    | 5 => exact r5
    | n + 6 => omega
  have hraw_diff : DifferentiableAt ℝ rawMap 0 := by
    rw [differentiableAt_pi]; intro i
    have hci : ContDiff ℝ ⊤ (fun y => rawMap y i) := by
      have he : (fun y => rawMap y i) = fun y => cFn i y * fAt (xq + y) i := funext (hraw_cf i)
      rw [he]; exact (hcC i).mul (hfC i)
    exact (hci.contDiffAt.of_le le_top).differentiableAt one_ne_zero
  intro v₁ v₂ hfv
  let v : Fin 6 → ℝ := v₁ - v₂
  have hfv0 : fderiv ℝ rawMap 0 v = 0 := by simp [v, map_sub, hfv]
  have htv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hf_v : ∀ i : Fin 6, HasDerivAt (fun t : ℝ => fAt (xq + t • v) i) 0 0 := by
    intro i
    have h0d : HasFDerivAt rawMap (fderiv ℝ rawMap 0) ((0 : ℝ) • v) := by
      simpa using hraw_diff.hasFDerivAt
    have hr : HasDerivAt (fun t : ℝ => rawMap (t • v) i) 0 0 := by
      simpa [hfv0] using (hasDerivAt_pi.mp (h0d.comp_hasDerivAt (0 : ℝ) htv)) i
    rw [show (fun t : ℝ => rawMap (t • v) i) = fun t => cFn i (t • v) * fAt (xq + t • v) i from
      funext fun t => hraw_cf i (t • v)] at hr
    have hcd : DifferentiableAt ℝ (fun t : ℝ => cFn i (t • v)) 0 :=
      (((hcC i).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp (0 : ℝ)
        htv.differentiableAt
    have hfd : DifferentiableAt ℝ (fun t : ℝ => fAt (xq + t • v) i) 0 :=
      (((hfC i).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp (0 : ℝ)
        htv.differentiableAt
    have hfd' : HasDerivAt (fun t : ℝ => fAt (xq + t • v) i)
        (deriv (fun t : ℝ => fAt (xq + t • v) i) 0) 0 := hfd.hasDerivAt
    have hu := (hcd.hasDerivAt.mul hfd').unique hr
    have hf0i : fAt (xq + 0) i = 0 := by rw [add_zero]; exact hf_zero i
    rw [zero_smul, hf0i, mul_zero, zero_add] at hu
    rw [(mul_eq_zero.mp hu).resolve_left (hc0_ne i)] at hfd'
    exact hfd'
  have htx : HasDerivAt (fun t : ℝ => xq + t • v) v 0 := by simpa using htv.const_add xq
  have hsyz_v := dualSyzygy_hasDerivAt_zero (fun t => xq + t • v) (fun t => fAt (xq + t • v))
    (fun k => (differentiableAt_const (xq k)).add (differentiableAt_id.mul_const (v k)))
    (fun i => by rw [zero_smul, add_zero]; exact hf_zero i) hf_v
  have h5_v : HasDerivAt (fun t : ℝ => dualMap ir (q, xq + t • v) 5) 0 0 := by
    have he : (fun t : ℝ => dualMap ir (q, xq + t • v) 5) = fun t =>
        q⁻¹ * dualSyzygy ((xq + t • v) 4) ((xq + t • v) 0) ((xq + t • v) 1)
          ((xq + t • v) 2) ((xq + t • v) 3) (fAt (xq + t • v)) := by
      ext t; rw [(hf_fst (xq + t • v)).2.2.2.2.2, inv_mul_cancel_left₀ hq_pos.ne']
    rw [he]; have h := hsyz_v.const_mul q⁻¹; rw [mul_zero] at h; exact h
  have hdual_v : HasDerivAt (fun t : ℝ => dualMap ir (q, xq + t • v)) 0 0 := by
    rw [hasDerivAt_pi]; intro ⟨k, hk⟩
    match k with
    | 0 =>
        change HasDerivAt (fun t => dualMap ir (q, xq + t • v) 0) 0 0
        rw [show (fun t => dualMap ir (q, xq + t • v) 0) = _ from
          funext fun t => (hf_fst (xq + t • v)).1]
        exact hf_v 0
    | 1 =>
        change HasDerivAt (fun t => dualMap ir (q, xq + t • v) 1) 0 0
        rw [show (fun t => dualMap ir (q, xq + t • v) 1) = _ from
          funext fun t => (hf_fst (xq + t • v)).2.1]
        exact hf_v 1
    | 2 =>
        change HasDerivAt (fun t => dualMap ir (q, xq + t • v) 2) 0 0
        rw [show (fun t => dualMap ir (q, xq + t • v) 2) = _ from
          funext fun t => (hf_fst (xq + t • v)).2.2.1]
        exact hf_v 2
    | 3 =>
        change HasDerivAt (fun t => dualMap ir (q, xq + t • v) 3) 0 0
        rw [show (fun t => dualMap ir (q, xq + t • v) 3) = _ from
          funext fun t => (hf_fst (xq + t • v)).2.2.2.1]
        exact hf_v 3
    | 4 =>
        change HasDerivAt (fun t => dualMap ir (q, xq + t • v) 4) 0 0
        rw [show (fun t => dualMap ir (q, xq + t • v) 4) = _ from
          funext fun t => (hf_fst (xq + t • v)).2.2.2.2.1]
        exact hf_v 4
    | 5 => exact h5_v
    | n + 6 => omega
  have hdual_diff : DifferentiableAt ℝ (fun x => dualMap ir (q, x)) xq :=
    (((dualMap_contDiff ir).contDiffAt.of_le le_top).differentiableAt one_ne_zero).comp
      xq (hasFDerivAt_prodMk_right q xq).differentiableAt
  have hdd : HasFDerivAt (fun x => dualMap ir (q, x))
      (fderiv ℝ (fun x => dualMap ir (q, x)) xq) (xq + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hdual_diff.hasFDerivAt
  have hfd : fderiv ℝ (fun x => dualMap ir (q, x)) xq v = 0 := by
    have hcomp_v := hdd.comp_hasDerivAt (0 : ℝ) htx
    change HasDerivAt (fun t : ℝ => dualMap ir (q, xq + t • v)) _ 0 at hcomp_v
    exact hcomp_v.unique hdual_v
  exact sub_eq_zero.mp (hinjq (by rw [hfd, map_zero]))

/-- Direct coordinate accessors linking `dualMap` to `dualSplitS - dualSplitT`. -/
private lemma dualMap_coords (ir q : ℝ) (x : Fin 6 → ℝ) :
    let f : Fin 6 → ℝ := fun i =>
      QSplit.ev q (QSplit.sub (dualSplitS ir q (x 4) (x 0) (x 1) (x 5) i)
        (dualSplitT q (x 2) (x 3) (x 5) i))
    dualMap ir (q, x) 0 = f 0 ∧ dualMap ir (q, x) 1 = f 1 ∧
      dualMap ir (q, x) 2 = f 2 ∧ dualMap ir (q, x) 3 = f 3 ∧
      dualMap ir (q, x) 4 = f 4 ∧
      dualSyzygy (x 4) (x 0) (x 1) (x 2) (x 3) f = q * dualMap ir (q, x) 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, dualSyzygy_ev_eq_q_mul ir (q, x)⟩

/-- Smoothness of the shifted `dualSplitS - dualSplitT` evaluation map. -/
private lemma dualSplit_shift_contDiff (ir q : ℝ) (xq : Fin 6 → ℝ) (i : Fin 6) :
    ContDiff ℝ ⊤ (fun y : Fin 6 → ℝ =>
      QSplit.ev q (QSplit.sub
        (dualSplitS ir q ((xq + y) 4) ((xq + y) 0) ((xq + y) 1) ((xq + y) 5) i)
        (dualSplitT q ((xq + y) 2) ((xq + y) 3) ((xq + y) 5) i))) := by
  have hsh : ∀ F : ℝ × (Fin 6 → ℝ) → ℝ, ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ (fun y => F (q, xq + y)) :=
    fun _ hF => hF.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
  exact hsh _ ((dualSplit_ev_contDiff ir).1 i)

/-- Every `sigma in (0, 1)` is transversally realized at `m = 3` (`p = 6`). -/
private theorem sigmaRegular_three_of_mem_Ioo {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 1) :
    SigmaRegular 3 σ := by
  let ρ : ℝ := σ ^ ((1 : ℝ) / 8)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hσ_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hσ_pos.le hσ_lt (by norm_num)
  have hρ_pow : ρ ^ 8 = σ := by
    dsimp [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ_pos.le]
    norm_num
  let ir : ℝ := ρ⁻¹
  have hir : 1 < ir := one_lt_inv₀ hρ_pos |>.mpr hρ_lt
  obtain ⟨h0, hinj⟩ := dualMap_zero_and_injective hir
  obtain ⟨g, hg0, hg_cont, hg_zero, hg_inj⟩ := exists_implicit_curve
    (((dualMap_contDiff ir).contDiffAt).of_le le_top) h0 hinj
  have hc : ∀ k : Fin 6, ContinuousAt (fun q => g q k) 0 :=
    fun k => ContinuousAt.comp (g := fun x : Fin 6 → ℝ => x k) (continuousAt_apply k _) hg_cont
  have hs15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hd0_pos : 0 < (1 : ℝ) / Real.sqrt 15 := div_pos zero_lt_one hs15_pos
  have hb0_pos : 0 < (8 : ℝ) / Real.sqrt 15 := div_pos (by norm_num) hs15_pos
  have hu0_pos : 0 < dualBase ir 5 :=
    Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) (by positivity)) (sub_pos.mpr hir))
  have hbounds : ∀ᶠ q in 𝓝 (0 : ℝ),
      0 < g q 0 ∧ 0 < g q 1 ∧ 0 < g q 2 ∧ 0 < g q 3 ∧ 0 < g q 4 ∧ 0 < g q 5 ∧
        g q 4 * ρ < 1 ∧ g q 5 < 2 * dualBase ir 5 := by
    have p0 := (hc 0).eventually (Ioi_mem_nhds (show 0 < g 0 0 by rw [hg0]; exact hd0_pos))
    have p1 := (hc 1).eventually (Ioi_mem_nhds (show 0 < g 0 1 by rw [hg0]; exact hb0_pos))
    have p2 := (hc 2).eventually (Ioi_mem_nhds (show 0 < g 0 2 by rw [hg0]; exact hd0_pos))
    have p3 := (hc 3).eventually (Ioi_mem_nhds (show 0 < g 0 3 by rw [hg0]; exact hb0_pos))
    have p4 := (hc 4).eventually (Ioi_mem_nhds (show (0 : ℝ) < g 0 4 by simp [hg0, dualBase]))
    have p5 := (hc 5).eventually (Ioi_mem_nhds (show 0 < g 0 5 by rw [hg0]; exact hu0_pos))
    have p4r := ((hc 4).mul continuousAt_const).eventually
      (Iio_mem_nhds (show g 0 4 * ρ < 1 by simp [hg0, dualBase, hρ_lt]))
    have p5u := (hc 5).eventually (Iio_mem_nhds (show g 0 5 < 2 * dualBase ir 5 by
      rw [hg0]; linarith))
    filter_upwards [p0, p1, p2, p3, p4, p5, p4r, p5u] with q a0 a1 a2 a3 a4 a5 a4r a5u
    exact ⟨a0, a1, a2, a3, a4, a5, a4r, a5u⟩
  rcases Metric.eventually_nhds_iff.mp ((hg_zero.and hg_inj).and hbounds) with ⟨δ, hδ, hball⟩
  -- Pick ε > 0 small enough that q = ε^2 < δ, ε^4 < u * ε < 1, and ε < 1.
  let ε₁ : ℝ := min (Real.sqrt (δ / 2)) (min (1 / 2) (1 / (2 * dualBase ir 5 + 1)))
  have hε₁_pos : 0 < ε₁ := by
    refine lt_min (Real.sqrt_pos.mpr (half_pos hδ)) (lt_min (by norm_num) ?_)
    exact div_pos zero_lt_one (by linarith)
  -- Ensure ε^3 < g (ε^2) 5 via continuity of g 5 at 0.
  have hlt_u : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ^ 3 < g (ε ^ 2) 5 := by
    have hsq0 : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := continuousAt_id.pow 2
    have h1 : ContinuousAt (fun ε : ℝ => g (ε ^ 2) 5) 0 :=
      ContinuousAt.comp (g := fun q => g q 5) (f := fun ε : ℝ => ε ^ 2)
        (by simpa using hc 5) hsq0
    have h2 : ContinuousAt (fun ε : ℝ => ε ^ 3) 0 := continuousAt_id.pow 3
    have hlt0 : (0 : ℝ) < g ((0 : ℝ) ^ 2) 5 - (0 : ℝ) ^ 3 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, hg0]
      exact hu0_pos
    filter_upwards [(h1.sub h2).eventually (Ioi_mem_nhds hlt0)] with ε hε
    change 0 < g (ε ^ 2) 5 - ε ^ 3 at hε
    linarith
  rcases Metric.eventually_nhds_iff.mp hlt_u with ⟨δ₂, hδ₂, hball₂⟩
  let ε : ℝ := min (ε₁ / 2) (δ₂ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₁_pos) (half_pos hδ₂)
  have hε_lt₁ : ε < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁_pos)
  let q : ℝ := ε ^ 2
  have hq_pos : 0 < q := sq_pos_of_pos hε_pos
  have hq_lt : q < δ := by
    have hle : ε < Real.sqrt (δ / 2) := hε_lt₁.trans_le (min_le_left _ _)
    have hsq : ε ^ 2 < δ / 2 := by
      calc ε ^ 2 < (Real.sqrt (δ / 2)) ^ 2 :=
            pow_lt_pow_left₀ hle hε_pos.le (by norm_num)
        _ = δ / 2 := Real.sq_sqrt (half_pos hδ).le
    linarith
  obtain ⟨⟨hFq, hinjq⟩, hd_p, hb2_p, hw_p, ht1_p, hν_p, hu_p, hνρ_lt, hu_lt⟩ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos]; exact hq_lt)
  have hε3_lt : ε ^ 3 < g q 5 :=
    hball₂ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂))
  have huε_lt1 : g q 5 * ε < 1 := by
    have hε_u : ε < 1 / (2 * dualBase ir 5 + 1) :=
      hε_lt₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 2 * dualBase ir 5 + 1 := by linarith
    have : g q 5 * ε < (2 * dualBase ir 5) * (1 / (2 * dualBase ir 5 + 1)) :=
      mul_lt_mul'' hu_lt hε_u hu_p.le hε_pos.le
    have hfr : 2 * dualBase ir 5 * (1 / (2 * dualBase ir 5 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hden]; linarith
    linarith
  have hε4_lt : ε ^ 4 < g q 5 * ε := by
    have := mul_lt_mul_of_pos_right hε3_lt hε_pos
    simpa [pow_succ] using this
  let xq : Fin 6 → ℝ := g q
  let aF : (Fin 6 → ℝ) → Fin 3 → ℝ := fun y => ![-1, -ε ^ 4, -(xq 5 + y 5) * ε]
  let bF : (Fin 6 → ℝ) → Fin 3 → ℝ := fun y =>
    ![(xq 4 + y 4) * ρ / q, (xq 4 + y 4) * ρ / q + (xq 0 + y 0), xq 1 + y 1]
  let b'F : (Fin 6 → ℝ) → Fin 3 → ℝ := fun y =>
    ![1 / q, xq 3 + y 3, 1 / q + (xq 2 + y 2)]
  have haC : ContDiff ℝ ⊤ aF := by
    rw [contDiff_pi]; intro l; fin_cases l
    · exact contDiff_const
    · exact contDiff_const
    · exact ((contDiff_const.add (contDiff_apply ℝ ℝ 5)).neg).mul contDiff_const
  have hbC : ContDiff ℝ ⊤ bF := by
    have h40 : ContDiff ℝ ⊤ (fun y : Fin 6 → ℝ => (xq 4 + y 4) * ρ / q) :=
      ((contDiff_const.add (contDiff_apply ℝ ℝ 4)).mul contDiff_const).div_const _
    rw [contDiff_pi]; intro l; fin_cases l
    · exact h40
    · exact h40.add (contDiff_const.add (contDiff_apply ℝ ℝ 0))
    · exact contDiff_const.add (contDiff_apply ℝ ℝ 1)
  have hb'C : ContDiff ℝ ⊤ b'F := by
    rw [contDiff_pi]; intro l; fin_cases l
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_apply ℝ ℝ 3)
    · exact contDiff_const.add (contDiff_const.add (contDiff_apply ℝ ℝ 2))
  have ha0_neg : ∀ l : Fin 3, aF 0 l < 0 := fun l => by
    fin_cases l
    · change (-1 : ℝ) < 0; norm_num
    · change -ε ^ 4 < 0; exact neg_lt_zero.mpr (by positivity)
    · change -(xq 5 + 0) * ε < 0; rw [add_zero, neg_mul]
      exact neg_lt_zero.mpr (mul_pos hu_p hε_pos)
  have ha0_inj : Function.Injective (aF 0) := by
    have h01 : aF 0 0 ≠ aF 0 1 := by
      change (-1 : ℝ) ≠ -ε ^ 4; exact (neg_lt_neg (hε4_lt.trans huε_lt1)).ne
    have h02 : aF 0 0 ≠ aF 0 2 := by
      change (-1 : ℝ) ≠ -(xq 5 + 0) * ε; rw [add_zero, neg_mul]; exact (neg_lt_neg huε_lt1).ne
    have h12 : aF 0 1 ≠ aF 0 2 := by
      change -ε ^ 4 ≠ -(xq 5 + 0) * ε; rw [add_zero, neg_mul]; exact (neg_lt_neg hε4_lt).ne'
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
  have hb0_p : ∀ l : Fin 3, 0 < bF 0 l := fun l => by
    fin_cases l
    · change 0 < (xq 4 + 0) * ρ / q; rw [add_zero]; exact div_pos (mul_pos hν_p hρ_pos) hq_pos
    · change 0 < (xq 4 + 0) * ρ / q + (xq 0 + 0); rw [add_zero, add_zero]
      exact add_pos (div_pos (mul_pos hν_p hρ_pos) hq_pos) hd_p
    · change 0 < xq 1 + 0; rw [add_zero]; exact hb2_p
  have hb'0_p : ∀ l : Fin 3, 0 < b'F 0 l := fun l => by
    fin_cases l
    · change 0 < 1 / q; exact div_pos zero_lt_one hq_pos
    · change 0 < xq 3 + 0; rw [add_zero]; exact ht1_p
    · change 0 < 1 / q + (xq 2 + 0); rw [add_zero]; exact add_pos (div_pos zero_lt_one hq_pos) hw_p
  have hbb'_ne : bF 0 ≠ b'F 0 := by
    intro heq
    have h00 := congrFun heq 0
    simp only [bF, b'F, xq, Pi.zero_apply, add_zero, Matrix.cons_val_zero] at h00
    have : g q 4 * ρ = 1 := (div_left_inj' hq_pos.ne').mp h00
    linarith
  -- Relate raw residuals R(y) to f(xq + y) and thence to dualMap ir (q, xq + y).
  let fMap : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x i =>
    QSplit.ev q (QSplit.sub (dualSplitS ir q (x 4) (x 0) (x 1) (x 5) i)
      (dualSplitT q (x 2) (x 3) (x 5) i))
  let rawMap : (Fin 6 → ℝ) → Fin 6 → ℝ := fun y i =>
    let l : Fin 3 := ⟨i.val / 2, by omega⟩
    let z := inverseCoefficient (mkPairs (aF y) (bF y)) ⟨2 * l.val, by omega⟩ -
      (σ : ℂ) * inverseCoefficient (mkPairs (aF y) (b'F y)) ⟨2 * l.val, by omega⟩
    if i.val % 2 = 0 then z.re else z.im
  have hraw_eq : ∀ y : Fin 6 → ℝ,
      rawMap y 0 = 16 * σ / ε ^ 16 * fMap (xq + y) 0 ∧
      rawMap y 1 = 16 * σ / ε ^ 16 * fMap (xq + y) 1 ∧
      rawMap y 2 = 16 * σ / ε ^ 12 * fMap (xq + y) 2 ∧
      rawMap y 3 = 16 * σ / ε ^ 8 * fMap (xq + y) 3 ∧
      rawMap y 4 = 16 * σ * (xq 5 + y 5) / ε ^ 15 * fMap (xq + y) 4 ∧
      rawMap y 5 = 16 * σ * (xq 5 + y 5) ^ 2 / ε ^ 14 * fMap (xq + y) 5 := by
    intro y
    obtain ⟨h0e, h2e, h4e⟩ := dualSplit_eq_inverseCoefficient
      (ν := xq 4 + y 4) (d := xq 0 + y 0) (b₂ := xq 1 + y 1)
      (w := xq 2 + y 2) (t₁ := xq 3 + y 3) (u := xq 5 + y 5) hρ_pos.ne' hε_pos.ne'
    have h0r := congrArg Complex.re h0e
    have h0i := congrArg Complex.im h0e
    have h2r := congrArg Complex.re h2e
    have h2i := congrArg Complex.im h2e
    have h4r := congrArg Complex.re h4e
    have h4i := congrArg Complex.im h4e
    simp only [hρ_pow] at h0r h0i h2r h2i h4r h4i
    exact ⟨h0r, h0i, h2r, h2i, h4r, h4i⟩
  -- Deduce fMap xq = 0 from dualMap ir (q, xq) = 0 and the syzygy identity.
  have hf_zero : ∀ i : Fin 6, fMap xq i = 0 := by
    have hFc : ∀ i : Fin 6, dualMap ir (q, xq) i = 0 := fun i => congrFun hFq i
    have hf0 : fMap xq 0 = 0 := hFc 0
    have hf1 : fMap xq 1 = 0 := hFc 1
    have hf2 : fMap xq 2 = 0 := hFc 2
    have hf3 : fMap xq 3 = 0 := hFc 3
    have hf4 : fMap xq 4 = 0 := hFc 4
    have hsyz := dualSyzygy_ev_eq_q_mul ir (q, xq)
    change dualSyzygy (xq 4) (xq 0) (xq 1) (xq 2) (xq 3) (fMap xq) =
      q * dualMap ir (q, xq) 5 at hsyz
    rw [hFc 5, mul_zero] at hsyz
    unfold dualSyzygy at hsyz
    rw [hf0, hf1, hf2, hf3, hf4] at hsyz
    have hc5_pos : 0 < (xq 4 ^ 8 * xq 1 + 8 * xq 2) * (1 + xq 4 ^ 8 * xq 0 ^ 2) :=
      mul_pos (add_pos (mul_pos (pow_pos hν_p 8) hb2_p) (mul_pos (by norm_num) hw_p))
        (add_pos zero_lt_one (mul_pos (pow_pos hν_p 8) (pow_pos hd_p 2)))
    have hf5 : fMap xq 5 = 0 := by
      have : -(fMap xq 5 * ((xq 4 ^ 8 * xq 1 + 8 * xq 2) * (1 + xq 4 ^ 8 * xq 0 ^ 2))) = 0 := by
        linarith
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hc5_pos.ne'
    intro i; fin_cases i <;> assumption
  have heven0 : ∀ l : Fin 3,
      inverseCoefficient (mkPairs (aF 0) (bF 0)) ⟨2 * l.val, by omega⟩ =
        (σ : ℂ) * inverseCoefficient (mkPairs (aF 0) (b'F 0)) ⟨2 * l.val, by omega⟩ := by
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hraw_eq 0
    simp only [add_zero, hf_zero, mul_zero] at r0 r1 r2 r3 r4 r5
    intro l
    fin_cases l
    · exact sub_eq_zero.mp (Complex.ext r0 r1)
    · exact sub_eq_zero.mp (Complex.ext r2 r3)
    · exact sub_eq_zero.mp (Complex.ext r4 r5)
  have hraw_inj : Function.Injective (fderiv ℝ rawMap 0) :=
    dualRaw_injective hq_pos hσ_pos hε_pos hu_p hinjq fMap
      (dualSplit_shift_contDiff ir q xq) (dualMap_coords ir q) hf_zero hraw_eq
  exact ⟨aF, bF, b'F, haC.contDiffAt.of_le le_top, hbC.contDiffAt.of_le le_top,
    hb'C.contDiffAt.of_le le_top, ha0_neg, ha0_inj, hb0_p, hb'0_p, hbb'_ne, heven0, hraw_inj⟩

/-- **Theorem 5a (Complete positive non-unit ratio spectrum at `(p, m) = (6, 3)`)**: for every
positive real number `sigma != 1`, there exist distinct admissible tuples `s, t : Fin 6 -> C`
with `(s_i).re = (t_i).re` for all `i` such that `inverseCoefficient s i = sigma *
inverseCoefficient t i` for every `i : Fin 6`. -/
theorem full_ratio_spectrum_six_three {σ : ℝ} (hσ_pos : 0 < σ) (hσ_ne : σ ≠ 1) :
    ∃ s t : Fin 6 → ℂ,
      Admissible 3 s ∧ Admissible 3 t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
  · exact (sigmaRegular_three_of_mem_Ioo hσ_pos hlt).exists_counterexample
  · have hinv_pos : 0 < σ⁻¹ := inv_pos.mpr hσ_pos
    have hinv_lt : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    obtain ⟨t, s, ht, hs, hre, hne, hrel⟩ :=
      (sigmaRegular_three_of_mem_Ioo hinv_pos hinv_lt).exists_counterexample
    refine ⟨s, t, hs, ht, fun i => (hre i).symm, hne.symm, fun i => ?_⟩
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    rw [hrel i, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hσc, one_mul]

/-- **Theorem 5b (Complete positive non-unit constant numerator spectrum at `(p, m) = (6, 3)`)**:
for every positive real `c != 1`, there exist distinct admissible tuples `s, t : Fin 6 -> C`
sharing all real parts whose substituted numerator polynomial is `Q_{s, t}(X) = C(c)`. -/
theorem full_constant_numerator_spectrum_six_three {c : ℝ} (hc_pos : 0 < c) (hc_ne : c ≠ 1) :
    ∃ s t : Fin 6 → ℂ,
      Admissible 3 s ∧ Admissible 3 t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        substitutedNumerator s t = Polynomial.C (c : ℂ) := by
  have hinv_ne : c⁻¹ ≠ 1 := fun h => hc_ne (inv_eq_one.mp h)
  obtain ⟨s, t, hs, ht, hre, hne, hrel⟩ :=
    full_ratio_spectrum_six_three (inv_pos.mpr hc_pos) hinv_ne
  refine ⟨s, t, hs, ht, hre, hne, ?_⟩
  rw [substitutedNumerator_eq_C_iff (by omega) (by omega) hs ht]
  intro i
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  rw [hrel i, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hcc, one_mul]

/-! ### Section 6: Trigonometric cone-at-infinity induction for all `m >= 3` at `p = 2m` -/

/-- The angle-ratio function `h_m(theta) = (sin theta / sin(theta + delta_m)) *
(cos(theta + delta_m) / cos theta)^{4m - 2}` with `delta_m = 2 * pi / (4m + 1)` governing the
appended conjugate pair at infinity in the induction from `m` to `m + 1`. -/
private noncomputable def coneRatio (m : ℕ) (θ : ℝ) : ℝ :=
  let δ := 2 * Real.pi / (4 * (m : ℝ) + 1)
  Real.sin θ / Real.sin (θ + δ) * (Real.cos (θ + δ) / Real.cos θ) ^ (4 * m - 2)

/-- Uniform lower bound `coneRatio m (1 / (2 * (4m + 1))) > 1 / 65536` for every `m >= 3`, yielding
by intermediate value a solution `theta_* in (0, 1 / (2 * (4m + 1)))` to `coneRatio m theta_* =
sigma_0` for every `sigma_0 in (0, 1 / 65536]`, together with strict positivity of the `2 x 2`
cone Jacobian factor. -/
private lemma exists_cone_angle {m : ℕ} (hm : 3 ≤ m) {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ (1 : ℝ) / 65536) :
    let δ := 2 * Real.pi / (4 * (m : ℝ) + 1)
    ∃ θ : ℝ, 0 < θ ∧ θ + δ < Real.pi / 4 ∧
      coneRatio m θ = σ₀ ∧
      (4 * (m : ℝ) + 2) * Real.sin θ * Real.sin (θ + δ) < Real.cos θ * Real.cos (θ + δ) := by
  intro δ
  let N : ℝ := 4 * (m : ℝ) + 1
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hN_ge : (13 : ℝ) ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let θ₁ : ℝ := 1 / (2 * N)
  have hθ₁_pos : 0 < θ₁ := div_pos zero_lt_one (by linarith)
  have hδ_pos : 0 < δ := div_pos (by linarith) hN_pos
  have hθ₁δ_lt : θ₁ + δ < 7 / N := by
    change 1 / (2 * N) + 2 * Real.pi / N < 7 / N
    have h1 : 1 / (2 * N) + 2 * Real.pi / N = (1 + 4 * Real.pi) / (2 * N) := by
      field_simp [hN_pos.ne']; ring
    have h2 : 7 / N = 14 / (2 * N) := by rw [← div_div]; ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have h7N_lt_pi4 : 7 / N < Real.pi / 4 := by
    have hle : 7 / N ≤ 7 / 13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge
    linarith
  have hsin_θ₁ : 3 / (8 * N) < Real.sin θ₁ := by
    have hsc := Real.sin_gt_sub_cube hθ₁_pos
    have hθ₁_le : θ₁ ≤ 1 / 26 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hθ₁_sq : θ₁ ^ 2 ≤ 1 / 676 := by nlinarith
    have hsub : 3 / (8 * N) ≤ θ₁ - θ₁ ^ 3 / 6 := by
      have : 3 / (8 * N) = (3 / 4) * θ₁ := by dsimp [θ₁]; rw [← div_div, ← div_div]; ring
      rw [this]
      have : θ₁ ^ 3 = θ₁ * θ₁ ^ 2 := by ring
      nlinarith
    linarith
  have hsin_θ₁δ_pos : 0 < Real.sin (θ₁ + δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_θ₁δ_lt : Real.sin (θ₁ + δ) < 7 / N :=
    (Real.sin_lt (by linarith)).trans hθ₁δ_lt
  have hratio_sin : 3 / 56 < Real.sin θ₁ / Real.sin (θ₁ + δ) := by
    rw [div_lt_div_iff₀ (by norm_num) hsin_θ₁δ_pos]
    have h1 : 3 * Real.sin (θ₁ + δ) < 21 / N := by
      have := mul_lt_mul_of_pos_left hsin_θ₁δ_lt (by norm_num : (0 : ℝ) < 3)
      linarith [show 3 * (7 / N) = 21 / N by ring]
    have h2 : 21 / N < 56 * Real.sin θ₁ := by
      have := mul_lt_mul_of_pos_left hsin_θ₁ (by norm_num : (0 : ℝ) < 56)
      have heq : 56 * (3 / (8 * N)) = 21 / N := by rw [← div_div]; ring
      linarith
    linarith
  have hcos_ratio : (1 : ℝ) / 81 < (Real.cos (θ₁ + δ) / Real.cos θ₁) ^ (4 * m - 2) := by
    have hcos_θ₁_pos : 0 < Real.cos θ₁ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos_θ₁_le : Real.cos θ₁ ≤ 1 := Real.cos_le_one θ₁
    have hcos_lb : 1 - 25 / N ^ 2 ≤ Real.cos (θ₁ + δ) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ₁ + δ)
      have hsq : (θ₁ + δ) ^ 2 < 49 / N ^ 2 := by
        calc (θ₁ + δ) ^ 2 < (7 / N) ^ 2 :=
              pow_lt_pow_left₀ hθ₁δ_lt (by linarith) (by norm_num)
          _ = 49 / N ^ 2 := by rw [div_pow]; norm_num
      have : (θ₁ + δ) ^ 2 / 2 ≤ 25 / N ^ 2 := by
        have hpos : 0 < 1 / N ^ 2 := by positivity
        have : 49 / N ^ 2 / 2 = (49 / 2) * (1 / N ^ 2) := by ring
        have h2 : 25 / N ^ 2 = 25 * (1 / N ^ 2) := by ring
        linarith
      linarith
    have hx_le : 25 / N ^ 2 ≤ 1 / 2 := by
      have hN2 : (169 : ℝ) ≤ N ^ 2 := by nlinarith
      have : 25 / N ^ 2 ≤ 25 / 169 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
      linarith
    have hexp_le : Real.exp (-(50 / N ^ 2)) ≤ 1 - 25 / N ^ 2 := by
      let x : ℝ := 25 / N ^ 2
      have hx_nn : 0 ≤ x := by positivity
      have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
      have h2 : Real.exp (-(2 * x)) ≤ (1 + 2 * x)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      have h3 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
        rw [inv_le_comm₀ (by linarith) (by linarith)]
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        nlinarith
      have heq : -(50 / N ^ 2) = -(2 * x) := by dsimp [x]; ring
      rw [heq]
      exact h2.trans h3
    have hdiv_ge : Real.exp (-(50 / N ^ 2)) ≤ Real.cos (θ₁ + δ) / Real.cos θ₁ :=
      (hexp_le.trans hcos_lb).trans
        (le_div_self (by linarith [Real.exp_pos (-(50 / N ^ 2))]) hcos_θ₁_pos hcos_θ₁_le)
    have hpow_ge : Real.exp (-4) ≤ (Real.cos (θ₁ + δ) / Real.cos θ₁) ^ (4 * m - 2) := by
      have h1 : (Real.exp (-(50 / N ^ 2))) ^ (4 * m - 2) ≤
          (Real.cos (θ₁ + δ) / Real.cos θ₁) ^ (4 * m - 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hdiv_ge _
      rw [← Real.exp_nat_mul] at h1
      have hcast : ((4 * m - 2 : ℕ) : ℝ) ≤ N := by
        have hle : ((4 * m - 2 : ℕ) : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        simpa [N] using hle
      have hexp_arg : (-4 : ℝ) ≤ ((4 * m - 2 : ℕ) : ℝ) * -(50 / N ^ 2) := by
        have h2 : ((4 * m - 2 : ℕ) : ℝ) * (50 / N ^ 2) ≤ N * (50 / N ^ 2) :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
        have h3 : N * (50 / N ^ 2) = 50 / N := by field_simp [hN_pos.ne']
        have h4 : 50 / N ≤ 50 / 13 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge
        linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans h1
    have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp4_lt81 : Real.exp 4 < 81 := by
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ hexp1_lt3 (Real.exp_pos 1).le (by norm_num)
        _ = 81 := by norm_num
    have h81 : (1 : ℝ) / 81 < Real.exp (-4) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 4) hexp4_lt81
    exact h81.trans_le hpow_ge
  have hcr_gt : σ₀ < coneRatio m θ₁ := by
    have hprod : (3 / 56 : ℝ) * (1 / 81) < coneRatio m θ₁ :=
      mul_lt_mul'' hratio_sin hcos_ratio (by norm_num) (by norm_num)
    linarith
  have hcr0 : coneRatio m 0 = 0 := by simp [coneRatio]
  have hcont : ContinuousOn (coneRatio m) (Set.Icc 0 θ₁) := by
    intro θ hθ
    rcases hθ with ⟨hθ0, hθ1⟩
    have hsin_ne : Real.sin (θ + δ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hcos_ne : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    unfold coneRatio
    refine ContinuousAt.continuousWithinAt ?_
    exact ((Real.continuous_sin.continuousAt.div
      (Real.continuous_sin.continuousAt.comp (continuousAt_id.add continuousAt_const)) hsin_ne).mul
      (((Real.continuous_cos.continuousAt.comp (continuousAt_id.add continuousAt_const)).div
        Real.continuous_cos.continuousAt hcos_ne).pow _))
  have hmem : σ₀ ∈ Set.Icc (coneRatio m 0) (coneRatio m θ₁) :=
    ⟨by rw [hcr0]; exact hσ₀_pos.le, hcr_gt.le⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := intermediate_value_Icc hθ₁_pos.le hcont hmem
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 fun h => by
    rw [← h, hcr0] at hθ_eq; linarith
  have hθδ_pi4 : θ + δ < Real.pi / 4 := by linarith
  refine ⟨θ, hθ_pos, hθδ_pi4, hθ_eq, ?_⟩
  -- Verify (4m + 2) * sin θ * sin(θ + δ) < cos θ * cos(θ + δ):
  have hs1 : Real.sin θ < 1 / (2 * N) := (Real.sin_lt hθ_pos).trans_le hθ1
  have hs2 : Real.sin (θ + δ) < 7 / N := (Real.sin_lt (by linarith)).trans (by linarith)
  have hlhs : (4 * (m : ℝ) + 2) * Real.sin θ * Real.sin (θ + δ) < 1 / 3 := by
    have h1 : Real.sin θ * Real.sin (θ + δ) < (1 / (2 * N)) * (7 / N) :=
      mul_lt_mul'' hs1 hs2 (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)).le
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have h2 : (4 * (m : ℝ) + 2) * ((1 / (2 * N)) * (7 / N)) = 7 * (N + 1) / (2 * N ^ 2) := by
      have : 4 * (m : ℝ) + 2 = N + 1 := by dsimp [N]; ring
      rw [this]; field_simp [hN_pos.ne']
    have h3 : 7 * (N + 1) / (2 * N ^ 2) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h4 : (4 * (m : ℝ) + 2) * (Real.sin θ * Real.sin (θ + δ)) <
        (4 * (m : ℝ) + 2) * ((1 / (2 * N)) * (7 / N)) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    linarith
  have hc2 : Real.sqrt 2 / 2 < Real.cos (θ + δ) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hθδ_pi4
  have hc1 : Real.sqrt 2 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith) (by linarith)
  have hrhs : (1 : ℝ) / 2 < Real.cos θ * Real.cos (θ + δ) := by
    have hsq2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← hsq2]
    exact mul_lt_mul'' hc1 hc2 (by positivity) (by positivity)
  linarith

/-- Extending a pair tuple `(a, b) : Fin m -> R` by one new pair `(a_m, b_m)` gives the expected
factorization of `inverseCoefficient` on old even indices and on the new even index `2m`. -/
private lemma inverseCoefficient_snoc_pair {m : ℕ} (a b : Fin m → ℝ) (am bm : ℝ) :
    let a' : Fin (m + 1) → ℝ := Fin.snoc a am
    let b' : Fin (m + 1) → ℝ := Fin.snoc b bm
    let z : ℂ := ⟨am, bm⟩
    (∀ l : Fin m,
      inverseCoefficient (mkPairs a' b') ⟨2 * l.val, by omega⟩ =
        inverseCoefficient (mkPairs a b) ⟨2 * l.val, by omega⟩ *
          ((z ^ 2 - mkPairs a b ⟨2 * l.val, by omega⟩ ^ 2) *
            ((star z) ^ 2 - mkPairs a b ⟨2 * l.val, by omega⟩ ^ 2))) ∧
    (inverseCoefficient (mkPairs a' b') ⟨2 * m, by omega⟩ =
      z * ((star z) ^ 2 - z ^ 2) *
        ∏ j : Fin (2 * m), (mkPairs a b j ^ 2 - z ^ 2)) := by
  intro a' b' z
  have hold : ∀ j : Fin (2 * m), mkPairs a' b' ⟨j.val, by omega⟩ = mkPairs a b j := by
    intro j
    have hlt : j.val / 2 < m := by omega
    have hsn_a : a' ⟨j.val / 2, by omega⟩ = a ⟨j.val / 2, hlt⟩ :=
      @Fin.snoc_castSucc m (fun _ => ℝ) am a ⟨j.val / 2, hlt⟩
    have hsn_b : b' ⟨j.val / 2, by omega⟩ = b ⟨j.val / 2, hlt⟩ :=
      @Fin.snoc_castSucc m (fun _ => ℝ) bm b ⟨j.val / 2, hlt⟩
    unfold mkPairs
    simp only [hsn_a, hsn_b]
  have hnew0 : mkPairs a' b' ⟨2 * m, by omega⟩ = z := by
    have := mkPairs_even a' b' (Fin.last m)
    simpa [a', b', z, Fin.snoc_last] using this
  have hnew1 : mkPairs a' b' ⟨2 * m + 1, by omega⟩ = star z := by
    have := mkPairs_odd_eq_star a' b' (Fin.last m)
    simpa [hnew0] using this
  have hprod_all : ∀ f : Fin (2 * (m + 1)) → ℂ,
      (∏ j : Fin (2 * (m + 1)), f j) =
        (∏ j : Fin (2 * m), f ⟨j.val, by omega⟩) * f ⟨2 * m, by omega⟩ *
          f ⟨2 * m + 1, by omega⟩ := by
    intro f
    have s1 : (∏ j : Fin (2 * (m + 1)), f j) =
        (∏ j : Fin (2 * m + 1), f ⟨j.val, by omega⟩) * f ⟨2 * m + 1, by omega⟩ :=
      Fin.prod_univ_castSucc (n := 2 * m + 1) (fun j => f ⟨j.val, by omega⟩)
    have s2 : (∏ j : Fin (2 * m + 1), f ⟨j.val, by omega⟩) =
        (∏ j : Fin (2 * m), f ⟨j.val, by omega⟩) * f ⟨2 * m, by omega⟩ :=
      Fin.prod_univ_castSucc (n := 2 * m) (fun j => f ⟨j.val, by omega⟩)
    rw [s1, s2]
  refine ⟨fun l => ?_, ?_⟩
  · let il : Fin (2 * m) := ⟨2 * l.val, by omega⟩
    let il' : Fin (2 * (m + 1)) := ⟨2 * l.val, by omega⟩
    let g : Fin (2 * (m + 1)) → ℂ := fun j =>
      if j = il' then 1 else mkPairs a' b' j ^ 2 - mkPairs a' b' il' ^ 2
    have her : (∏ j ∈ Finset.univ.erase il', (mkPairs a' b' j ^ 2 - mkPairs a' b' il' ^ 2)) =
        ∏ j : Fin (2 * (m + 1)), g j := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ il')]
      simp only [g, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have hne0 : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))) ≠ il' :=
      fun h => by have := congrArg Fin.val h; dsimp [il'] at this; omega
    have hne1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ il' :=
      fun h => by have := congrArg Fin.val h; dsimp [il'] at this; omega
    have hold_prod : (∏ j : Fin (2 * m), g ⟨j.val, by omega⟩) =
        ∏ j ∈ Finset.univ.erase il, (mkPairs a b j ^ 2 - mkPairs a b il ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (2 * m) => g ⟨j.val, by omega⟩)
        (Finset.mem_univ il)]
      have hil : g ⟨il.val, by omega⟩ = 1 := if_pos rfl
      rw [hil, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : (⟨j.val, by omega⟩ : Fin (2 * (m + 1))) ≠ il' := fun h =>
        (Finset.ne_of_mem_erase hj) (Fin.ext (Fin.mk.inj h))
      simp only [g, hne, ↓reduceIte, hold j]
      have : mkPairs a' b' il' = mkPairs a b il := hold il
      rw [this]
    unfold inverseCoefficient
    change mkPairs a' b' il' *
      (∏ j ∈ Finset.univ.erase il', (mkPairs a' b' j ^ 2 - mkPairs a' b' il' ^ 2)) = _
    rw [her, hprod_all g, hold_prod]
    simp only [g, hne0, hne1, ↓reduceIte, hnew0, hnew1]
    have : mkPairs a' b' il' = mkPairs a b il := hold il
    rw [this]
    ring
  · let im0 : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
    let g : Fin (2 * (m + 1)) → ℂ := fun j =>
      if j = im0 then 1 else mkPairs a' b' j ^ 2 - mkPairs a' b' im0 ^ 2
    have her : (∏ j ∈ Finset.univ.erase im0, (mkPairs a' b' j ^ 2 - mkPairs a' b' im0 ^ 2)) =
        ∏ j : Fin (2 * (m + 1)), g j := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ im0)]
      simp only [g, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have hne1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ im0 :=
      fun h => by have := congrArg Fin.val h; dsimp [im0] at this; omega
    unfold inverseCoefficient
    change mkPairs a' b' im0 *
      (∏ j ∈ Finset.univ.erase im0, (mkPairs a' b' j ^ 2 - mkPairs a' b' im0 ^ 2)) = _
    have him0_g : g ⟨2 * m, by omega⟩ = 1 := if_pos rfl
    have him1_g : g ⟨2 * m + 1, by omega⟩ =
        mkPairs a' b' ⟨2 * m + 1, by omega⟩ ^ 2 - mkPairs a' b' im0 ^ 2 := if_neg hne1
    rw [her, hprod_all g, him0_g, mul_one, him1_g, hnew0, hnew1]
    have hold_p : (∏ j : Fin (2 * m), g ⟨j.val, by omega⟩) =
        ∏ j : Fin (2 * m), (mkPairs a b j ^ 2 - z ^ 2) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : (⟨j.val, by omega⟩ : Fin (2 * (m + 1))) ≠ im0 :=
        fun h => by have := congrArg Fin.val h; dsimp [im0] at this; omega
      simp [g, hne, hold j, im0, hnew0]
    rw [hold_p]
    ring

/-- The cone limit function `conePhi m theta = (sin theta / (cos theta)^(4m + 2)) *
exp(-I * (4m + 1) * theta)` equals `(-1 + I * tan theta) * (-tan theta) *
((-1 + I * tan theta)^2)^(2m)` when `cos theta != 0`. -/
private lemma cone_limit_identity (m : ℕ) {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    let z : ℂ := ⟨-1, Real.tan θ⟩
    z * (4 * Complex.I * (Real.tan θ : ℂ)) * ∏ _j : Fin (2 * m), (-z ^ 2) =
      (-4 * Complex.I) *
        (((Real.sin θ / Real.cos θ ^ (4 * m + 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ))) := by
  intro z
  have hcc : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hz : z = -(((Real.cos θ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have h1 : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp]
    apply Complex.ext
    · simp only [z, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, neg_mul]
      rw [inv_mul_cancel₀ hc]
    · simp only [z, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, one_mul,
        zero_mul, zero_sub, neg_mul, mul_neg, neg_neg]
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv, mul_comm]
  have hprod : (∏ _j : Fin (2 * m), (-z ^ 2)) = z ^ (4 * m) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (-z ^ 2) ^ (2 * m) = (z ^ 2) ^ (2 * m) := Even.neg_pow ⟨m, by ring⟩ _
    rw [h1, ← pow_mul]
    congr 1; ring
  have hzpow : z ^ (4 * m + 1) =
      -(((Real.cos θ ^ (4 * m + 1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) := by
    rw [hz, mul_pow, ← Complex.exp_nat_mul]
    have hsign : (-(((Real.cos θ)⁻¹ : ℝ) : ℂ)) ^ (4 * m + 1) =
        -(((Real.cos θ ^ (4 * m + 1))⁻¹ : ℝ) : ℂ) := by
      have hodd : Odd (4 * m + 1) := ⟨2 * m, by ring⟩
      rw [hodd.neg_pow, ← Complex.ofReal_pow, inv_pow]
    rw [hsign]
    congr 2
    push_cast
    ring
  rw [hprod]
  have harrange : z * (4 * Complex.I * (Real.tan θ : ℂ)) * z ^ (4 * m) =
      (4 * Complex.I * (Real.tan θ : ℂ)) * z ^ (4 * m + 1) := by rw [pow_succ]; ring
  rw [harrange, hzpow, Real.tan_eq_sin_div_cos]
  have hreal : ((Real.sin θ / Real.cos θ : ℝ) : ℂ) * (-(((Real.cos θ ^ (4 * m + 1))⁻¹ : ℝ) : ℂ)) =
      -(((Real.sin θ / Real.cos θ ^ (4 * m + 2) : ℝ) : ℂ)) := by
    have hsc : Real.sin θ / Real.cos θ * -(Real.cos θ ^ (4 * m + 1))⁻¹ =
        -(Real.sin θ / Real.cos θ ^ (4 * m + 2)) := by
      have hp : Real.cos θ ^ (4 * m + 2) = Real.cos θ * Real.cos θ ^ (4 * m + 1) := by
        rw [pow_succ]; ring
      rw [hp]; field_simp [hc]
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hsc
  linear_combination 4 * Complex.I *
    Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) * hreal

/-- Non-singularity of the `2 x 2` asymptotic cone block: if the directional derivative of
`(-4 I) * (Phi(theta_0 + tau d_theta) - sigma_1 Phi(theta'_0 + tau d_theta'))` at `tau = 0`
vanishes and the cone Jacobian inequality holds, then `d_theta = 0` and `d_theta' = 0`. -/
private lemma cone_angle_block (m : ℕ) {θ₀ δ σ₁ dθ dθ' : ℝ}
    (hδ_pos : 0 < δ) (hθ₀_pos : 0 < θ₀) (hθ'₀_lt : θ₀ + δ < Real.pi / 2)
    (hR_match : Real.sin θ₀ / Real.cos θ₀ ^ (4 * m + 2) =
      σ₁ * (Real.sin (θ₀ + δ) / Real.cos (θ₀ + δ) ^ (4 * m + 2)))
    (hexp_match :
      Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * ((θ₀ + δ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ₀ : ℂ)))
    (hjac_ineq : (4 * (m : ℝ) + 2) * Real.sin θ₀ * Real.sin (θ₀ + δ) <
      Real.cos θ₀ * Real.cos (θ₀ + δ))
    (hderiv : HasDerivAt (fun τ : ℝ =>
      let z1 : ℂ := ⟨-1, Real.tan (θ₀ + τ * dθ)⟩
      let z2 : ℂ := ⟨-1, Real.tan (θ₀ + δ + τ * dθ')⟩
      z1 * (4 * Complex.I * (Real.tan (θ₀ + τ * dθ) : ℂ)) * (∏ _j : Fin (2 * m), (-z1 ^ 2)) -
        (σ₁ : ℂ) * (z2 * (4 * Complex.I * (Real.tan (θ₀ + δ + τ * dθ') : ℂ)) *
          (∏ _j : Fin (2 * m), (-z2 ^ 2)))) 0 0) :
    dθ = 0 ∧ dθ' = 0 := by
  let θ'₀ : ℝ := θ₀ + δ
  have hθ'₀_pos : 0 < θ'₀ := add_pos hθ₀_pos hδ_pos
  have hcos₀_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos'₀_pos : 0 < Real.cos θ'₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'₀_lt⟩
  let Rfn : ℝ → ℝ := fun θ => Real.sin θ / Real.cos θ ^ (4 * m + 2)
  let N : ℝ := 4 * (m : ℝ) + 1
  let Φfn : ℝ → ℂ := fun θ =>
    (Rfn θ : ℂ) * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ))
  let dRfn : ℝ → ℝ := fun θ =>
    Real.cos θ / Real.cos θ ^ (4 * m + 2) +
      (4 * (m : ℝ) + 2) * Real.sin θ ^ 2 / Real.cos θ ^ (4 * m + 3)
  have hR_deriv : ∀ θ : ℝ, Real.cos θ ≠ 0 → HasDerivAt Rfn (dRfn θ) θ := by
    intro θ hc
    have hraw := (Real.hasDerivAt_sin θ).div ((Real.hasDerivAt_cos θ).pow (4 * m + 2))
      (pow_ne_zero _ hc)
    have heq : (Real.cos θ * Real.cos θ ^ (4 * m + 2) -
          Real.sin θ * (((4 * m + 2 : ℕ) : ℝ) * Real.cos θ ^ (4 * m + 2 - 1) * (-Real.sin θ))) /
        (Real.cos θ ^ (4 * m + 2)) ^ 2 = dRfn θ := by
      dsimp [dRfn]
      have hp2 : Real.cos θ ^ (4 * m + 2) = Real.cos θ * Real.cos θ ^ (4 * m + 1) := by
        rw [pow_succ]; ring
      have hp3 : Real.cos θ ^ (4 * m + 3) = Real.cos θ ^ 2 * Real.cos θ ^ (4 * m + 1) := by
        rw [pow_succ, pow_succ]; ring
      rw [hp2, hp3]; push_cast; field_simp [hc]; ring
    exact heq ▸ hraw
  have hΦ_deriv : ∀ (θ c : ℝ), Real.cos θ ≠ 0 →
      HasDerivAt (fun τ : ℝ => Φfn (θ + τ * c))
        (((c * dRfn θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) +
          (Rfn θ : ℂ) * (Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) *
            (-Complex.I * (N : ℂ) * (c : ℂ)))) 0 := by
    intro θ c hc
    have hlin : HasDerivAt (fun τ : ℝ => θ + τ * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add θ
    have hRc : HasDerivAt (fun τ : ℝ => (Rfn (θ + τ * c) : ℂ)) ((c * dRfn θ : ℝ) : ℂ) 0 := by
      have hr0 : HasDerivAt Rfn (dRfn θ) (θ + (0 : ℝ) * c) := by simpa using hR_deriv θ hc
      have h1 : HasDerivAt (fun τ : ℝ => Rfn (θ + τ * c)) (dRfn θ * c) 0 :=
        HasDerivAt.comp (h₂ := Rfn) (h := fun τ : ℝ => θ + τ * c) (0 : ℝ) hr0 hlin
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have he : Complex.ofRealCLM (dRfn θ * c) = ((c * dRfn θ : ℝ) : ℂ) := by
        change ((dRfn θ * c : ℝ) : ℂ) = _; rw [mul_comm]
      exact he ▸ h2
    have harg : HasDerivAt (fun τ : ℝ => -Complex.I * (N : ℂ) * ((θ + τ * c : ℝ) : ℂ))
        (-Complex.I * (N : ℂ) * (c : ℂ)) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin).const_mul
        (-Complex.I * (N : ℂ))
    have hexpC : HasDerivAt
        (fun τ : ℝ => Complex.exp (-Complex.I * (N : ℂ) * ((θ + τ * c : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) * (-Complex.I * (N : ℂ) * (c : ℂ))) 0 := by
      have h0 := harg.cexp; simp only [zero_mul, add_zero] at h0; exact h0
    have hmul := hRc.mul hexpC; simp only [zero_mul, add_zero] at hmul; exact hmul
  have hev_last : (fun τ : ℝ =>
      let z1 : ℂ := ⟨-1, Real.tan (θ₀ + τ * dθ)⟩
      let z2 : ℂ := ⟨-1, Real.tan (θ'₀ + τ * dθ')⟩
      z1 * (4 * Complex.I * (Real.tan (θ₀ + τ * dθ) : ℂ)) * (∏ _j : Fin (2 * m), (-z1 ^ 2)) -
        (σ₁ : ℂ) * (z2 * (4 * Complex.I * (Real.tan (θ'₀ + τ * dθ') : ℂ)) *
          (∏ _j : Fin (2 * m), (-z2 ^ 2)))) =ᶠ[𝓝 (0 : ℝ)]
      fun τ => (-4 * Complex.I) * (Φfn (θ₀ + τ * dθ) - (σ₁ : ℂ) * Φfn (θ'₀ + τ * dθ')) := by
    have hc1 : ∀ᶠ τ in 𝓝 (0 : ℝ), Real.cos (θ₀ + τ * dθ) ≠ 0 :=
      (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).eventually_ne
        (by simpa using hcos₀_pos.ne')
    have hc2 : ∀ᶠ τ in 𝓝 (0 : ℝ), Real.cos (θ'₀ + τ * dθ') ≠ 0 :=
      (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).eventually_ne
        (by simpa using hcos'₀_pos.ne')
    filter_upwards [hc1, hc2] with τ h1 h2
    dsimp only
    rw [cone_limit_identity m h1, cone_limit_identity m h2]
    dsimp [Φfn, Rfn, N]; ring
  have hcone_eq : (((dθ * dRfn θ₀ - σ₁ * (dθ' * dRfn θ'₀) : ℝ) : ℂ) -
      Complex.I * ((N * (dθ * Rfn θ₀ - σ₁ * (dθ' * Rfn θ'₀)) : ℝ) : ℂ)) = 0 := by
    have hd := ((hΦ_deriv θ₀ dθ hcos₀_pos.ne').sub
      ((hΦ_deriv θ'₀ dθ' hcos'₀_pos.ne').const_mul (σ₁ : ℂ))).const_mul (-4 * Complex.I)
    have hu := (hd.congr_of_eventuallyEq hev_last).unique hderiv
    have h4i : (-4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hu1 := (mul_eq_zero.mp hu).resolve_left h4i
    have hexp_eq : Complex.exp (-Complex.I * (N : ℂ) * (θ'₀ : ℂ)) =
        Complex.exp (-Complex.I * (N : ℂ) * (θ₀ : ℂ)) := hexp_match
    rw [hexp_eq] at hu1
    have hfac : (((dθ * dRfn θ₀ - σ₁ * (dθ' * dRfn θ'₀) : ℝ) : ℂ) -
        Complex.I * ((N * (dθ * Rfn θ₀ - σ₁ * (dθ' * Rfn θ'₀)) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (N : ℂ) * (θ₀ : ℂ)) = 0 := by
      push_cast at hu1 ⊢; linear_combination hu1
    exact (mul_eq_zero.mp hfac).resolve_right (Complex.exp_ne_zero _)
  have hre_c : dθ * dRfn θ₀ - σ₁ * (dθ' * dRfn θ'₀) = 0 := by
    simpa using congrArg Complex.re hcone_eq
  have him_c : dθ * Rfn θ₀ - σ₁ * (dθ' * Rfn θ'₀) = 0 := by
    have him0 := congrArg Complex.im hcone_eq
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero,
      Complex.zero_im] at him0
    have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
    exact (mul_eq_zero.mp him0).resolve_left hN_pos.ne'
  have hR₀_pos : 0 < Rfn θ₀ :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith)) (pow_pos hcos₀_pos _)
  have hdθ_eq : dθ = dθ' := by
    change Rfn θ₀ = σ₁ * Rfn θ'₀ at hR_match
    rw [hR_match] at him_c
    have hpos : σ₁ * Rfn θ'₀ ≠ 0 := by rw [← hR_match]; exact hR₀_pos.ne'
    linarith [(mul_eq_zero.mp (show (dθ - dθ') * (σ₁ * Rfn θ'₀) = 0 by linarith)).resolve_right
      hpos]
  have hlog_diff : dRfn θ₀ / Rfn θ₀ ≠ dRfn θ'₀ / Rfn θ'₀ := by
    have hlog : ∀ θ : ℝ, Real.sin θ ≠ 0 → Real.cos θ ≠ 0 →
        dRfn θ / Rfn θ = Real.cos θ / Real.sin θ +
          (4 * (m : ℝ) + 2) * (Real.sin θ / Real.cos θ) := by
      intro θ hs hc; dsimp [dRfn, Rfn]
      have : Real.cos θ ^ (4 * m + 3) = Real.cos θ * Real.cos θ ^ (4 * m + 2) := by
        rw [pow_succ]; ring
      rw [this]; field_simp [hs, hc]
    have hs0 : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith)
    have hs'0 : 0 < Real.sin θ'₀ := Real.sin_pos_of_pos_of_lt_pi hθ'₀_pos (by linarith)
    have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
    rw [hlog θ₀ hs0.ne' hcos₀_pos.ne', hlog θ'₀ hs'0.ne' hcos'₀_pos.ne']
    have hdiff : (Real.cos θ₀ / Real.sin θ₀ +
          (4 * (m : ℝ) + 2) * (Real.sin θ₀ / Real.cos θ₀)) -
        (Real.cos θ'₀ / Real.sin θ'₀ +
          (4 * (m : ℝ) + 2) * (Real.sin θ'₀ / Real.cos θ'₀)) =
        Real.sin δ * (Real.cos θ₀ * Real.cos θ'₀ -
          (4 * (m : ℝ) + 2) * Real.sin θ₀ * Real.sin θ'₀) /
          (Real.sin θ₀ * Real.sin θ'₀ * Real.cos θ₀ * Real.cos θ'₀) := by
      have hsin_sub : Real.sin δ = Real.sin θ'₀ * Real.cos θ₀ - Real.cos θ'₀ * Real.sin θ₀ := by
        have : δ = θ'₀ - θ₀ := by dsimp [θ'₀]; ring
        rw [this, Real.sin_sub]
      rw [hsin_sub]; field_simp [hs0.ne', hs'0.ne', hcos₀_pos.ne', hcos'₀_pos.ne']; ring
    intro heq
    have hsub := sub_eq_zero.mpr heq; rw [hdiff] at hsub
    have hpos : 0 < Real.sin δ * (Real.cos θ₀ * Real.cos θ'₀ -
        (4 * (m : ℝ) + 2) * Real.sin θ₀ * Real.sin θ'₀) /
        (Real.sin θ₀ * Real.sin θ'₀ * Real.cos θ₀ * Real.cos θ'₀) :=
      div_pos (mul_pos hsd (sub_pos.mpr hjac_ineq)) (by positivity)
    linarith
  have hdθ'_zero : dθ' = 0 := by
    change Rfn θ₀ = σ₁ * Rfn θ'₀ at hR_match
    rw [hdθ_eq] at hre_c
    have hR'₀_ne : Rfn θ'₀ ≠ 0 := fun hz => by rw [hz, mul_zero] at hR_match; linarith
    have hmul0 : dθ' * Rfn θ₀ * (dRfn θ₀ / Rfn θ₀ - dRfn θ'₀ / Rfn θ'₀) = 0 := by
      have h1 : Rfn θ₀ * (dRfn θ₀ / Rfn θ₀) = dRfn θ₀ := mul_div_cancel₀ _ hR₀_pos.ne'
      have h2 : Rfn θ₀ * (dRfn θ'₀ / Rfn θ'₀) = σ₁ * dRfn θ'₀ := by
        rw [hR_match, mul_assoc, mul_div_cancel₀ _ hR'₀_ne]
      linear_combination hre_c + dθ' * (h1 - h2)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right
      (sub_ne_zero.mpr hlog_diff))).resolve_right hR₀_pos.ne'
  exact ⟨hdθ_eq.trans hdθ'_zero, hdθ'_zero⟩

/-- Diagonal nonvanishing rescaling of the pair residual preserves Jacobian injectivity at `0`. -/
private lemma diag_scale_fderiv_injective {n : ℕ} {σ : ℝ}
    {a b b' : (Fin (2 * n) → ℝ) → Fin n → ℝ}
    (ha : ContDiffAt ℝ 1 a 0) (hb : ContDiffAt ℝ 1 b 0) (hb' : ContDiffAt ℝ 1 b' 0)
    {cDiag : Fin (2 * n) → ℝ} (hc : ∀ i, cDiag i ≠ 0)
    {H R : (Fin (2 * n) → ℝ) → Fin (2 * n) → ℝ} {w : Fin (2 * n) → ℝ}
    (hinj : Function.Injective (fderiv ℝ H w))
    (hR_def : ∀ (u : Fin (2 * n) → ℝ) (i : Fin (2 * n)),
      R u i =
        let z := inverseCoefficient (mkPairs (a u) (b u)) ⟨2 * (i.val / 2), by omega⟩ -
          (σ : ℂ) * inverseCoefficient (mkPairs (a u) (b' u)) ⟨2 * (i.val / 2), by omega⟩
        if i.val % 2 = 0 then z.re else z.im)
    (hrel : ∀ (u : Fin (2 * n) → ℝ) (i : Fin (2 * n)), R u i = cDiag i * H (w + u) i) :
    Function.Injective (fderiv ℝ R 0) := by
  have hmkd : ∀ (f g : (Fin (2 * n) → ℝ) → Fin n → ℝ),
      ContDiffAt ℝ 1 f 0 → ContDiffAt ℝ 1 g 0 →
      ∀ j : Fin (2 * n), DifferentiableAt ℝ (fun u => mkPairs (f u) (g u) j) 0 := by
    intro f g hf hg j
    let l : Fin n := ⟨j.val / 2, by omega⟩
    have hfl := (differentiableAt_apply l _).comp (0 : Fin (2 * n) → ℝ)
      (hf.differentiableAt one_ne_zero)
    have hgl := (differentiableAt_apply l _).comp (0 : Fin (2 * n) → ℝ)
      (hg.differentiableAt one_ne_zero)
    have hcplx : ∀ {p q : (Fin (2 * n) → ℝ) → ℝ},
        DifferentiableAt ℝ p 0 → DifferentiableAt ℝ q 0 →
        DifferentiableAt ℝ (fun u => (⟨p u, q u⟩ : ℂ)) 0 := by
      intro p q hp hq
      have he : (fun u => (⟨p u, q u⟩ : ℂ)) = fun u => (p u : ℂ) + Complex.I * (q u : ℂ) := by
        ext u; apply Complex.ext <;> simp
      rw [he]
      exact (Complex.ofRealCLM.differentiableAt.comp (0 : Fin (2 * n) → ℝ) hp).add
        ((Complex.ofRealCLM.differentiableAt.comp (0 : Fin (2 * n) → ℝ) hq).const_mul _)
    unfold mkPairs
    by_cases he : j.val % 2 = 0
    · simp only [he, ↓reduceIte]; exact hcplx hfl hgl
    · simp only [he, ↓reduceIte]; exact hcplx hfl hgl.neg
  have hprodD : ∀ (S : Finset (Fin (2 * n)))
      (F : Fin (2 * n) → (Fin (2 * n) → ℝ) → ℂ),
      (∀ j ∈ S, DifferentiableAt ℝ (F j) 0) →
      DifferentiableAt ℝ (fun u => ∏ j ∈ S, F j u) 0 := by
    intro S F hF
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
        simp_rw [Finset.prod_insert hx]
        exact (hF x (Finset.mem_insert_self x S)).mul
          (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
  have hicD : ∀ (p : (Fin (2 * n) → ℝ) → Fin (2 * n) → ℂ),
      (∀ j, DifferentiableAt ℝ (fun u => p u j) 0) →
      ∀ idx, DifferentiableAt ℝ (fun u => inverseCoefficient (p u) idx) 0 := fun p hp idx =>
    (hp idx).mul (hprodD _ _ fun j _ => ((hp j).pow 2).sub ((hp idx).pow 2))
  have hRD : DifferentiableAt ℝ R 0 := by
    rw [differentiableAt_pi]; intro i
    let idx : Fin (2 * n) := ⟨2 * (i.val / 2), by omega⟩
    have hzD := (hicD _ (hmkd a b ha hb) idx).sub
      ((hicD _ (hmkd a b' ha hb') idx).const_mul (σ : ℂ))
    have hRi : (fun u => R u i) = fun u =>
        let z := inverseCoefficient (mkPairs (a u) (b u)) idx -
          (σ : ℂ) * inverseCoefficient (mkPairs (a u) (b' u)) idx
        if i.val % 2 = 0 then z.re else z.im := funext fun u => hR_def u i
    rw [hRi]
    by_cases he : i.val % 2 = 0
    · simp only [he, ↓reduceIte]
      exact Complex.reCLM.differentiableAt.comp (0 : Fin (2 * n) → ℝ) hzD
    · simp only [he, ↓reduceIte]
      exact Complex.imCLM.differentiableAt.comp (0 : Fin (2 * n) → ℝ) hzD
  have hshiftD : DifferentiableAt ℝ (fun u => H (w + u)) 0 := by
    rw [differentiableAt_pi]; intro i
    have he : (fun u => H (w + u) i) = fun u => (cDiag i)⁻¹ * R u i := by
      ext u
      rw [hrel u i, ← mul_assoc, inv_mul_cancel₀ (hc i), one_mul]
    rw [he]; exact (differentiableAt_pi.mp hRD i).const_mul _
  have hHD : DifferentiableAt ℝ H w := by
    have hsub : DifferentiableAt ℝ (fun x : Fin (2 * n) → ℝ => x - w) w :=
      differentiableAt_id.sub_const w
    have hsh : DifferentiableAt ℝ (fun u => H (w + u)) (w - w) := by rw [sub_self]; exact hshiftD
    have h0 : DifferentiableAt ℝ (fun x => H (w + (x - w))) w :=
      DifferentiableAt.comp (g := fun u => H (w + u)) (f := fun x => x - w) w hsh hsub
    have he : (fun x => H (w + (x - w))) = H := funext fun x => by rw [add_sub_cancel]
    rwa [he] at h0
  have hshift : fderiv ℝ (fun u => H (w + u)) 0 = fderiv ℝ H w := by
    have hHD0 : HasFDerivAt H (fderiv ℝ H w) (w + 0) := by rw [add_zero]; exact hHD.hasFDerivAt
    have hadd : HasFDerivAt (fun x : Fin (2 * n) → ℝ => w + x)
        (ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)) 0 :=
      (hasFDerivAt_id (0 : Fin (2 * n) → ℝ)).const_add w
    exact (hHD0.comp (0 : Fin (2 * n) → ℝ) hadd).fderiv
  have hR_eq : R = fun u j => cDiag j * H (w + u) j :=
    funext fun u => funext fun j => hrel u j
  have hpj : ∀ j : Fin (2 * n), HasFDerivAt (fun u => H (w + u) j)
      ((ContinuousLinearMap.proj j).comp (fderiv ℝ (fun u => H (w + u)) 0)) 0 :=
    hasFDerivAt_pi.mp hshiftD.hasFDerivAt
  have htot : HasFDerivAt (fun (u : Fin (2 * n) → ℝ) j => cDiag j * H (w + u) j)
      (ContinuousLinearMap.pi fun j =>
        (cDiag j) • ((ContinuousLinearMap.proj j).comp (fderiv ℝ (fun u => H (w + u)) 0))) 0 :=
    hasFDerivAt_pi.mpr fun j => (hpj j).const_mul (cDiag j)
  intro v₁ v₂ hfv
  apply hinj
  ext i
  have hi := congrFun hfv i
  change fderiv ℝ R 0 v₁ i = fderiv ℝ R 0 v₂ i at hi
  rw [hR_eq, htot.fderiv] at hi
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hshift] at hi
  exact mul_left_cancel₀ (hc i) hi

/-- Rewriting `R` cleanly via `SigmaRegular` from a diagonally rescaled cone slice. -/
private lemma sigmaRegular_of_cone_slice {m : ℕ} {σ₁ η : ℝ} (hη_pos : 0 < η)
    {a₀ b₀ b'₀ : (Fin (2 * m) → ℝ) → Fin m → ℝ}
    {G : (ℝ × (Fin (2 * (m + 1)) → ℝ)) → Fin (2 * (m + 1)) → ℝ}
    {wη : Fin (2 * (m + 1)) → ℝ}
    (hinjη : Function.Injective (fderiv ℝ (fun x => G (η, x)) wη))
    (haηC : ContDiffAt ℝ 1 a₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩))
    (hbηC : ContDiffAt ℝ 1 b₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩))
    (hb'ηC : ContDiffAt ℝ 1 b'₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩))
    (haη_neg : ∀ l, a₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩) l < 0)
    (haη_inj : Function.Injective (a₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩)))
    (hbη_pos : ∀ l, 0 < b₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩) l)
    (hb'η_pos : ∀ l, 0 < b'₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩) l)
    (hsepη : ∀ l, η * (-a₀ (fun i : Fin (2 * m) => wη ⟨i.val, by omega⟩) l) < 1)
    (hθη_pos : 0 < wη ⟨2 * m, by omega⟩)
    (hθη_lt : wη ⟨2 * m, by omega⟩ < wη ⟨2 * m + 1, by omega⟩)
    (hθ'η_lt : wη ⟨2 * m + 1, by omega⟩ < Real.pi / 2)
    (heven₁ : ∀ k : Fin (m + 1),
      let y0 : Fin (2 * m) → ℝ := fun i => wη ⟨i.val, by omega⟩
      inverseCoefficient
          (mkPairs (Fin.snoc (a₀ y0) (-η⁻¹))
            (Fin.snoc (b₀ y0) (η⁻¹ * Real.tan (wη ⟨2 * m, by omega⟩))))
          ⟨2 * k.val, by omega⟩ =
        (σ₁ : ℂ) * inverseCoefficient
          (mkPairs (Fin.snoc (a₀ y0) (-η⁻¹))
            (Fin.snoc (b'₀ y0) (η⁻¹ * Real.tan (wη ⟨2 * m + 1, by omega⟩))))
          ⟨2 * k.val, by omega⟩)
    (hscale : ∀ (u : Fin (2 * (m + 1)) → ℝ) (i : Fin (2 * (m + 1))),
      (let yu : Fin (2 * m) → ℝ := fun j => (wη + u) ⟨j.val, by omega⟩
        let z := inverseCoefficient
            (mkPairs (Fin.snoc (a₀ yu) (-η⁻¹))
              (Fin.snoc (b₀ yu) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m, by omega⟩))))
            ⟨2 * (i.val / 2), by omega⟩ -
          (σ₁ : ℂ) * inverseCoefficient
            (mkPairs (Fin.snoc (a₀ yu) (-η⁻¹))
              (Fin.snoc (b'₀ yu) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m + 1, by omega⟩))))
            ⟨2 * (i.val / 2), by omega⟩
        if i.val % 2 = 0 then z.re else z.im) =
      (if i.val / 2 < m then (η ^ 4)⁻¹ else (η ^ (4 * m + 3))⁻¹) * G (η, wη + u) i) :
    SigmaRegular (m + 1) σ₁ := by
  let projOld : (Fin (2 * (m + 1)) → ℝ) → Fin (2 * m) → ℝ := fun w i => w ⟨i.val, by omega⟩
  let a₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (a₀ (projOld (wη + u))) (-η⁻¹)
  let b₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (b₀ (projOld (wη + u))) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m, by omega⟩))
  let b'₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (b'₀ (projOld (wη + u))) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m + 1, by omega⟩))
  have hsnocC : ∀ (f : (Fin (2 * m) → ℝ) → Fin m → ℝ)
      (lastF : (Fin (2 * (m + 1)) → ℝ) → ℝ),
      ContDiffAt ℝ 1 f (projOld wη) → ContDiffAt ℝ 1 lastF 0 →
      ContDiffAt ℝ 1 (fun u : Fin (2 * (m + 1)) → ℝ =>
        @Fin.snoc m (fun _ => ℝ) (f (projOld (wη + u))) (lastF u)) 0 := by
    intro f lastF hf hl
    rw [contDiffAt_pi]; intro k; refine Fin.lastCases ?_ ?_ k
    · simpa [Fin.snoc_last] using hl
    · intro l
      simp only [Fin.snoc_castSucc]
      have hpC : ContDiff ℝ 1 (fun u : Fin (2 * (m + 1)) → ℝ => projOld (wη + u)) :=
        contDiff_pi.mpr fun i =>
          contDiff_const.add (contDiff_apply ℝ ℝ (⟨i.val, by omega⟩ : Fin (2 * (m + 1))))
      have hpw : projOld (wη + 0) = projOld wη := by rw [add_zero]
      exact ((contDiff_apply ℝ ℝ l).contDiffAt (x := f (projOld (wη + 0)))).comp 0
        ((hpw.symm ▸ hf).comp 0 hpC.contDiffAt)
  have htanL : ∀ (idx : Fin (2 * (m + 1))), Real.cos (wη idx) ≠ 0 →
      ContDiffAt ℝ 1 (fun u : Fin (2 * (m + 1)) → ℝ => η⁻¹ * Real.tan ((wη + u) idx)) 0 := by
    intro idx hc
    have hcd : ContDiffAt ℝ 1 (fun u : Fin (2 * (m + 1)) → ℝ => (wη + u) idx) 0 :=
      (contDiff_const.add (contDiff_apply ℝ ℝ idx)).contDiffAt
    simp_rw [Real.tan_eq_sin_div_cos]
    exact contDiffAt_const.mul ((Real.contDiff_sin.contDiffAt.comp 0 hcd).div
      (Real.contDiff_cos.contDiffAt.comp 0 hcd) (by simpa using hc))
  have ha₁C := hsnocC a₀ (fun _ => -η⁻¹) haηC contDiffAt_const
  have hb₁C := hsnocC b₀ _ hbηC
    (htanL ⟨2 * m, by omega⟩ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne')
  have hb'₁C := hsnocC b'₀ _ hb'ηC
    (htanL ⟨2 * m + 1, by omega⟩ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'η_lt⟩).ne')
  have ha₁_neg : ∀ k : Fin (m + 1), a₁ 0 k < 0 := fun k =>
    Fin.lastCases (by simp [a₁, inv_pos.mpr hη_pos])
      (fun l => by simpa [a₁, add_zero] using haη_neg l) k
  have ha₁_inj : Function.Injective (a₁ 0) := by
    have hneL : ∀ l : Fin m, a₀ (projOld wη) l ≠ -η⁻¹ := fun l h => by
      have h1 := hsepη l
      change η * (-a₀ (projOld wη) l) < 1 at h1
      rw [h, neg_neg, mul_inv_cancel₀ hη_pos.ne'] at h1
      exact lt_irrefl 1 h1
    have haL : a₁ 0 (Fin.last m) = -η⁻¹ := Fin.snoc_last _ _
    have haK : ∀ l : Fin m, a₁ 0 l.castSucc = a₀ (projOld wη) l := fun l => by
      dsimp only [a₁]; rw [add_zero]; exact @Fin.snoc_castSucc m (fun _ => ℝ) (-η⁻¹) _ l
    intro k₁ k₂
    refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
    · intro _; rfl
    · intro l₂ hk; exact absurd ((haL.symm.trans hk).trans (haK l₂)).symm (hneL l₂)
    · intro l₁ hk; exact absurd ((haK l₁).symm.trans (hk.trans haL)) (hneL l₁)
    · intro l₂ l₁ hk
      exact congrArg Fin.castSucc (haη_inj ((haK l₁).symm.trans (hk.trans (haK l₂))))
  have ht1 : 0 < Real.tan (wη ⟨2 * m, by omega⟩) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθη_pos (by linarith)
  have ht2 : 0 < Real.tan (wη ⟨2 * m + 1, by omega⟩) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hθ'η_lt
  have htl : Real.tan (wη ⟨2 * m, by omega⟩) < Real.tan (wη ⟨2 * m + 1, by omega⟩) :=
    Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hθ'η_lt⟩ hθη_lt
  have hb₁_pos : ∀ k, 0 < b₁ 0 k := fun k =>
    Fin.lastCases (by simp [b₁, add_zero, mul_pos (inv_pos.mpr hη_pos) ht1])
      (fun l => by simpa [b₁, add_zero] using hbη_pos l) k
  have hb'₁_pos : ∀ k, 0 < b'₁ 0 k := fun k =>
    Fin.lastCases (by simp [b'₁, add_zero, mul_pos (inv_pos.mpr hη_pos) ht2])
      (fun l => by simpa [b'₁, add_zero] using hb'η_pos l) k
  have hb₁_ne : b₁ 0 ≠ b'₁ 0 := fun h => by
    have hl := congrFun h (Fin.last m)
    simp only [b₁, b'₁, add_zero, Fin.snoc_last] at hl
    exact htl.ne (mul_left_cancel₀ (inv_ne_zero hη_pos.ne') hl)
  let cDiag : Fin (2 * (m + 1)) → ℝ := fun i =>
    if i.val / 2 < m then (η ^ 4)⁻¹ else (η ^ (4 * m + 3))⁻¹
  have hc_ne : ∀ i, cDiag i ≠ 0 := fun i => by dsimp [cDiag]; split_ifs <;> positivity
  let newRes : (Fin (2 * (m + 1)) → ℝ) → Fin (2 * (m + 1)) → ℝ := fun u i =>
    let z := inverseCoefficient (mkPairs (a₁ u) (b₁ u)) ⟨2 * (i.val / 2), by omega⟩ -
      (σ₁ : ℂ) * inverseCoefficient (mkPairs (a₁ u) (b'₁ u)) ⟨2 * (i.val / 2), by omega⟩
    if i.val % 2 = 0 then z.re else z.im
  have hinj₁ : Function.Injective (fderiv ℝ newRes 0) :=
    diag_scale_fderiv_injective (n := m + 1) (σ := σ₁) ha₁C hb₁C hb'₁C hc_ne
      (H := fun x => G (η, x)) (R := newRes) (w := wη) hinjη (fun _ _ => rfl) hscale
  have hev₁ : ∀ k : Fin (m + 1),
      inverseCoefficient (mkPairs (a₁ 0) (b₁ 0)) ⟨2 * k.val, by omega⟩ =
        (σ₁ : ℂ) * inverseCoefficient (mkPairs (a₁ 0) (b'₁ 0)) ⟨2 * k.val, by omega⟩ := by
    intro k; dsimp only [a₁, b₁, b'₁]; rw [add_zero]; exact heven₁ k
  exact ⟨a₁, b₁, b'₁, ha₁C, hb₁C, hb'₁C, ha₁_neg, ha₁_inj, hb₁_pos, hb'₁_pos, hb₁_ne, hev₁, hinj₁⟩

/-- Inductive step of the trigonometric cone-at-infinity construction: for every `m >= 3`, if
`sigma_0 in (0, 1 / 65536]` is transversally realized for `m` pairs, then there exists
`sigma_1 in (0, sigma_0)` transversally realized for `m + 1` pairs. -/
private theorem sigmaRegular_succ {m : ℕ} (hm : 3 ≤ m) {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀)
    (hσ₀_le : σ₀ ≤ (1 : ℝ) / 65536) (hreg : SigmaRegular m σ₀) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ σ₁ < σ₀ ∧ SigmaRegular (m + 1) σ₁ := by
  rcases hreg with ⟨a₀, b₀, b'₀, haC, hbC, hb'C, ha_neg, ha_inj, hb_pos, hb'_pos, hbb',
    heven₀, hinj₀⟩
  let δ : ℝ := 2 * Real.pi / (4 * (m : ℝ) + 1)
  obtain ⟨θ₀, hθ₀_pos, hθ'₀_lt, hcr, hjac_ineq⟩ := exists_cone_angle hm hσ₀_pos hσ₀_le
  let θ'₀ : ℝ := θ₀ + δ
  have hδ_pos : 0 < δ := div_pos (by positivity) (by positivity)
  have hθ'₀_pos : 0 < θ'₀ := by dsimp [θ'₀]; linarith
  have hθ₀_lt : θ₀ < θ'₀ := by dsimp [θ'₀]; linarith
  have hpi2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos₀_pos : 0 < Real.cos θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos'₀_pos : 0 < Real.cos θ'₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt : Real.cos θ'₀ < Real.cos θ₀ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀_pos.le (by linarith) hθ₀_lt
  let σ₁ : ℝ := σ₀ * (Real.cos θ'₀ / Real.cos θ₀) ^ 4
  have hσ₁_pos : 0 < σ₁ := mul_pos hσ₀_pos (pow_pos (div_pos hcos'₀_pos hcos₀_pos) 4)
  have hσ₁_lt : σ₁ < σ₀ := by
    have hdiv_lt : Real.cos θ'₀ / Real.cos θ₀ < 1 := (div_lt_one hcos₀_pos).mpr hcos_lt
    have hpow_lt : (Real.cos θ'₀ / Real.cos θ₀) ^ 4 < 1 :=
      pow_lt_one₀ (div_pos hcos'₀_pos hcos₀_pos).le hdiv_lt (by norm_num)
    calc σ₁ = σ₀ * (Real.cos θ'₀ / Real.cos θ₀) ^ 4 := rfl
      _ < σ₀ * 1 := mul_lt_mul_of_pos_left hpow_lt hσ₀_pos
      _ = σ₀ := mul_one σ₀
  -- Build the (2m + 2)-component regularized map G : ℝ × (Fin (2*(m+1)) → ℝ) → Fin (2*(m+1)) → ℝ.
  let projOld : (Fin (2 * (m + 1)) → ℝ) → Fin (2 * m) → ℝ := fun w i => w ⟨i.val, by omega⟩
  let zOf : ℝ → ℂ := fun θ => ⟨-1, Real.tan θ⟩
  let Gc : ℝ × (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℂ := fun p k =>
    let η := p.1
    let y := projOld p.2
    let θ := p.2 ⟨2 * m, by omega⟩
    let θ' := p.2 ⟨2 * m + 1, by omega⟩
    let s := mkPairs (a₀ y) (b₀ y)
    let t := mkPairs (a₀ y) (b'₀ y)
    let z := zOf θ
    let z' := zOf θ'
    if hk : k.val < m then
      let ik : Fin (2 * m) := ⟨2 * k.val, by omega⟩
      inverseCoefficient s ik *
          ((z ^ 2 - (η : ℂ) ^ 2 * s ik ^ 2) * ((star z) ^ 2 - (η : ℂ) ^ 2 * s ik ^ 2)) -
        (σ₁ : ℂ) * (inverseCoefficient t ik *
          ((z' ^ 2 - (η : ℂ) ^ 2 * t ik ^ 2) * ((star z') ^ 2 - (η : ℂ) ^ 2 * t ik ^ 2)))
    else
      z * (4 * Complex.I * (Real.tan θ : ℂ)) *
          (∏ j : Fin (2 * m), ((η : ℂ) ^ 2 * s j ^ 2 - z ^ 2)) -
        (σ₁ : ℂ) * (z' * (4 * Complex.I * (Real.tan θ' : ℂ)) *
          (∏ j : Fin (2 * m), ((η : ℂ) ^ 2 * t j ^ 2 - z' ^ 2)))
  let G : ℝ × (Fin (2 * (m + 1)) → ℝ) → Fin (2 * (m + 1)) → ℝ := fun p i =>
    let k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then (Gc p k).re else (Gc p k).im
  let w₀ : Fin (2 * (m + 1)) → ℝ := fun i =>
    if i.val < 2 * m then 0 else if i.val = 2 * m then θ₀ else θ'₀
  have hw₀_old : projOld w₀ = 0 := by
    ext i; simp [projOld, w₀, i.isLt]
  have hw₀_θ : w₀ ⟨2 * m, by omega⟩ = θ₀ := by simp [w₀]
  have hw₀_θ' : w₀ ⟨2 * m + 1, by omega⟩ = θ'₀ := by simp [w₀]
  -- Smoothness (ContDiffAt ℝ 1) of G at (0, w₀).
  have hG_contDiff : ContDiffAt ℝ 1 G (0, w₀) := by
    have hproj : ContDiff ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => projOld p.2) :=
      contDiff_pi.mpr fun i =>
        (contDiff_apply ℝ ℝ (⟨i.val, by omega⟩ : Fin (2 * (m + 1)))).comp contDiff_snd
    have hpairC : ∀ (f g : (Fin (2 * m) → ℝ) → Fin m → ℝ),
        ContDiffAt ℝ 1 f 0 → ContDiffAt ℝ 1 g 0 →
        ∀ j : Fin (2 * m), ContDiffAt ℝ 1
          (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => mkPairs (f (projOld p.2)) (g (projOld p.2)) j)
          (0, w₀) := by
      intro f g hf hg j
      let l : Fin m := ⟨j.val / 2, by omega⟩
      have hfl : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => f (projOld p.2) l)
          (0, w₀) :=
        ((contDiff_apply ℝ ℝ l).contDiffAt.comp _ (by simpa [hw₀_old] using hf)).comp _
          hproj.contDiffAt
      have hgl : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => g (projOld p.2) l)
          (0, w₀) :=
        ((contDiff_apply ℝ ℝ l).contDiffAt.comp _ (by simpa [hw₀_old] using hg)).comp _
          hproj.contDiffAt
      have hmk : ∀ (u v : ℝ × (Fin (2 * (m + 1)) → ℝ) → ℝ),
          ContDiffAt ℝ 1 u (0, w₀) → ContDiffAt ℝ 1 v (0, w₀) →
          ContDiffAt ℝ 1 (fun p => (⟨u p, v p⟩ : ℂ)) (0, w₀) := by
        intro u v hu hv
        have heq : (fun p => (⟨u p, v p⟩ : ℂ)) =
            fun p => (u p : ℂ) + Complex.I * (v p : ℂ) := by
          ext p; apply Complex.ext <;> simp
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hu).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hv))
      unfold mkPairs
      by_cases he : j.val % 2 = 0
      · simp only [he, ↓reduceIte]; exact hmk _ _ hfl hgl
      · simp only [he, ↓reduceIte]; exact hmk _ _ hfl hgl.neg
    have hsC := hpairC a₀ b₀ haC hbC
    have htC := hpairC a₀ b'₀ haC hb'C
    have hprodC : ∀ {α : Type} (S : Finset α)
        (F : α → ℝ × (Fin (2 * (m + 1)) → ℝ) → ℂ),
        (∀ x ∈ S, ContDiffAt ℝ 1 (F x) (0, w₀)) →
        ContDiffAt ℝ 1 (fun p => ∏ x ∈ S, F x p) (0, w₀) := by
      classical
      intro α S F hF
      induction S using Finset.induction_on with
      | empty => simpa using contDiffAt_const (c := (1 : ℂ))
      | @insert a S ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hF a (Finset.mem_insert_self a S)).mul
            (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))
    have hicC : ∀ (u : (ℝ × (Fin (2 * (m + 1)) → ℝ)) → Fin (2 * m) → ℂ),
        (∀ j, ContDiffAt ℝ 1 (fun p => u p j) (0, w₀)) →
        ∀ i : Fin (2 * m), ContDiffAt ℝ 1 (fun p => inverseCoefficient (u p) i) (0, w₀) := by
      intro u hu i
      unfold inverseCoefficient
      exact (hu i).mul (hprodC _ _ fun j _ => ((hu j).pow 2).sub ((hu i).pow 2))
    have htanC : ∀ (idx : Fin (2 * (m + 1))), Real.cos (w₀ idx) ≠ 0 →
        ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => (Real.tan (p.2 idx) : ℂ))
          (0, w₀) := by
      intro idx hcos
      have hcoord : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => p.2 idx) (0, w₀) :=
        ((contDiff_apply ℝ ℝ idx).comp contDiff_snd).contDiffAt
      have htan : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => Real.tan (p.2 idx))
          (0, w₀) := by
        simp_rw [Real.tan_eq_sin_div_cos]
        exact (Real.contDiff_sin.contDiffAt.comp _ hcoord).div
          (Real.contDiff_cos.contDiffAt.comp _ hcoord) hcos
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ htan
    have hzC : ∀ (idx : Fin (2 * (m + 1))), Real.cos (w₀ idx) ≠ 0 →
        ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => zOf (p.2 idx)) (0, w₀) := by
      intro idx hcos
      have heq : (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => zOf (p.2 idx)) =
          fun p => (-1 : ℂ) + Complex.I * (Real.tan (p.2 idx) : ℂ) := by
        ext p; apply Complex.ext <;>
          simp only [zOf, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
            Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, sub_zero,
            add_zero, neg_zero, zero_add]
      rw [heq]
      exact contDiffAt_const.add (contDiffAt_const.mul (htanC idx hcos))
    have hηC : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) => (p.1 : ℂ)) (0, w₀) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiff_fst.contDiffAt
    have hstarC : ∀ {f : ℝ × (Fin (2 * (m + 1)) → ℝ) → ℂ},
        ContDiffAt ℝ 1 f (0, w₀) → ContDiffAt ℝ 1 (fun p => star (f p)) (0, w₀) :=
      fun hf => Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ hf
    have hz1 := hzC ⟨2 * m, by omega⟩ (by rw [hw₀_θ]; exact hcos₀_pos.ne')
    have hz2 := hzC ⟨2 * m + 1, by omega⟩ (by rw [hw₀_θ']; exact hcos'₀_pos.ne')
    have ht1 := htanC ⟨2 * m, by omega⟩ (by rw [hw₀_θ]; exact hcos₀_pos.ne')
    have ht2 := htanC ⟨2 * m + 1, by omega⟩ (by rw [hw₀_θ']; exact hcos'₀_pos.ne')
    have hGc : ∀ k : Fin (m + 1), ContDiffAt ℝ 1 (fun p => Gc p k) (0, w₀) := by
      intro k
      dsimp only [Gc]
      by_cases hk : k.val < m
      · simp only [hk, ↓reduceDIte]
        let ik : Fin (2 * m) := ⟨2 * k.val, by omega⟩
        exact ((hicC _ hsC ik).mul
            (((hz1.pow 2).sub ((hηC.pow 2).mul ((hsC ik).pow 2))).mul
              (((hstarC hz1).pow 2).sub ((hηC.pow 2).mul ((hsC ik).pow 2))))).sub
          (contDiffAt_const.mul ((hicC _ htC ik).mul
            (((hz2.pow 2).sub ((hηC.pow 2).mul ((htC ik).pow 2))).mul
              (((hstarC hz2).pow 2).sub ((hηC.pow 2).mul ((htC ik).pow 2))))))
      · simp only [hk, ↓reduceDIte]
        have hpS : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) =>
            ∏ j : Fin (2 * m),
              ((p.1 : ℂ) ^ 2 * mkPairs (a₀ (projOld p.2)) (b₀ (projOld p.2)) j ^ 2 -
                zOf (p.2 ⟨2 * m, by omega⟩) ^ 2)) (0, w₀) :=
          hprodC Finset.univ _ fun j _ => ((hηC.pow 2).mul ((hsC j).pow 2)).sub (hz1.pow 2)
        have hpT : ContDiffAt ℝ 1 (fun p : ℝ × (Fin (2 * (m + 1)) → ℝ) =>
            ∏ j : Fin (2 * m),
              ((p.1 : ℂ) ^ 2 * mkPairs (a₀ (projOld p.2)) (b'₀ (projOld p.2)) j ^ 2 -
                zOf (p.2 ⟨2 * m + 1, by omega⟩) ^ 2)) (0, w₀) :=
          hprodC Finset.univ _ fun j _ => ((hηC.pow 2).mul ((htC j).pow 2)).sub (hz2.pow 2)
        exact ((hz1.mul (contDiffAt_const.mul ht1)).mul hpS).sub
          (contDiffAt_const.mul ((hz2.mul (contDiffAt_const.mul ht2)).mul hpT))
    rw [contDiffAt_pi]
    intro i
    let k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
    dsimp only [G]
    by_cases he : i.val % 2 = 0
    · simp only [he, ↓reduceIte]
      exact Complex.reCLM.contDiff.contDiffAt.comp _ (hGc k)
    · simp only [he, ↓reduceIte]
      exact Complex.imCLM.contDiff.contDiffAt.comp _ (hGc k)
  -- Helper: z(θ)^2 * (star z(θ))^2 = (cos θ)^{-4}.
  have hzz : ∀ θ : ℝ, Real.cos θ ≠ 0 →
      (zOf θ) ^ 2 * (star (zOf θ)) ^ 2 = (((Real.cos θ ^ 4)⁻¹ : ℝ) : ℂ) := by
    intro θ hc
    have h1 : 1 + Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      rw [one_add_div (pow_ne_zero 2 hc)]
      rw [add_comm, Real.sin_sq_add_cos_sq, one_div]
    have h2 : (zOf θ) ^ 2 * (star (zOf θ)) ^ 2 = (((1 + Real.tan θ ^ 2) ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [zOf, sq, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re]
        ring
      · simp only [zOf, sq, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_im]
        ring
    have h4 : (Real.cos θ ^ 2) ^ 2 = Real.cos θ ^ 4 := by ring
    rw [h2, h1, inv_pow, h4]
  -- Helper: R(θ) = sin θ / cos θ ^ (4m + 2), matching at θ₀ and θ'₀.
  let Rfn : ℝ → ℝ := fun θ => Real.sin θ / Real.cos θ ^ (4 * m + 2)
  have hR_match : Rfn θ₀ = σ₁ * Rfn θ'₀ := by
    dsimp [Rfn, σ₁]
    rw [← hcr]
    unfold coneRatio
    change Real.sin θ₀ / Real.cos θ₀ ^ (4 * m + 2) =
      Real.sin θ₀ / Real.sin θ'₀ * (Real.cos θ'₀ / Real.cos θ₀) ^ (4 * m - 2) *
        (Real.cos θ'₀ / Real.cos θ₀) ^ 4 * (Real.sin θ'₀ / Real.cos θ'₀ ^ (4 * m + 2))
    have hsin'_ne : Real.sin θ'₀ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ'₀_pos (by linarith)).ne'
    have hpow_add : (Real.cos θ'₀ / Real.cos θ₀) ^ (4 * m - 2) *
        (Real.cos θ'₀ / Real.cos θ₀) ^ 4 = (Real.cos θ'₀ / Real.cos θ₀) ^ (4 * m + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_assoc (_ / _), hpow_add, div_pow, mul_right_comm, div_mul_div_cancel₀ hsin'_ne]
    exact (div_mul_div_cancel₀ (pow_ne_zero (4 * m + 2) hcos'₀_pos.ne')).symm
  have hexp_match : Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ'₀ : ℂ)) =
      Complex.exp (-Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ₀ : ℂ)) := by
    have hargR : (4 * (m : ℝ) + 1) * θ'₀ = (4 * (m : ℝ) + 1) * θ₀ + 2 * Real.pi := by
      have hN_ne : (4 * (m : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      dsimp only [θ'₀, δ]; rw [mul_add, mul_div_cancel₀ _ hN_ne]
    have harg : -Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ'₀ : ℂ) =
        -Complex.I * ((4 * (m : ℝ) + 1 : ℝ) : ℂ) * (θ₀ : ℂ) - (2 * Real.pi * Complex.I) := by
      have hC := congrArg (fun r : ℝ => (r : ℂ)) hargR
      push_cast at hC ⊢
      linear_combination -Complex.I * hC
    rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  -- Verify G (0, w₀) = 0.
  have hG_zero : G (0, w₀) = 0 := by
    have hGc0 : ∀ k : Fin (m + 1), Gc (0, w₀) k = 0 := by
      intro k
      simp only [Gc, hw₀_old, hw₀_θ, hw₀_θ', Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, sub_zero, zero_sub]
      by_cases hk : k.val < m
      · simp only [hk, ↓reduceDIte, hzz θ₀ hcos₀_pos.ne', hzz θ'₀ hcos'₀_pos.ne']
        have hev := heven₀ ⟨k.val, hk⟩
        have hσ_eq : (σ₁ : ℂ) * (((Real.cos θ'₀ ^ 4)⁻¹ : ℝ) : ℂ) =
            (σ₀ : ℂ) * (((Real.cos θ₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hc4 : Real.cos θ'₀ ^ 4 ≠ 0 := pow_ne_zero 4 hcos'₀_pos.ne'
          dsimp only [σ₁]; rw [div_pow, div_eq_mul_inv, mul_assoc σ₀]
          rw [mul_right_comm (Real.cos θ'₀ ^ 4), mul_inv_cancel₀ hc4, one_mul]
        rw [hev]
        linear_combination inverseCoefficient (mkPairs (a₀ 0) (b'₀ 0)) ⟨2 * k.val, by omega⟩ *
          (-hσ_eq)
      · simp only [hk, ↓reduceDIte]
        rw [cone_limit_identity m hcos₀_pos.ne', cone_limit_identity m hcos'₀_pos.ne',
          hexp_match]
        change (-4 * Complex.I) * ((Rfn θ₀ : ℂ) * _) -
          (σ₁ : ℂ) * ((-4 * Complex.I) * ((Rfn θ'₀ : ℂ) * _)) = 0
        rw [hR_match]
        push_cast
        ring
    ext i
    simp [G, hGc0]
  -- Verify injectivity of fderiv (fun w => G (0, w)) w₀ (block-triangular elimination).
  have hG_inj : Function.Injective (fderiv ℝ (fun w => G (0, w)) w₀) := by
    have hdiffG : DifferentiableAt ℝ (fun w => G (0, w)) w₀ :=
      (hG_contDiff.differentiableAt one_ne_zero).comp w₀
        (hasFDerivAt_prodMk_right (0 : ℝ) w₀).differentiableAt
    intro v₁ v₂ hfv
    let v : Fin (2 * (m + 1)) → ℝ := v₁ - v₂
    have hfv0 : fderiv ℝ (fun w => G (0, w)) w₀ v = 0 := by simp [v, map_sub, hfv]
    have hdir : ∀ i : Fin (2 * (m + 1)),
        HasDerivAt (fun τ : ℝ => G (0, w₀ + τ • v) i) 0 0 := by
      intro i
      have hc : HasDerivAt (fun τ : ℝ => w₀ + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w₀
      have hdg : HasFDerivAt (fun w => G (0, w))
          (fderiv ℝ (fun w => G (0, w)) w₀) (w₀ + (0 : ℝ) • v) := by
        simpa using hdiffG.hasFDerivAt
      simpa [hfv0] using (hasDerivAt_pi.mp (hdg.comp_hasDerivAt (0 : ℝ) hc)) i
    -- Step 1: Bottom 2 x 2 block forces dθ = v (2m) = 0 and dθ' = v (2m + 1) = 0.
    let dθ : ℝ := v ⟨2 * m, by omega⟩
    let dθ' : ℝ := v ⟨2 * m + 1, by omega⟩
    have hdir_last : HasDerivAt (fun τ : ℝ => Gc (0, w₀ + τ • v) (Fin.last m)) 0 0 := by
      have hre := hdir ⟨2 * m, by omega⟩
      have him := hdir ⟨2 * m + 1, by omega⟩
      have hdiv0 : (2 * m) / 2 = m := by omega
      have hmod0 : (2 * m) % 2 = 0 := by omega
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hmod1 : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [G, hdiv0, hmod0, ↓reduceIte] at hre
      simp only [G, hdiv1, hmod1, ↓reduceIte] at him
      have heq : (fun τ : ℝ => Gc (0, w₀ + τ • v) (Fin.last m)) = fun τ =>
          ((Gc (0, w₀ + τ • v) (Fin.last m)).re : ℂ) +
            Complex.I * ((Gc (0, w₀ + τ • v) (Fin.last m)).im : ℂ) := by
        ext τ; apply Complex.ext <;> simp
      rw [heq]
      have h1 : HasDerivAt (fun τ : ℝ => ((Gc (0, w₀ + τ • v) (Fin.last m)).re : ℂ)) 0 0 := by
        have h0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hre
        have he : Complex.ofRealCLM (0 : ℝ) = 0 := map_zero _
        exact he ▸ h0
      have h2 : HasDerivAt
          (fun τ : ℝ => Complex.I * ((Gc (0, w₀ + τ • v) (Fin.last m)).im : ℂ)) 0 0 := by
        have h0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) him).const_mul Complex.I
        have he : Complex.I * Complex.ofRealCLM (0 : ℝ) = 0 := by simp
        exact he ▸ h0
      have h3 := h1.add h2
      rw [add_zero] at h3
      exact h3
    have hlast_eq : (fun τ : ℝ => Gc (0, w₀ + τ • v) (Fin.last m)) = fun τ =>
        let z1 : ℂ := ⟨-1, Real.tan (θ₀ + τ * dθ)⟩
        let z2 : ℂ := ⟨-1, Real.tan (θ₀ + δ + τ * dθ')⟩
        z1 * (4 * Complex.I * (Real.tan (θ₀ + τ * dθ) : ℂ)) * (∏ _j : Fin (2 * m), (-z1 ^ 2)) -
          (σ₁ : ℂ) * (z2 * (4 * Complex.I * (Real.tan (θ₀ + δ + τ * dθ') : ℂ)) *
            (∏ _j : Fin (2 * m), (-z2 ^ 2))) := by
      ext τ
      have hnl : ¬ (Fin.last m).val < m := lt_irrefl m
      simp only [Gc, hnl, ↓reduceDIte, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, zero_sub, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₀_θ, hw₀_θ']
      rfl
    rw [hlast_eq] at hdir_last
    obtain ⟨hdθ_zero, hdθ'_zero⟩ := cone_angle_block m hδ_pos hθ₀_pos
      (show θ₀ + δ < Real.pi / 2 by linarith) hR_match hexp_match hjac_ineq hdir_last
    -- Step 2: With dθ = dθ' = 0, top 2m components collapse to (cos θ₀)^{-4} • old residual!
    let vold : Fin (2 * m) → ℝ := projOld v
    let oldRes : (Fin (2 * m) → ℝ) → Fin (2 * m) → ℝ := fun y i =>
      let l : Fin m := ⟨i.val / 2, by omega⟩
      let z := inverseCoefficient (mkPairs (a₀ y) (b₀ y)) ⟨2 * l.val, by omega⟩ -
        (σ₀ : ℂ) * inverseCoefficient (mkPairs (a₀ y) (b'₀ y)) ⟨2 * l.val, by omega⟩
      if i.val % 2 = 0 then z.re else z.im
    have hold_eq : ∀ (τ : ℝ) (i : Fin (2 * m)),
        G (0, w₀ + τ • v) ⟨i.val, by omega⟩ = (Real.cos θ₀ ^ 4)⁻¹ * oldRes (τ • vold) i := by
      intro τ i
      have hlt : i.val / 2 < m := by omega
      have hθτ : (w₀ + τ • v) ⟨2 * m, by omega⟩ = θ₀ := by
        simp [hw₀_θ, dθ, hdθ_zero]
      have hθ'τ : (w₀ + τ • v) ⟨2 * m + 1, by omega⟩ = θ'₀ := by
        simp [hw₀_θ', dθ', hdθ'_zero]
      have hyτ : projOld (w₀ + τ • v) = τ • vold := by
        ext j; simp [projOld, w₀, j.isLt, vold]
      have hσ_eq : (σ₁ : ℂ) * (((Real.cos θ'₀ ^ 4)⁻¹ : ℝ) : ℂ) =
          (σ₀ : ℂ) * (((Real.cos θ₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
        have h := mul_inv_cancel_right₀ (pow_ne_zero 4 hcos'₀_pos.ne') (σ₀ * (Real.cos θ₀ ^ 4)⁻¹)
        dsimp [σ₁]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← h, div_pow]; congr 1; ring
      have hGc_eq : Gc (0, w₀ + τ • v) ⟨i.val / 2, by omega⟩ =
          (((Real.cos θ₀ ^ 4)⁻¹ : ℝ) : ℂ) *
            (inverseCoefficient (mkPairs (a₀ (τ • vold)) (b₀ (τ • vold)))
                ⟨2 * (i.val / 2), by omega⟩ -
              (σ₀ : ℂ) * inverseCoefficient (mkPairs (a₀ (τ • vold)) (b'₀ (τ • vold)))
                ⟨2 * (i.val / 2), by omega⟩) := by
        simp only [Gc, hlt, ↓reduceDIte, hyτ, hθτ, hθ'τ, Complex.ofReal_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
          hzz θ₀ hcos₀_pos.ne', hzz θ'₀ hcos'₀_pos.ne']
        linear_combination
          inverseCoefficient (mkPairs (a₀ (τ • vold)) (b'₀ (τ • vold)))
            ⟨2 * (i.val / 2), by omega⟩ * (-hσ_eq)
      dsimp only [G, oldRes]
      rw [hGc_eq]
      by_cases he : i.val % 2 = 0 <;>
        simp only [he, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hold_diff : DifferentiableAt ℝ oldRes 0 := by
      have hemb : oldRes = fun y i =>
          (Real.cos θ₀ ^ 4) * G (0, fun k =>
            if hk : k.val < 2 * m then y ⟨k.val, hk⟩
            else if k.val = 2 * m then θ₀ else θ'₀) ⟨i.val, by omega⟩ := by
        ext y i
        let emb : Fin (2 * (m + 1)) → ℝ := fun k =>
          if hk : k.val < 2 * m then y ⟨k.val, hk⟩
          else if k.val = 2 * m then θ₀ else θ'₀
        have hlt : i.val / 2 < m := by omega
        have hy : projOld emb = y := by ext j; simp [projOld, emb, j.isLt]
        have h1 : emb ⟨2 * m, by omega⟩ = θ₀ := by simp [emb]
        have h2 : emb ⟨2 * m + 1, by omega⟩ = θ'₀ := by simp [emb]
        have hσ_eq : (σ₁ : ℂ) * (((Real.cos θ'₀ ^ 4)⁻¹ : ℝ) : ℂ) =
            (σ₀ : ℂ) * (((Real.cos θ₀ ^ 4)⁻¹ : ℝ) : ℂ) := by
          have h := mul_inv_cancel_right₀ (pow_ne_zero 4 hcos'₀_pos.ne') (σ₀ * (Real.cos θ₀ ^ 4)⁻¹)
          dsimp [σ₁]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← h, div_pow]; congr 1; ring
        have hGc_e : Gc (0, emb) ⟨i.val / 2, by omega⟩ =
            (((Real.cos θ₀ ^ 4)⁻¹ : ℝ) : ℂ) *
              (inverseCoefficient (mkPairs (a₀ y) (b₀ y)) ⟨2 * (i.val / 2), by omega⟩ -
                (σ₀ : ℂ) * inverseCoefficient (mkPairs (a₀ y) (b'₀ y))
                  ⟨2 * (i.val / 2), by omega⟩) := by
          simp only [Gc, hlt, ↓reduceDIte, hy, h1, h2, Complex.ofReal_zero,
            zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
            hzz θ₀ hcos₀_pos.ne', hzz θ'₀ hcos'₀_pos.ne']
          linear_combination
            inverseCoefficient (mkPairs (a₀ y) (b'₀ y)) ⟨2 * (i.val / 2), by omega⟩ * (-hσ_eq)
        change oldRes y i = Real.cos θ₀ ^ 4 * G (0, emb) ⟨i.val, by omega⟩
        have hne4 : Real.cos θ₀ ^ 4 ≠ 0 := pow_ne_zero 4 hcos₀_pos.ne'
        dsimp only [G, oldRes]
        rw [hGc_e]
        by_cases he : i.val % 2 = 0
        · simp only [he, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀ hne4, one_mul]
        · simp only [he, ↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, ← mul_assoc, mul_inv_cancel₀ hne4, one_mul]
      rw [hemb, differentiableAt_pi]
      intro i
      have hemb_d : DifferentiableAt ℝ (fun y : Fin (2 * m) → ℝ =>
          (fun k : Fin (2 * (m + 1)) =>
            if hk : k.val < 2 * m then y ⟨k.val, hk⟩
            else if k.val = 2 * m then θ₀ else θ'₀)) 0 := by
        rw [differentiableAt_pi]
        intro k
        by_cases hk : k.val < 2 * m
        · simp only [hk, ↓reduceDIte]
          exact differentiableAt_apply (⟨k.val, hk⟩ : Fin (2 * m)) _
        · simp only [hk, ↓reduceDIte]; exact differentiableAt_const _
      have hemb0 : (fun k : Fin (2 * (m + 1)) =>
          if hk : k.val < 2 * m then (0 : Fin (2 * m) → ℝ) ⟨k.val, hk⟩
          else if k.val = 2 * m then θ₀ else θ'₀) = w₀ := by
        ext k; by_cases hk : k.val < 2 * m <;> simp [w₀, hk]
      have hgi : DifferentiableAt ℝ (fun w => G (0, w) ⟨i.val, by omega⟩) w₀ :=
        differentiableAt_pi.mp hdiffG ⟨i.val, by omega⟩
      have hcomp := DifferentiableAt.comp (g := fun w => G (0, w) ⟨i.val, by omega⟩) 0
        (hemb0.symm ▸ hgi) hemb_d
      exact hcomp.const_mul _
    have hfold : fderiv ℝ oldRes 0 vold = 0 := by
      ext i
      have hc : HasDerivAt (fun τ : ℝ => τ • vold) vold 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const vold
      have hod : HasFDerivAt oldRes (fderiv ℝ oldRes 0) ((0 : ℝ) • vold) := by
        simpa using hold_diff.hasFDerivAt
      have h1 := (hasDerivAt_pi.mp (hod.comp_hasDerivAt (0 : ℝ) hc)) i
      have h2 := hdir ⟨i.val, by omega⟩
      simp_rw [hold_eq] at h2
      have h3 := h1.const_mul (Real.cos θ₀ ^ 4)⁻¹
      have hu := h3.unique h2
      exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero (pow_ne_zero 4 hcos₀_pos.ne'))
    have hvold_zero : vold = 0 := hinj₀ (by rw [hfold, map_zero])
    have hv_zero : v = 0 := by
      ext i
      by_cases hi : i.val < 2 * m
      · exact congrFun hvold_zero ⟨i.val, hi⟩
      · by_cases hi2 : i.val = 2 * m
        · have : i = ⟨2 * m, by omega⟩ := Fin.ext hi2
          rw [this]; exact hdθ_zero
        · have hi_lt : i.val < 2 * (m + 1) := i.isLt
          have hval : i.val = 2 * m + 1 := by
            by_contra hne; exact hi2 (by omega)
          have : i = ⟨2 * m + 1, by omega⟩ := Fin.ext hval
          rw [this]; exact hdθ'_zero
    exact sub_eq_zero.mp hv_zero
  -- Apply exists_implicit_curve to G at (0, w₀) and pick small η > 0!
  obtain ⟨g, hg0, hg_cont, hg_zero, hg_inj⟩ := exists_implicit_curve hG_contDiff hG_zero hG_inj
  refine ⟨σ₁, hσ₁_pos, hσ₁_lt, ?_⟩
  -- Choose open admissibility conditions preserved near η = 0.
  have hg_coord : ∀ idx : Fin (2 * (m + 1)), ContinuousAt (fun η => g η idx) 0 :=
    fun idx => ContinuousAt.comp (g := fun w : Fin (2 * (m + 1)) → ℝ => w idx)
      (continuousAt_apply idx _) hg_cont
  have hg_old : ContinuousAt (fun η => projOld (g η)) 0 :=
    continuousAt_pi.mpr fun i => hg_coord ⟨i.val, by omega⟩
  have hg_θ : ContinuousAt (fun η => g η ⟨2 * m, by omega⟩) 0 := hg_coord ⟨2 * m, by omega⟩
  have hg_θ' : ContinuousAt (fun η => g η ⟨2 * m + 1, by omega⟩) 0 :=
    hg_coord ⟨2 * m + 1, by omega⟩
  have ha_cont : ContinuousAt a₀ 0 := haC.continuousAt
  have hb_cont : ContinuousAt b₀ 0 := hbC.continuousAt
  have hb'_cont : ContinuousAt b'₀ 0 := hb'C.continuousAt
  have ha_c : ∀ l : Fin m, ContinuousAt (fun y => a₀ y l) 0 :=
    fun l => ContinuousAt.comp (g := fun x : Fin m → ℝ => x l) (continuousAt_apply l _) ha_cont
  have hb_c : ∀ l : Fin m, ContinuousAt (fun y => b₀ y l) 0 :=
    fun l => ContinuousAt.comp (g := fun x : Fin m → ℝ => x l) (continuousAt_apply l _) hb_cont
  have hb'_c : ∀ l : Fin m, ContinuousAt (fun y => b'₀ y l) 0 :=
    fun l => ContinuousAt.comp (g := fun x : Fin m → ℝ => x l) (continuousAt_apply l _) hb'_cont
  have ha_ev : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ),
      (∀ l, a₀ y l < 0) ∧ Function.Injective (a₀ y) ∧
        (∀ l, 0 < b₀ y l) ∧ (∀ l, 0 < b'₀ y l) := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ), ∀ l, a₀ y l < 0 :=
      Filter.eventually_all.mpr fun l => (ha_c l).eventually (Iio_mem_nhds (ha_neg l))
    have h2 : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ), ∀ l₁ l₂ : Fin m, l₁ ≠ l₂ → a₀ y l₁ ≠ a₀ y l₂ :=
      Filter.eventually_all.mpr fun l₁ => Filter.eventually_all.mpr fun l₂ => by
        by_cases hne : l₁ = l₂
        · exact Filter.Eventually.of_forall fun _ h => absurd hne h
        · exact ((ha_c l₁).sub (ha_c l₂)).eventually_ne
            (sub_ne_zero.mpr (ha_inj.ne hne)) |>.mono fun _ hy _ => sub_ne_zero.mp hy
    have h3 : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ), ∀ l, 0 < b₀ y l :=
      Filter.eventually_all.mpr fun l => (hb_c l).eventually (Ioi_mem_nhds (hb_pos l))
    have h4 : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ), ∀ l, 0 < b'₀ y l :=
      Filter.eventually_all.mpr fun l => (hb'_c l).eventually (Ioi_mem_nhds (hb'_pos l))
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    exact ⟨hy1, fun l₁ l₂ h => Classical.byContradiction fun hne => hy2 l₁ l₂ hne h, hy3, hy4⟩
  have hCD_ev : ∀ᶠ y in 𝓝 (0 : Fin (2 * m) → ℝ),
      ContDiffAt ℝ 1 a₀ y ∧ ContDiffAt ℝ 1 b₀ y ∧ ContDiffAt ℝ 1 b'₀ y :=
    ((haC.eventually (by norm_num)).and (hbC.eventually (by norm_num))).and
      (hb'C.eventually (by norm_num)) |>.mono fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  have h0_old : projOld (g 0) = 0 := by rw [hg0, hw₀_old]
  have hsep_ev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ l : Fin m, η * (-a₀ (projOld (g η)) l) < 1 :=
    Filter.eventually_all.mpr fun l => by
      have hac : ContinuousAt (fun η => a₀ (projOld (g η)) l) 0 :=
        ContinuousAt.comp (g := fun y => a₀ y l) (f := fun η => projOld (g η))
          (h0_old.symm ▸ ha_c l) hg_old
      exact (continuousAt_id.mul hac.neg).eventually
        (Iio_mem_nhds (show (0 : ℝ) * (-a₀ (projOld (g 0)) l) < 1 by norm_num))
  have hθ_ev : ∀ᶠ η in 𝓝 (0 : ℝ),
      0 < g η ⟨2 * m, by omega⟩ ∧
        g η ⟨2 * m, by omega⟩ < g η ⟨2 * m + 1, by omega⟩ ∧
        g η ⟨2 * m + 1, by omega⟩ < Real.pi / 2 := by
    have t1 := hg_θ.eventually (Ioi_mem_nhds
      (show (0 : ℝ) < g 0 ⟨2 * m, by omega⟩ by rw [hg0, hw₀_θ]; exact hθ₀_pos))
    have t2 := (hg_θ'.sub hg_θ).eventually (Ioi_mem_nhds
      (show (0 : ℝ) < g 0 ⟨2 * m + 1, by omega⟩ - g 0 ⟨2 * m, by omega⟩ by
        rw [hg0, hw₀_θ, hw₀_θ']; exact sub_pos.mpr hθ₀_lt))
    have t3 := hg_θ'.eventually (Iio_mem_nhds
      (show g 0 ⟨2 * m + 1, by omega⟩ < Real.pi / 2 by rw [hg0, hw₀_θ']; linarith))
    filter_upwards [t1, t2, t3] with η h1 h2 h3
    change 0 < g η ⟨2 * m + 1, by omega⟩ - g η ⟨2 * m, by omega⟩ at h2
    exact ⟨h1, by linarith, h3⟩
  have hall_ev := hg_zero.and <| hg_inj.and <|
    (hg_old.eventually (h0_old.symm ▸ ha_ev)).and <|
    (hg_old.eventually (h0_old.symm ▸ hCD_ev)).and <|
    hsep_ev.and hθ_ev
  rcases Metric.eventually_nhds_iff.mp hall_ev with ⟨r, hr, hball⟩
  let η : ℝ := r / 2
  have hη_pos : 0 < η := half_pos hr
  obtain ⟨hGη, hinjη, ⟨haη_neg, haη_inj, hbη_pos, hb'η_pos⟩, ⟨haηC, hbηC, hb'ηC⟩,
    hsepη, hθη_pos, hθη_lt, hθ'η_lt⟩ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact half_lt_self hr)
  let wη := g η
  let a₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (a₀ (projOld (wη + u))) (-η⁻¹)
  let b₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (b₀ (projOld (wη + u))) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m, by omega⟩))
  let b'₁ : (Fin (2 * (m + 1)) → ℝ) → Fin (m + 1) → ℝ := fun u =>
    Fin.snoc (b'₀ (projOld (wη + u))) (η⁻¹ * Real.tan ((wη + u) ⟨2 * m + 1, by omega⟩))
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hGc_scale : ∀ (u : Fin (2 * (m + 1)) → ℝ) (k : Fin (m + 1)),
      inverseCoefficient (mkPairs (a₁ u) (b₁ u)) ⟨2 * k.val, by omega⟩ -
        (σ₁ : ℂ) * inverseCoefficient (mkPairs (a₁ u) (b'₁ u)) ⟨2 * k.val, by omega⟩ =
      ((if k.val < m then (η ^ 4)⁻¹ else (η ^ (4 * m + 3))⁻¹ : ℝ) : ℂ) * Gc (η, wη + u) k := by
    intro u k
    let y := projOld (wη + u)
    let θ := (wη + u) ⟨2 * m, by omega⟩
    let θ' := (wη + u) ⟨2 * m + 1, by omega⟩
    obtain ⟨hs_old, hs_new⟩ :=
      inverseCoefficient_snoc_pair (a₀ y) (b₀ y) (-η⁻¹) (η⁻¹ * Real.tan θ)
    obtain ⟨ht_old, ht_new⟩ :=
      inverseCoefficient_snoc_pair (a₀ y) (b'₀ y) (-η⁻¹) (η⁻¹ * Real.tan θ')
    have hzs : (⟨-η⁻¹, η⁻¹ * Real.tan θ⟩ : ℂ) = ((η : ℂ))⁻¹ * zOf θ := by
      apply Complex.ext <;> simp [zOf]
    have hzt : (⟨-η⁻¹, η⁻¹ * Real.tan θ'⟩ : ℂ) = ((η : ℂ))⁻¹ * zOf θ' := by
      apply Complex.ext <;> simp [zOf]
    have hstar_s : star (((η : ℂ))⁻¹ * zOf θ) = ((η : ℂ))⁻¹ * star (zOf θ) := by simp
    have hstar_t : star (((η : ℂ))⁻¹ * zOf θ') = ((η : ℂ))⁻¹ * star (zOf θ') := by simp
    by_cases hk : k.val < m
    · have hs_k := hs_old ⟨k.val, hk⟩
      have ht_k := ht_old ⟨k.val, hk⟩
      change inverseCoefficient (mkPairs (Fin.snoc (a₀ y) (-η⁻¹))
            (Fin.snoc (b₀ y) (η⁻¹ * Real.tan θ))) ⟨2 * k.val, by omega⟩ -
          (σ₁ : ℂ) * inverseCoefficient (mkPairs (Fin.snoc (a₀ y) (-η⁻¹))
            (Fin.snoc (b'₀ y) (η⁻¹ * Real.tan θ'))) ⟨2 * k.val, by omega⟩ = _
      rw [hs_k, ht_k, hzs, hzt, hstar_s, hstar_t]
      simp only [Gc, hk, ↓reduceDIte]
      have hq (a b : ℂ) : ((η : ℂ)⁻¹ * a) ^ 2 - b = ((η : ℂ)⁻¹) ^ 2 * (a ^ 2 - (η : ℂ) ^ 2 * b) :=
        by rw [mul_sub, ← mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hηc, one_pow, one_mul]
      push_cast; simp only [hq, ← inv_pow]; ring
    · have hk_eq : k.val = m := by omega
      have hidx : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      change inverseCoefficient (mkPairs (Fin.snoc (a₀ y) (-η⁻¹))
            (Fin.snoc (b₀ y) (η⁻¹ * Real.tan θ))) ⟨2 * m, by omega⟩ -
          (σ₁ : ℂ) * inverseCoefficient (mkPairs (Fin.snoc (a₀ y) (-η⁻¹))
            (Fin.snoc (b'₀ y) (η⁻¹ * Real.tan θ'))) ⟨2 * m, by omega⟩ = _
      rw [hs_new, ht_new, hzs, hzt, hstar_s, hstar_t]
      have hself_z : ∀ α : ℝ, (star (zOf α)) ^ 2 - (zOf α) ^ 2 =
          4 * Complex.I * (Real.tan α : ℂ) := by
        intro α
        have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
        rw [h4]
        apply Complex.ext
        · simp only [zOf, sq, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        · simp only [zOf, sq, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
      have hprod_z : ∀ (f : Fin (2 * m) → ℂ) (α : ℝ),
          (∏ j : Fin (2 * m), (f j ^ 2 - (((η : ℂ))⁻¹ * zOf α) ^ 2)) =
            (((η : ℂ)) ^ (4 * m))⁻¹ *
              ∏ j : Fin (2 * m), ((η : ℂ) ^ 2 * f j ^ 2 - (zOf α) ^ 2) := by
        intro f α
        have hfac : ∀ j : Fin (2 * m), f j ^ 2 - (((η : ℂ))⁻¹ * zOf α) ^ 2 =
            (((η : ℂ)) ^ 2)⁻¹ * ((η : ℂ) ^ 2 * f j ^ 2 - (zOf α) ^ 2) := by
          intro j; rw [mul_pow, inv_pow, mul_sub, inv_mul_cancel_left₀ (pow_ne_zero 2 hηc)]
        have h4m : 2 * (2 * m) = 4 * m := by ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← inv_pow, ← pow_mul, h4m]
      rw [hprod_z _ θ, hprod_z _ θ']
      have hdiff_z : ∀ α : ℝ, (((η : ℂ))⁻¹ * star (zOf α)) ^ 2 - (((η : ℂ))⁻¹ * zOf α) ^ 2 =
          (((η : ℂ)) ^ 2)⁻¹ * (4 * Complex.I * (Real.tan α : ℂ)) := by
        intro α; rw [mul_pow, mul_pow, ← mul_sub, hself_z, inv_pow]
      rw [hdiff_z θ, hdiff_z θ']
      simp only [Gc, hk, ↓reduceDIte]
      push_cast
      have hpow : (η : ℂ) ^ (4 * m + 3) = (η : ℂ) * (η : ℂ) ^ 2 * (η : ℂ) ^ (4 * m) := by
        have he : 4 * m + 3 = 1 + 2 + 4 * m := by omega
        rw [he, pow_add, pow_add, pow_one]
      rw [hpow]
      rw [mul_inv, mul_inv]
      ring
  let newRes : (Fin (2 * (m + 1)) → ℝ) → Fin (2 * (m + 1)) → ℝ := fun u i =>
    let k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
    let z := inverseCoefficient (mkPairs (a₁ u) (b₁ u)) ⟨2 * k.val, by omega⟩ -
      (σ₁ : ℂ) * inverseCoefficient (mkPairs (a₁ u) (b'₁ u)) ⟨2 * k.val, by omega⟩
    if i.val % 2 = 0 then z.re else z.im
  let cDiag : Fin (2 * (m + 1)) → ℝ := fun i =>
    if i.val / 2 < m then (η ^ 4)⁻¹ else (η ^ (4 * m + 3))⁻¹
  have hnewRes_eq : ∀ u i, newRes u i = cDiag i * G (η, wη + u) i := by
    intro u i
    dsimp only [newRes, G, cDiag]
    rw [hGc_scale u ⟨i.val / 2, by omega⟩]
    by_cases he : i.val % 2 = 0 <;>
      simp only [he, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have heven₁ : ∀ k : Fin (m + 1),
      inverseCoefficient (mkPairs (a₁ 0) (b₁ 0)) ⟨2 * k.val, by omega⟩ =
        (σ₁ : ℂ) * inverseCoefficient (mkPairs (a₁ 0) (b'₁ 0)) ⟨2 * k.val, by omega⟩ := by
    intro k
    have h0 := hGc_scale 0 k
    have hre : (Gc (η, wη) k).re = 0 := by
      have := congrFun hGη ⟨2 * k.val, by omega⟩
      have hd : (2 * k.val) / 2 = k.val := by omega
      have hm2 : (2 * k.val) % 2 = 0 := by omega
      simpa [G, hd, hm2] using this
    have him : (Gc (η, wη) k).im = 0 := by
      have := congrFun hGη ⟨2 * k.val + 1, by omega⟩
      have hd : (2 * k.val + 1) / 2 = k.val := by omega
      have hm2 : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simpa [G, hd, hm2] using this
    have hzk : Gc (η, wη + 0) k = 0 := by rw [add_zero]; exact Complex.ext hre him
    rw [hzk, mul_zero] at h0
    exact sub_eq_zero.mp h0
  exact sigmaRegular_of_cone_slice hη_pos hinjη haηC hbηC hb'ηC haη_neg haη_inj
    hbη_pos hb'η_pos hsepη hθη_pos hθη_lt hθ'η_lt
    (fun k => by simpa only [a₁, b₁, b'₁, add_zero] using heven₁ k) hnewRes_eq

/-- Transversal counterexamples with `0 < sigma <= 1 / 65536` exist for every `m >= 3`. -/
private theorem exists_sigmaRegular_of_three_le (m : ℕ) (hm : 3 ≤ m) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 65536 ∧ SigmaRegular m σ := by
  induction m, hm using Nat.le_induction with
  | base =>
      exact ⟨1 / 65536, by norm_num, le_rfl,
        sigmaRegular_three_of_mem_Ioo (by norm_num) (by norm_num)⟩
  | succ k hk ih =>
      rcases ih with ⟨σ₀, hσ₀_pos, hσ₀_le, hreg⟩
      obtain ⟨σ₁, hσ₁_pos, hσ₁_lt, hreg₁⟩ := sigmaRegular_succ hk hσ₀_pos hσ₀_le hreg
      exact ⟨σ₁, hσ₁_pos, hσ₁_lt.le.trans hσ₀_le, hreg₁⟩

/-- **Theorem 6 (Projective non-injectivity for all `m >= 3` at `p = 2m`)**: for every integer
`m >= 3`, there exist counterexamples to `Dunham`'s partial-fraction projective injectivity at
`(p, m) = (2m, m)` with `0 < sigma < 1` (and non-unit constant `Q_{s, t}(X) = C(sigma^{-1})`), as
well as counterexamples with `sigma > 1`. -/
theorem counterexample_all_even_ge_three (m : ℕ) (hm : 3 ≤ m) :
    (∃ (s t : Fin (2 * m) → ℂ) (σ : ℝ),
      Admissible m s ∧ Admissible m t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        0 < σ ∧ σ < 1 ∧
        (∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) ∧
        substitutedNumerator s t = Polynomial.C (((σ : ℂ))⁻¹)) ∧
    (∃ (s t : Fin (2 * m) → ℂ) (σ : ℝ),
      Admissible m s ∧ Admissible m t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        1 < σ ∧
        (∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) ∧
        substitutedNumerator s t = Polynomial.C (((σ : ℂ))⁻¹)) := by
  obtain ⟨σ, hσ_pos, hσ_le, hreg⟩ := exists_sigmaRegular_of_three_le m hm
  have hσ_lt1 : σ < 1 := hσ_le.trans_lt (by norm_num)
  obtain ⟨s, t, hs, ht, hre, hne, hrel⟩ := hreg.exists_counterexample
  have hp : 0 < 2 * m := by omega
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hQ₁ : substitutedNumerator s t = Polynomial.C (((σ : ℂ))⁻¹) :=
    (substitutedNumerator_eq_C_iff hp le_rfl hs ht _).mpr fun i => by
      rw [hrel i, ← mul_assoc, inv_mul_cancel₀ hσc, one_mul]
  have hrel₂ : ∀ i, inverseCoefficient t i = ((σ⁻¹ : ℝ) : ℂ) * inverseCoefficient s i := by
    intro i
    rw [hrel i, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hσc, one_mul]
  have hQ₂ : substitutedNumerator t s = Polynomial.C ((((σ⁻¹ : ℝ) : ℂ))⁻¹) :=
    (substitutedNumerator_eq_C_iff hp le_rfl ht hs _).mpr fun i => by
      rw [hrel₂ i, Complex.ofReal_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
  exact ⟨⟨s, t, σ, hs, ht, hre, hne, hσ_pos, hσ_lt1, hrel, hQ₁⟩,
    ⟨t, s, σ⁻¹, ht, hs, fun i => (hre i).symm, hne.symm, one_lt_inv₀ hσ_pos |>.mpr hσ_lt1,
      hrel₂, hQ₂⟩⟩

end Mathoverflow178616

end
