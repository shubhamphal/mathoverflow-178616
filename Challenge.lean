module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open scoped BigOperators Polynomial Topology

namespace Mathoverflow178616

def realPartBlock (m i : ℕ) : ℕ :=
  if i < 2 * m then i / 2 else i - m

def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartBlock m i.val = realPartBlock m j.val) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    0 < (s i).im ∧ s j = star (s i))

noncomputable def inverseCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  s i * ∏ j ∈ Finset.univ.erase i, (s j ^ 2 - s i ^ 2)

noncomputable def pfCoefficient {p : ℕ} (s : Fin p → ℂ) (i : Fin p) : ℂ :=
  (inverseCoefficient s i)⁻¹

noncomputable def substitutedNumerator {p : ℕ} (s t : Fin p → ℂ) : ℂ[X] :=
  ∑ i : Fin p, Polynomial.C (pfCoefficient s i * t i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (t j ^ 2))

def mkPairs {m : ℕ} (a b : Fin m → ℝ) (i : Fin (2 * m)) : ℂ :=
  let l : Fin m := ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
  if i.val % 2 = 0 then ⟨a l, b l⟩ else ⟨a l, -b l⟩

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

theorem Admissible.sq_injective {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) :
    Function.Injective (fun i : Fin p => s i ^ 2) := by
  sorry

theorem Admissible.inverseCoefficient_ne_zero {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s i ≠ 0 := by
  sorry

theorem Admissible.inverseCoefficient_conjIdx {p m : ℕ} (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (i : Fin p) :
    inverseCoefficient s (conjIdx m hm i) = star (inverseCoefficient s i) := by
  sorry

theorem partial_fraction_identity {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p) {s : Fin p → ℂ}
    (hs : Admissible m s) (x : ℂ) (hx : ∀ i, x + s i ^ 2 ≠ 0) :
    (∏ i : Fin p, (x + s i ^ 2))⁻¹ = ∑ i : Fin p, pfCoefficient s i * s i / (x + s i ^ 2) := by
  sorry

theorem substitutedNumerator_eq_C_iff {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t) (c : ℂ) :
    substitutedNumerator s t = Polynomial.C c ↔
      ∀ i : Fin p, c * inverseCoefficient s i = inverseCoefficient t i := by
  sorry

theorem exists_complex_ratio_iff_exists_real_ratio {p m : ℕ} (hp : 0 < p) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t) :
    (∃ c : ℂ, substitutedNumerator s t = Polynomial.C c) ↔
      ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i : Fin p, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  sorry

theorem ratio_pos_of_two_mul_lt {p m : ℕ} (hm : 2 * m < p) {s t : Fin p → ℂ}
    (hs : Admissible m s) (ht : Admissible m t) (hre : ∀ i, (s i).re = (t i).re) {σ : ℝ}
    (hrel : ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) :
    0 < σ := by
  sorry

theorem projective_injective_of_le_one {p m : ℕ} (hm_le : m ≤ 1) (hm : 2 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re) (hne : s ≠ t) :
    ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  sorry

theorem projective_injective_of_four_mul_lt {p m : ℕ} (hp : 4 * m < p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re) (hne : s ≠ t) :
    ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  sorry

theorem injective_of_four_mul_le {p m : ℕ} (hp : 4 * m ≤ p)
    {s t : Fin p → ℂ} (hs : Admissible m s) (ht : Admissible m t)
    (hre : ∀ i, (s i).re = (t i).re)
    (hrel : ∀ i, inverseCoefficient s i = inverseCoefficient t i) :
    s = t := by
  sorry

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
  sorry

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
  sorry

theorem not_mathoverflow_178616 :
    ¬ (∀ p m : ℕ, 0 < p → 2 * m ≤ p →
      ∀ s t : Fin p → ℂ, Admissible m s → Admissible m t →
      (∀ i, (s i).re = (t i).re) → s ≠ t →
      ¬ ∃ σ : ℝ, σ ≠ 0 ∧ ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i) := by
  sorry

theorem full_ratio_spectrum_six_three {σ : ℝ} (hσ_pos : 0 < σ) (hσ_ne : σ ≠ 1) :
    ∃ s t : Fin 6 → ℂ,
      Admissible 3 s ∧ Admissible 3 t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        ∀ i, inverseCoefficient s i = (σ : ℂ) * inverseCoefficient t i := by
  sorry

theorem full_constant_numerator_spectrum_six_three {c : ℝ} (hc_pos : 0 < c) (hc_ne : c ≠ 1) :
    ∃ s t : Fin 6 → ℂ,
      Admissible 3 s ∧ Admissible 3 t ∧ (∀ i, (s i).re = (t i).re) ∧ s ≠ t ∧
        substitutedNumerator s t = Polynomial.C (c : ℂ) := by
  sorry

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
  sorry

end Mathoverflow178616

end
