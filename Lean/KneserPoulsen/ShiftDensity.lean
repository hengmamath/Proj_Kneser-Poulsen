module

public import KneserPoulsen.HeightValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §7.2. Comparing masses along a single shift

The smooth formula is used only on approximating heights. The weighted
numerator includes all positive factors independent of the shift.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace KneserPoulsen

variable {n : ℕ}

/-- Smooth data for the formula for z times the density.
The denominator grows by at most L times the shift. -/
structure ShiftDensity (A : Set C(Sphere n, ℝ)) (mass : C(Sphere n, ℝ) → ℝ)
    (z : C(Sphere n, ℝ)) where
  S : Set C(Sphere n, ℝ)
  m : Measure (Sphere n)
  numerator : C(Sphere n, ℝ) → Sphere n → ℝ
  d : C(Sphere n, ℝ) → Sphere n → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  d_ge : ∀ s ∈ S, ∀ r : ℝ, 0 ≤ r → ∀ θ, 1 ≤ d (s + r • z) θ
  d_le : ∀ s ∈ S, ∀ r t : ℝ, 0 ≤ r → r ≤ t → ∀ θ,
    d (s + t • z) θ ≤ d (s + r • z) θ + (t - r) * L
  positive : ∀ s ∈ S, ∀ r : ℝ, 0 ≤ r → ∀ θ, 0 ≤ numerator (s + r • z) θ
  monotone : ∀ s ∈ S, ∀ r t : ℝ, 0 ≤ r → r ≤ t → ∀ θ,
    numerator (s + r • z) θ ≤ numerator (s + t • z) θ
  formula : ∀ s ∈ S, ∀ r : ℝ, 0 ≤ r →
    let v := s + r • z
    Integrable (fun θ => numerator v θ / (d v θ) ^ (2 * n + 1)) m ∧
    mass v = ∫ θ, numerator v θ / (d v θ) ^ (2 * n + 1) ∂m
  approximate : ∀ s ∈ A, ∃ u : ℕ → C(Sphere n, ℝ), (∀ k, u k ∈ S) ∧
    ∀ r : ℝ, 0 ≤ r → Tendsto (fun k => mass (u k + r • z)) atTop (𝓝 (mass (s + r • z)))

theorem ratio_le_shift {a b x y C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 0 < x) (hy : 0 < y) (h : y ≤ C * x) (p : ℕ) :
    a / x ^ p ≤ C ^ p * (b / y ^ p) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hx _) (pow_pos hy _)]
  calc
    _ ≤ b * (C * x) ^ p := mul_le_mul hab (pow_le_pow_left₀ hy.le h _) (pow_nonneg hy.le _) (ha.trans hab)
    _ = _ := by rw [mul_pow, ← mul_assoc, mul_comm b]

namespace ShiftDensity

variable {A : Set C(Sphere n, ℝ)} {mass : C(Sphere n, ℝ) → ℝ} {z s : C(Sphere n, ℝ)}
  (P : ShiftDensity A mass z) {r t : ℝ}

theorem smooth_bound (hs : s ∈ P.S) (hr : 0 ≤ r) (hrt : r ≤ t) :
    mass (s + r • z) ≤ (1 + t * P.L) ^ (2 * n + 1) * mass (s + t • z) := by
  have ht := hr.trans hrt
  obtain ⟨hir, her⟩ := P.formula s hs r hr
  obtain ⟨hit, het⟩ := P.formula s hs t ht
  rw [her, het, ← integral_const_mul]
  apply integral_mono hir (hit.const_mul _)
  intro θ
  have hx := P.d_ge s hs r hr θ
  refine ratio_le_shift (P.positive _ hs _ hr θ) (P.monotone _ hs _ _ hr hrt θ)
    (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one (P.d_ge _ hs _ ht θ)) ?_ _
  have he := mul_le_mul_of_nonneg_left hx (mul_nonneg ht P.nonneg)
  linarith [P.d_le _ hs _ _ hr hrt θ, mul_nonneg hr P.nonneg]

theorem bound (hs : s ∈ A) (hr : 0 ≤ r) (hrt : r ≤ t) :
    mass (s + r • z) ≤ (1 + t * P.L) ^ (2 * n + 1) * mass (s + t • z) := by
  obtain ⟨u, hu, hlim⟩ := P.approximate _ hs
  exact le_of_tendsto_of_tendsto (hlim _ hr) ((hlim _ (hr.trans hrt)).const_mul _)
    (Eventually.of_forall (fun k => P.smooth_bound (hu k) hr hrt))

end ShiftDensity
end KneserPoulsen
