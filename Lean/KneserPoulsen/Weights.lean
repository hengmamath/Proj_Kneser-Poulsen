module

public import KneserPoulsen.Hyperbolic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# §9.3. The two different weights

These estimates are pointwise. The positive term in Y times d_a is needed
before integrating against the positive trace measure. No bound on a or
the ratio of the two heights is assumed.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace

namespace KneserPoulsen.Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ a s Y d : ℝ} {v Q : E}

theorem height_bound (hv : ‖v‖ ≤ Real.sinh ρ) (hq : ‖Q‖ ^ 2 = 1 + a ^ 2)
    (hY : 0 ≤ Y) (he : κ v * a - ⟪v, Q⟫ = s + Y) :
    |a| ≤ Real.exp ρ * (|s| + Y + Real.sinh ρ) := by
  have hQ : ‖Q‖ ≤ |a| + 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs a, abs_nonneg a]
  have hin : |⟪v, Q⟫| ≤ ‖v‖ * (|a| + 1) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
  have hκ : ‖v‖ ≤ κ v :=
    le_of_sq_le_sq (by linarith [κ_sq v]) (κ_pos v).le
  have hinv : 1 ≤ Real.exp ρ * (κ v - ‖v‖) := by
    calc
      1 = (κ v + ‖v‖) * (κ v - ‖v‖) := by nlinarith [κ_sq v]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((add_le_add (κ_le_cosh hv) hv).trans_eq (Real.cosh_add_sinh _)) (sub_nonneg.mpr hκ)
  have hleft : (κ v - ‖v‖) * |a| ≤ |s| + Y + Real.sinh ρ := by
    have h := abs_add_le (s + Y) ⟪v, Q⟫
    rw [← sub_eq_iff_eq_add.mp he, abs_mul, abs_of_pos (κ_pos v)] at h
    have hs := abs_add_le s Y
    rw [abs_of_nonneg hY] at hs
    linarith
  calc
    _ ≤ (Real.exp ρ * (κ v - ‖v‖)) * |a| := le_mul_of_one_le_left (abs_nonneg _) hinv
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hleft (Real.exp_pos _).le

theorem joint_height_bound (hv : ‖v‖ ≤ Real.sinh ρ) (hq : ‖Q‖ ^ 2 = 1 + a ^ 2)
    (hY : 0 ≤ Y) (he : κ v * a - ⟪v, Q⟫ = s + Y) (hd : |a| ≤ d) :
    1 + a ^ 2 ≤ (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2) * (1 + s ^ 2) +
      2 * Real.exp ρ * (Y * d) := by
  have hs : (|s| + Real.sinh ρ) ^ 2 ≤ Real.cosh ρ ^ 2 * (1 + s ^ 2) := by
    rw [Real.cosh_sq, ← sq_abs s]
    nlinarith [sq_nonneg (1 - |s| * Real.sinh ρ)]
  have he' := mul_le_mul_of_nonneg_left (height_bound hv hq hY he)
    (show 0 ≤ 2 * |a| by positivity)
  have hy' := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2 * Real.exp ρ * Y by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.exp ρ))
  have haux := sq_nonneg (|a| - Real.exp ρ * (|s| + Real.sinh ρ))
  rw [two_mul ρ, Real.exp_add]
  linarith [sq_abs a, sq_nonneg s]

omit [InnerProductSpace ℝ E] in
theorem mixed_coefficient {α β δ : ℝ} (hv : ‖v‖ ≤ Real.sinh ρ) (hδ : 0 ≤ δ)
    (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ)) :
    δ * (2 * Real.exp ρ) ≤ 2 * (β - α) / κ v := by
  apply (le_div_iff₀ (κ_pos v)).mpr
  have h := (le_div_iff₀ (mul_pos (Real.exp_pos _) (Real.cosh_pos _))).mp hallow
  have hk := mul_le_mul_of_nonneg_left (κ_le_cosh hv) (mul_nonneg hδ (Real.exp_pos ρ).le)
  linarith

/-- Use the positive mixed term *before* applying the integral weight bound. -/
theorem joint_absorption {α β δ w : ℝ} (hv : ‖v‖ ≤ Real.sinh ρ)
    (hq : ‖Q‖ ^ 2 = 1 + a ^ 2) (hY : 0 ≤ Y) (he : κ v * a - ⟪v, Q⟫ = s + Y)
    (hd : |a| ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1) (hδ : 0 ≤ δ)
    (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ)) :
    -(δ * (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2)) * (w * (1 + s ^ 2)) ≤
      2 * (β - α) / κ v * (Y * d) - δ * w * (1 + a ^ 2) := by
  have hj := mul_le_mul_of_nonneg_left (joint_height_bound hv hq hY he hd) (mul_nonneg hδ hw)
  have hm : δ * w * (2 * Real.exp ρ) ≤ 2 * (β - α) / κ v :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ hw') (by positivity)).trans
      (mixed_coefficient hv hδ hallow)
  have hm' := mul_le_mul_of_nonneg_right hm (mul_nonneg hY ((abs_nonneg a).trans hd))
  linarith

end KneserPoulsen.Hyperbolic
