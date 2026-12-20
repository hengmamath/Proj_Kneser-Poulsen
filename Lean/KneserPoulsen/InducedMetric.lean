module

public import KneserPoulsen.PlaneDerivative

/-!
§3.1. The induced metric and immersion

The ambient calculations apply before imposing tangency. Restricting
both arguments to the round tangent space gives formula (g).
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

def g (u : E → ℝ) (θ v w : E) :=
  ⟪fderiv ℝ (b u) θ v, fderiv ℝ (b u) θ w⟫ -
    fderiv ℝ (fun x => u x / r u x) θ v * fderiv ℝ (fun x => u x / r u x) θ w

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem b_scaled (v : E) :
    r u θ • fderiv ℝ (b u) θ v = v - fderiv ℝ (r u) θ v • b u θ :=
  eq_sub_of_add_eq (hu.b_derivative hθ v)

theorem b_time_scaled (v : E) :
    r u θ * fderiv ℝ (fun x => u x / r u x) θ v =
      fderiv ℝ u θ v - fderiv ℝ (r u) θ v * (u θ / r u θ) := by
  rw [hu.b_time_derivative hθ, ← real_inner_smul_right, hu.b_scaled hθ, inner_sub_right,
    real_inner_smul_right, b, real_inner_smul_right, hu.contact hθ,
    inner_gradient_left, div_eq_inv_mul]

theorem r_derivative_pair (v : E) :
    ⟪b u θ, v⟫ = fderiv ℝ (r u) θ v + fderiv ℝ u θ v * (u θ / r u θ) := by
  rw [b, real_inner_smul_left, hu.r_derivative hθ]
  ring

theorem b_tangent (v : E) :
    ⟪b u θ, fderiv ℝ (b u) θ v⟫ =
      u θ / r u θ * fderiv ℝ (fun x => u x / r u x) θ v := by
  apply mul_left_cancel₀ (hu.r_pos hθ).ne'
  rw [← real_inner_smul_right, hu.b_scaled hθ, inner_sub_right, real_inner_smul_right,
    hu.r_derivative_pair hθ, mul_left_comm (r u θ), hu.b_time_scaled hθ]
  linear_combination -fderiv ℝ (r u) θ v * hu.b_unit hθ

theorem g_scaled (v w : E) :
    r u θ ^ 2 * g u θ v w = ⟪v,w⟫ - fderiv ℝ u θ v * fderiv ℝ u θ w -
      fderiv ℝ (r u) θ v * fderiv ℝ (r u) θ w := by
  rw [g, sq, mul_sub, mul_mul_mul_comm (r u θ) (r u θ) (fderiv _ _ _ v),
    hu.b_time_scaled hθ, hu.b_time_scaled hθ, mul_assoc, ← real_inner_smul_left,
    ← real_inner_smul_right, hu.b_scaled hθ, hu.b_scaled hθ]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (b u θ) v, hu.r_derivative_pair hθ, hu.r_derivative_pair hθ]
  linear_combination fderiv ℝ (r u) θ v * fderiv ℝ (r u) θ w * hu.b_unit hθ

omit hθ in
theorem metric_formula (hh : ‖θ‖ = 1) {v w : E} (hv : ⟪θ,v⟫ = 0) (hw : ⟪θ,w⟫ = 0) :
    g u θ v w = ⟪v,w⟫ / r u θ ^ 2 - fderiv ℝ u θ v * fderiv ℝ u θ w / r u θ ^ 4 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have hr := hu.r_pos hn
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [hu.g_scaled hn, hu.r_derivative hn, hu.r_derivative hn, hv, hw]
  have h := hu.r_sq hn
  rw [hh, one_pow] at h
  field_simp
  linear_combination -fderiv ℝ u θ v * fderiv ℝ u θ w * h

omit hθ in
theorem immersion (hh : ‖θ‖ = 1) {v : E} (hv : ⟪θ,v⟫ = 0) (he : fderiv ℝ (b u) θ v = 0) :
    v = 0 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have h := hu.b_derivative hn v
  rw [he, smul_zero, zero_add, b, smul_smul] at h
  rw [← h, real_inner_smul_right, real_inner_self_eq_norm_sq, hh, one_pow, mul_one] at hv
  rw [hv, zero_smul] at h
  exact h.symm

omit hθ in
theorem g_pos (hh : ‖θ‖ = 1) {v : E} (hv : ⟪θ,v⟫ = 0) (hne : v ≠ 0) : 0 < g u θ v v := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have h : fderiv ℝ (b u) θ v ≠ 0 := fun he => hne (hu.immersion hh hv he)
  have hi := (abs_real_inner_le_norm (gradient u θ) (fderiv ℝ (b u) θ v)).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) (hu.norm_contact hn))
  rw [g, hu.b_time_derivative hn, real_inner_self_eq_norm_sq]
  obtain ⟨ha, hb⟩ := _root_.abs_lt.mp hi
  nlinarith

end StrictSupport
end KneserPoulsen
