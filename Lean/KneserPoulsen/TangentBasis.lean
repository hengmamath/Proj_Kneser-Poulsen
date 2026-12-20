module

public import KneserPoulsen.AmbientHessian

/-!
§3.1. Tangent basis and the first and second derivatives of heights

We project the spatial frame vectors onto the round tangent plane
and multiply by r. Their images under db form a g-orthonormal basis.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

def v (i : Fin n) := r u θ • (D.q i.succ - ⟪θ, D.q i.succ⟫ • θ)

theorem tangent (hh : ‖θ‖ = 1) (i : Fin n) : ⟪θ, D.v i⟫ = 0 := by
  simp [v, real_inner_smul_right, inner_sub_right, hh]

variable (hu : StrictSupport u) (hθ : θ ≠ 0)

include hu hθ

theorem r_q (i : Fin n) : fderiv ℝ (r u) θ (D.q i.succ) = 0 := by
  rw [hu.r_derivative hθ, D.q_tangent hu hθ, D.t_eq hu hθ, inner_gradient_left, sub_self,
    zero_div]

theorem db (i : Fin n) : fderiv ℝ (b u) θ (D.v i) = D.q i.succ := by
  rw [v, map_smul, map_sub, map_smul, hu.b_radial hθ, smul_zero, sub_zero, hu.b_scaled hθ,
    D.r_q hu hθ, zero_smul, sub_zero]

theorem db_time (i : Fin n) :
    fderiv ℝ (fun x => u x / r u x) θ (D.v i) = D.t i.succ := by
  rw [hu.b_time_derivative hθ, D.db hu hθ, D.t_eq hu hθ]

theorem orthonormal (i j : Fin n) : g u θ (D.v i) (D.v j) = if i = j then 1 else 0 := by
  rw [g, D.db hu hθ, D.db hu hθ, D.db_time hu hθ, D.db_time hu hθ, D.metric]
  simp only [Fin.succ_inj]

theorem first_succ {F : Space (n+1) → ℝ} (hf : SmoothOne F) (i : Fin n) :
    D.first F i.succ = fderiv ℝ (fun x => F x / r u x) θ (D.v i) := by
  rw [hu.height_derivative hθ hf, D.db hu hθ, inner_gradient_left, D.first_apply]

theorem first_length {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    ‖D.first F‖ ^ 2 = (F θ / r u θ) ^ 2 +
      ∑ i : Fin n, (fderiv ℝ (fun x => F x / r u x) θ (D.v i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, D.first_zero hu hθ hf]
  simp only [Real.norm_eq_abs, sq_abs, D.first_succ hu hθ hf]

omit hu in
theorem hessian_pair {F : Space (n+1) → ℝ} (hf : SmoothOne F) (i j : Fin n) :
    ⟪fderiv ℝ (gradient F) θ (D.v i), D.v j⟫ =
      r u θ ^ 2 * ⟪fderiv ℝ (gradient F) θ (D.q i.succ), D.q j.succ⟫ := by
  rw [v, v, map_smul, map_sub, map_smul, hf.radial_zero hθ, smul_zero, sub_zero,
    real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm θ (fderiv ℝ (gradient F) θ (D.q i.succ)), hf.tangent hθ]
  ring

theorem II_pair (i j : Fin n) :
    II u θ (D.v i) (D.v j) = r u θ / Real.sqrt (R u θ) *
      ⟪fderiv ℝ (gradient u) θ (D.q i.succ), D.q j.succ⟫ := by
  have hr := hu.r_pos hθ
  have hR := hu.sqrtR_pos hθ
  rw [hu.II_formula hθ, D.hessian_pair hθ hu.smoothOne]
  field_simp

theorem W_pair {F : Space (n+1) → ℝ} (hf : SmoothOne F) (i j : Fin n) :
    W u F θ (D.v i) (D.v j) = r u θ *
      (⟪fderiv ℝ (gradient F) θ (D.q i.succ), D.q j.succ⟫ + liftTime u F θ *
        ⟪fderiv ℝ (gradient u) θ (D.q i.succ), D.q j.succ⟫) := by
  have hr := hu.r_pos hθ
  rw [hu.W_formula hθ hf, D.hessian_pair hθ hf, D.hessian_pair hθ hu.smoothOne]
  field_simp

end Frame
end StrictSupport
end KneserPoulsen
