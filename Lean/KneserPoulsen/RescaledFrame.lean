module

public import KneserPoulsen.GradientLimit

/-!
§10.3. Round Gram matrix of the rescaled tangent vectors
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

def roundVector (i : Fin n) := D.q i.succ - ⟪θ,D.q i.succ⟫ • θ

theorem roundVector_tangent (hθ : ‖θ‖ = 1) (i : Fin n) : ⟪θ,D.roundVector i⟫ = 0 := by
  simp [roundVector, inner_sub_right, real_inner_smul_right, hθ]

variable (hu : StrictSupport u) (hθ : ‖θ‖ = 1)
include hu hθ

theorem roundVector_inner (i j : Fin n) :
    ⟪D.roundVector i,D.roundVector j⟫ = (if i = j then 1 else 0) +
      (r u θ * D.t i.succ) * (r u θ * D.t j.succ) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hm := D.metric i.succ j.succ
  simp only [Fin.succ_inj] at hm
  have hr := hu.r_sq hn
  rw [hθ,one_pow] at hr
  rw [roundVector, roundVector, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hθ, real_inner_comm θ (D.q i.succ),
    D.q_tangent hu hn, D.q_tangent hu hn]
  linear_combination hm - D.t i.succ * D.t j.succ * hr

theorem second_rescaled (i j : Fin n) :
    D.second i j = r u θ / Real.sqrt (R u θ) *
      ⟪fderiv ℝ (gradient u) θ (D.roundVector i), D.roundVector j⟫ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hr := hu.r_pos hn
  have hR := hu.sqrtR_pos hn
  rw [second, Matrix.of_apply, hu.II_formula hn, v, v, map_smul,
    real_inner_smul_left, real_inner_smul_right, roundVector, roundVector]
  field_simp

end Frame
end StrictSupport
end KneserPoulsen
