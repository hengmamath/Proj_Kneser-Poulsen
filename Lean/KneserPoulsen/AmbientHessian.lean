module

public import KneserPoulsen.HeightDifferential

/-!
§3.1. The tensor identity for ambient heights

All derivatives are taken before evaluating the ambient vector. This
also covers the sign of the normal component in the lift.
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

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem ambient_liftTime (w : E) :
    liftTime u (ambient u w) θ = L u w θ * κ (N u θ) - κ w := by
  have hR := hu.R_pos hθ
  rw [liftTime, hu.ambient_gradient hθ, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm, L, hu.κ_N hθ, div_eq_mul_inv _ (Real.sqrt _),
    mul_assoc, ← sq, inv_pow, Real.sq_sqrt hR.le]
  field_simp
  unfold R
  ring

theorem ambient_liftSpace (w : E) :
    liftSpace u (ambient u w) θ = L u w θ • N u θ - w := by
  rw [liftSpace, hu.ambient_gradient hθ, hu.ambient_liftTime hθ, sub_smul, mul_smul,
    ← hu.N_eq hθ]
  abel

theorem W_ambient (w v y : E) :
    W u (ambient u w) θ v y = L u w θ * II u θ v y := by
  rw [hu.W_formula hθ (hu.ambient_smooth _), hu.II_formula hθ, hu.ambient_hessian hθ,
    smul_apply, real_inner_smul_left, hu.ambient_liftTime hθ, hu.κ_N hθ]
  ring

theorem height_length_sq (F : E → ℝ) :
    ⟪liftSpace u F θ, liftSpace u F θ⟫ - liftTime u F θ ^ 2 =
      ‖gradient F θ‖ ^ 2 + ⟪N u θ, gradient F θ⟫ ^ 2 := by
  rw [hu.liftSpace_eq hθ, hu.liftTime_eq hθ, ← boostLinear_tangent, sq, boostLinear_inner,
    real_inner_self_eq_norm_sq]
  have hi := boostLinear_inner (N u θ) (gradient F θ) (gradient F θ)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  nlinarith

end StrictSupport
end KneserPoulsen
