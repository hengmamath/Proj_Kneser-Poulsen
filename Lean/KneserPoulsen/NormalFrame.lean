module

public import KneserPoulsen.InducedArea

/-!
§3.1. Euclidean coordinates on the orthogonal complement of the normal

We move each normal to rest. In these coordinates b is a Euclidean
unit vector. The inverse boost transports an orthonormal basis back.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Hyperbolic

def rest (v x : E) (t : ℝ) := boostLinear v x - t • v

def time (v x : E) (t : ℝ) := κ v * t - ⟪v, x⟫

theorem boostLinear_symmetric (v x y : E) : ⟪boostLinear v x, y⟫ = ⟪x, boostLinear v y⟫ := by
  rw [boostLinear_apply, boostLinear_apply, boost, boost, inner_add_left, real_inner_smul_left,
    inner_add_right, real_inner_smul_right, real_inner_comm v x]
  ring

theorem rest_inner (v x y : E) (s t : ℝ) :
    ⟪rest v x s, rest v y t⟫ = ⟪x,y⟫ - s*t + time v x s * time v y t := by
  have h := boostLinear_inner v x y
  rw [rest, rest, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm v,
    boostLinear_tangent, boostLinear_tangent, real_inner_self_eq_norm_sq,
    show ‖v‖ ^ 2 = κ v ^ 2 - 1 by linarith [κ_sq v], time, time]
  linear_combination h

theorem boostLinear_rest (v x : E) (t : ℝ) :
    boostLinear v (rest v x t) = x - time v x t • v := by
  rw [rest, map_sub, boostLinear_twice, map_smul, boostLinear_self, time, sub_smul, smul_smul,
    mul_comm t]
  abel

theorem inner_rest (v x : E) (t : ℝ) : ⟪v, rest v x t⟫ = t - κ v * time v x t := by
  rw [rest, inner_sub_right, boostLinear_tangent, real_inner_smul_right, real_inner_self_eq_norm_sq,
    time, show ‖v‖ ^ 2 = κ v ^ 2 - 1 by linarith [κ_sq v]]
  ring

end Hyperbolic

namespace StrictSupport

open Hyperbolic

variable [FiniteDimensional ℝ E] {u : E → ℝ} {θ : E}

def axis (u : E → ℝ) (θ : E) : E := rest (N u θ) (b u θ) (u θ / r u θ)

variable (hu : StrictSupport u)
include hu

theorem N_eq (hθ : θ ≠ 0) : N u θ = κ (N u θ) • gradient u θ :=
  timeAxis_eq (hu.norm_contact hθ)

theorem boostLinear_contact (hθ : θ ≠ 0) :
    boostLinear (N u θ) (gradient u θ) = N u θ :=
  boostLinear_point (hu.N_eq hθ)

theorem b_orthogonal (hθ : θ ≠ 0) : time (N u θ) (b u θ) (u θ / r u θ) = 0 := by
  have hi : ⟪N u θ, θ⟫ = κ (N u θ) * u θ := by
    have he := congrArg (fun x : E => ⟪x, θ⟫) (hu.N_eq hθ)
    rw [real_inner_smul_left, hu.contact hθ] at he
    exact he
  rw [time, b, real_inner_smul_right, hi]
  ring

theorem b_unit (hθ : θ ≠ 0) :
    ⟪b u θ, b u θ⟫ - (u θ / r u θ) * (u θ / r u θ) = 1 := by
  have hr := hu.r_pos hθ
  rw [b, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  linarith [hu.r_sq hθ]

theorem axis_unit (hθ : θ ≠ 0) : ‖axis u θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, axis, rest_inner, hu.b_unit hθ, hu.b_orthogonal hθ]
  ring

theorem axis_spatial (hθ : θ ≠ 0) : boostLinear (N u θ) (axis u θ) = b u θ := by
  rw [axis, boostLinear_rest, hu.b_orthogonal hθ, zero_smul, sub_zero]

theorem axis_time (hθ : θ ≠ 0) : ⟪N u θ, axis u θ⟫ = u θ / r u θ := by
  rw [axis, inner_rest, hu.b_orthogonal hθ, mul_zero, sub_zero]

theorem time_observer (hθ : θ ≠ 0) (w : E) : time (N u θ) w (κ w) = L u w θ := by
  rw [hu.L_eq w hθ, time, real_inner_comm, mul_comm]

end StrictSupport
end KneserPoulsen
