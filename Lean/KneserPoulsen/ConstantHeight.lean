module

public import KneserPoulsen.AmbientArea

/-!
§10.3. The homogeneous representative of the constant height

Its ambient lift is the original supporting plane. Its second form is
therefore exactly the induced metric.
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

variable (hu : StrictSupport u)
include hu

theorem r_one : SmoothOne (r u) := ⟨hu.r_homogeneous, fun _ hθ => hu.r_smooth hθ⟩

variable (hθ : θ ≠ 0)
include hθ

theorem gradient_r : gradient (r u) θ = b u θ - (u θ / r u θ) • gradient u θ := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_sub_left, real_inner_smul_left, hu.r_derivative_pair hθ, inner_gradient_left,
    inner_gradient_left]
  ring

theorem r_liftTime : liftTime u (r u) θ = u θ / r u θ := by
  have hr := hu.r_pos hθ
  rw [liftTime, hu.gradient_r hθ, inner_sub_right, b, real_inner_smul_right, hu.contact hθ,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_iff (hu.R_pos hθ).ne', R]
  field_simp

theorem r_liftSpace : liftSpace u (r u) θ = b u θ := by
  rw [liftSpace, hu.gradient_r hθ, hu.r_liftTime hθ, sub_add_cancel]

theorem W_r (v w : E) : W u (r u) θ v w = g u θ v w := by
  have hs : liftSpace u (r u) =ᶠ[𝓝 θ] b u :=
    (eventually_ne_nhds hθ).mono fun _ hx => hu.r_liftSpace hx
  have ht : liftTime u (r u) =ᶠ[𝓝 θ] fun x => u x / r u x :=
    (eventually_ne_nhds hθ).mono fun _ hx => hu.r_liftTime hx
  rw [W, hs.fderiv_eq, ht.fderiv_eq, g]

end StrictSupport
end KneserPoulsen
