module

public import KneserPoulsen.ComposedHeight

/-!
§10.3. The second form of a composite height

Differentiating the homogeneous gradient separates the original form,
the metric and the square of the differential.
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

variable {F : E → ℝ} {φ : ℝ → ℝ} (hu : StrictSupport u) (hf : SmoothOne F)
    (hφ : ContDiff ℝ ∞ φ)
include hu hf

variable (hθ : θ ≠ 0)
include hθ

theorem quotient_pair (w : E) :
    ⟪gradient F θ - (F θ / r u θ) • gradient (r u) θ, w⟫ =
      r u θ * fderiv ℝ (fun x => F x / r u x) θ w := by
  rw [inner_sub_left, real_inner_smul_left, inner_gradient_left (f := r u),
    hu.height_derivative hθ hf, ← real_inner_smul_right, hu.b_scaled hθ, inner_sub_right,
    real_inner_smul_right, b, real_inner_smul_right, hf.contact hθ]
  ring

include hφ

theorem compose_hessian (v : E) :
    fderiv ℝ (gradient (composeHeight u F φ)) θ v =
      deriv φ (F θ / r u θ) • fderiv ℝ (gradient F) θ v +
      (φ (F θ / r u θ) - F θ / r u θ * deriv φ (F θ / r u θ)) •
        fderiv ℝ (gradient (r u)) θ v +
      (deriv (deriv φ) (F θ / r u θ) * fderiv ℝ (fun x => F x / r u x) θ v) •
        (gradient F θ - (F θ / r u θ) • gradient (r u) θ) := by
  let f := fun x => F x / r u x
  have he : gradient (composeHeight u F φ) =ᶠ[𝓝 θ]
      (deriv φ ∘ f) • gradient F + (φ ∘ f - f * (deriv φ ∘ f)) • gradient (r u) :=
    (eventually_ne_nhds hθ).mono fun _ hx => hu.compose_gradient hf hφ hx
  have hd : HasFDerivAt f (fderiv ℝ f θ) θ := (hu.quotient_diff hf hθ).hasFDerivAt
  have h := contDiff_infty_iff_deriv.mp hφ
  have h₁ := (h.1 _).hasDerivAt.comp_hasFDerivAt θ hd
  have h₂ := ((contDiff_infty_iff_deriv.mp h.2).1 _).hasDerivAt.comp_hasFDerivAt θ hd
  have hh := (h₂.smul (hf.diff_gradient hθ).hasFDerivAt).add
    ((h₁.sub (hd.mul h₂)).smul (hu.r_one.diff_gradient hθ).hasFDerivAt)
  rw [he.fderiv_eq, hh.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp_apply, Pi.sub_apply,
    Pi.mul_apply, f]
  module

theorem W_compose (v w : E) :
    W u (composeHeight u F φ) θ v w =
      deriv φ (F θ / r u θ) * W u F θ v w +
      (φ (F θ / r u θ) - F θ / r u θ * deriv φ (F θ / r u θ)) * g u θ v w +
      deriv (deriv φ) (F θ / r u θ) * fderiv ℝ (fun x => F x / r u x) θ v *
        fderiv ℝ (fun x => F x / r u x) θ w := by
  rw [hu.W_formula hθ (hu.compose_smooth hf hφ), hu.W_formula hθ hf, ← hu.W_r hθ,
    hu.W_formula hθ hu.r_one, hu.compose_hessian hf hφ hθ, hu.compose_liftTime hf hφ hθ,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hu.quotient_pair hf hθ]
  have hr := hu.r_pos hθ
  field_simp
  ring

end StrictSupport
end KneserPoulsen
