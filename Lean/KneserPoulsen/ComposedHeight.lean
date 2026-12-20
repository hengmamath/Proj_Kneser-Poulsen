module

public import KneserPoulsen.ConstantHeight
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
§10.3. Composition of a smooth height with a real function

The homogeneous representative of φ(F/r) is r φ(F/r).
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

def composeHeight (u F : E → ℝ) (φ : ℝ → ℝ) (x : E) : ℝ := r u x * φ (F x / r u x)

variable {F : E → ℝ} {φ : ℝ → ℝ} (hu : StrictSupport u) (hf : SmoothOne F)
    (hφ : ContDiff ℝ ∞ φ)
include hu hf

theorem quotient_diff (hθ : θ ≠ 0) :
    DifferentiableAt ℝ (fun x => F x / r u x) θ :=
  ((hf.smooth _ hθ).div (hu.r_smooth hθ) (hu.r_pos hθ).ne').differentiableAt (by simp)

include hφ

theorem compose_smooth : SmoothOne (composeHeight u F φ) := by
  refine ⟨?_, ?_⟩
  · intro t ht x
    rw [composeHeight, hu.r_homogeneous _ ht, hf.homogeneous _ ht, composeHeight,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ht.ne', mul_assoc]
  · intro x hx
    exact (hu.r_smooth hx).mul (hφ.contDiffAt.comp x
      ((hf.smooth _ hx).div (hu.r_smooth hx) (hu.r_pos hx).ne'))

variable (hθ : θ ≠ 0)
include hθ

theorem compose_derivative (v : E) :
    fderiv ℝ (fun x => composeHeight u F φ x / r u x) θ v =
      deriv φ (F θ / r u θ) * fderiv ℝ (fun x => F x / r u x) θ v := by
  have he : (fun x => composeHeight u F φ x / r u x) =ᶠ[𝓝 θ] φ ∘ (fun x => F x / r u x) := by
    filter_upwards [eventually_ne_nhds hθ] with x hx
    exact mul_div_cancel_left₀ _ (hu.r_pos hx).ne'
  rw [he.fderiv_eq, (((hφ.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt θ
    (hu.quotient_diff hf hθ).hasFDerivAt).fderiv]
  rfl

theorem compose_gradient :
    gradient (composeHeight u F φ) θ = deriv φ (F θ / r u θ) • gradient F θ +
      (φ (F θ / r u θ) - F θ / r u θ * deriv φ (F θ / r u θ)) • gradient (r u) θ := by
  apply ext_inner_right ℝ
  intro v
  have h := (hu.r_one.diff hθ).hasFDerivAt.mul
    (((hφ.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt θ
      (hu.quotient_diff hf hθ).hasFDerivAt)
  have he : fderiv ℝ (composeHeight u F φ) θ = _ := h.fderiv
  rw [inner_gradient_left, he, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  have ha := congrArg (inner ℝ (gradient F θ)) (hu.b_scaled hθ v)
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, b, real_inner_smul_right,
    hf.contact hθ, ← hu.height_derivative hθ hf, inner_gradient_left] at ha
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  linear_combination deriv φ (F θ / r u θ) * ha

theorem compose_liftTime :
    liftTime u (composeHeight u F φ) θ = deriv φ (F θ / r u θ) * liftTime u F θ +
      (φ (F θ / r u θ) - F θ / r u θ * deriv φ (F θ / r u θ)) * liftTime u (r u) θ := by
  rw [liftTime, hu.compose_gradient hf hφ hθ, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, liftTime, liftTime]
  ring

end StrictSupport
end KneserPoulsen
