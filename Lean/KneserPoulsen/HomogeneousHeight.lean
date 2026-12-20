module

public import KneserPoulsen.NormalFrame

/-!
§3.1. Heights in degree-one coordinates

We use the extension of r s, of degree one. Its Euclidean Hessian has
zero radial row and column. Ambient heights give κ(w) u − w · θ.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

structure SmoothOne (F : E → ℝ) : Prop where
  homogeneous : DegreeOne F
  smooth : ∀ θ, θ ≠ 0 → ContDiffAt ℝ ∞ F θ

namespace SmoothOne

variable {F G : E → ℝ} (h : SmoothOne F) {θ : E}

include h

theorem diff (hθ : θ ≠ 0) : DifferentiableAt ℝ F θ :=
  (h.smooth _ hθ).differentiableAt (by simp)

theorem add (hg : SmoothOne G) : SmoothOne (F + G) := by
  refine ⟨?_, fun x hx => (h.smooth x hx).add (hg.smooth x hx)⟩
  intro t ht x
  rw [Pi.add_apply, h.homogeneous _ ht, hg.homogeneous _ ht, Pi.add_apply, smul_add]

theorem smul (a : ℝ) : SmoothOne (a • F) := by
  refine ⟨?_, fun x hx => contDiffAt_const.smul (h.smooth x hx)⟩
  intro t ht x
  rw [Pi.smul_apply, h.homogeneous _ ht, Pi.smul_apply, smul_comm]

variable [FiniteDimensional ℝ E]

theorem contact (hθ : θ ≠ 0) : ⟪gradient F θ, θ⟫ = F θ := by
  rw [inner_gradient_left, h.homogeneous.euler (h.diff hθ)]

theorem smooth_gradient (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (gradient F) θ := by
  let T : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  exact T.contDiff.contDiffAt.comp θ ((h.smooth _ hθ).fderiv_right (by simp))

theorem diff_gradient (hθ : θ ≠ 0) : DifferentiableAt ℝ (gradient F) θ :=
  (h.smooth_gradient hθ).differentiableAt (by simp)

theorem gradient_zero : DegreeZero (gradient F) := by
  intro t ht x
  by_cases hx : x = 0
  · simp [hx]
  apply (toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient]
  exact h.homogeneous.differential ht (h.diff hx) (h.diff (smul_ne_zero ht.ne' hx))

theorem derivative_contact (hθ : θ ≠ 0) (v w : E) :
    ⟪fderiv ℝ (gradient F) θ v, w⟫ = fderiv ℝ (fderiv ℝ F) θ v w := by
  let T : E →L[ℝ] StrongDual ℝ E := innerSL ℝ (E := E)
  have hd := T.hasFDerivAt.comp θ (h.diff_gradient hθ).hasFDerivAt
  have he : T ∘ gradient F = fderiv ℝ F := funext fun _ => toDual_gradient
  rw [he] at hd
  rw [hd.fderiv]
  rfl

theorem symmetric (hθ : θ ≠ 0) (v w : E) :
    ⟪fderiv ℝ (gradient F) θ v, w⟫ = ⟪fderiv ℝ (gradient F) θ w, v⟫ := by
  rw [h.derivative_contact hθ, h.derivative_contact hθ]
  exact (h.smooth _ hθ).isSymmSndFDerivAt (by simp) v w

theorem radial_zero (hθ : θ ≠ 0) : fderiv ℝ (gradient F) θ θ = 0 :=
  h.gradient_zero.euler (h.diff_gradient hθ)

theorem tangent (hθ : θ ≠ 0) (v : E) : ⟪θ, fderiv ℝ (gradient F) θ v⟫ = 0 := by
  rw [real_inner_comm, h.symmetric hθ, h.radial_zero hθ, inner_zero_left]

end SmoothOne
end Radial

namespace StrictSupport

open Hyperbolic Radial

variable {u : E → ℝ} (hu : StrictSupport u) {θ : E}

def ambient (u : E → ℝ) (w θ : E) := κ w * u θ - ⟪w, θ⟫

include hu

theorem smoothOne : SmoothOne u := ⟨hu.homogeneous, hu.smooth⟩

theorem ambient_smooth (w : E) : SmoothOne (ambient u w) := by
  refine ⟨?_, fun x hx => (contDiffAt_const.mul (hu.smooth x hx)).sub
    (innerSL ℝ w).contDiff.contDiffAt⟩
  intro t ht x
  rw [ambient, hu.homogeneous t ht, real_inner_smul_right, ambient, smul_eq_mul, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

theorem ambient_eq (hθ : θ ≠ 0) (w : E) : ambient u w θ = r u θ * z u w θ := by
  rw [z, mul_div_cancel₀ _ (hu.r_pos hθ).ne']
  rfl

theorem ambient_gradient (hθ : θ ≠ 0) (w : E) :
    gradient (ambient u w) θ = κ w • gradient u θ - w := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_sub, map_smul, toDual_gradient]
  exact (((hu.diff hθ).hasFDerivAt.const_mul (κ w)).sub (innerSL ℝ w).hasFDerivAt).fderiv

theorem ambient_hessian (hθ : θ ≠ 0) (w : E) :
    fderiv ℝ (gradient (ambient u w)) θ = κ w • fderiv ℝ (gradient u) θ := by
  have he : gradient (ambient u w) =ᶠ[𝓝 θ] fun y => κ w • gradient u y - w :=
    (eventually_ne_nhds hθ).mono fun _ h => hu.ambient_gradient h w
  rw [he.fderiv_eq]
  exact (((hu.diff_gradient hθ).hasFDerivAt.const_smul _).sub_const w).fderiv

end StrictSupport
end KneserPoulsen
