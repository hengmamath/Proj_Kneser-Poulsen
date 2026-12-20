module

public import KneserPoulsen.LocalArea

/-!
§3.2–4. Linearity of geometric jets in the height

A pointwise frame is fixed while changing the height. No derivative
of the frame is needed.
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

section

variable {F G : E → ℝ} (hf : SmoothOne F) (hg : SmoothOne G) (hθ : θ ≠ 0)
include hf hg hθ

theorem gradient_line (t : ℝ) :
    gradient (F + t • G) θ = gradient F θ + t • gradient G θ := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_add, map_smul, toDual_gradient, toDual_gradient]
  exact ((hf.diff hθ).hasFDerivAt.add ((hg.diff hθ).hasFDerivAt.const_smul t)).fderiv

theorem hessian_line (t : ℝ) :
    fderiv ℝ (gradient (F + t • G)) θ =
      fderiv ℝ (gradient F) θ + t • fderiv ℝ (gradient G) θ := by
  have he : gradient (F + t • G) =ᶠ[𝓝 θ] gradient F + t • gradient G :=
    (eventually_ne_nhds hθ).mono fun _ h => gradient_line hf hg h t
  rw [he.fderiv_eq]
  exact ((hf.diff_gradient hθ).hasFDerivAt.add
    ((hg.diff_gradient hθ).hasFDerivAt.const_smul t)).fderiv

theorem liftTime_line (u : E → ℝ) (t : ℝ) :
    liftTime u (F + t • G) θ = liftTime u F θ + t * liftTime u G θ := by
  rw [liftTime, gradient_line hf hg hθ, inner_add_right, real_inner_smul_right,
    liftTime, liftTime]
  ring

theorem W_line (hu : StrictSupport u) (t : ℝ) (v w : E) :
    W u (F + t • G) θ v w = W u F θ v w + t * W u G θ v w := by
  rw [hu.W_formula hθ (hf.add (hg.smul t)), hu.W_formula hθ hf, hu.W_formula hθ hg,
    hessian_line hf hg hθ, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    liftTime_line hf hg hθ]
  ring

end

namespace Frame

open Flat Garding Matrix

variable {u F G : Space (n+1) → ℝ} {θ : Space (n+1)} (D : Frame u θ)
    (hf : SmoothOne F) (hg : SmoothOne G) (hθ : θ ≠ 0)
include hf hg hθ

theorem first_line (t : ℝ) : D.first (F + t • G) = D.first F + t • D.first G := by
  rw [first, gradient_line hf hg hθ, map_add, map_smul, map_add, map_smul]
  rfl

theorem jet_line (hu : StrictSupport u) (t : ℝ) :
    D.jet (F + t • G) = D.jet F + t • D.jet G := by
  have h := hf.add (hg.smul t)
  refine Prod.ext (D.first_line hf hg hθ t) (Subtype.ext ?_)
  have he : D.heightForm (F + t • G) = D.heightForm F + t • D.heightForm G := by
    ext i j
    exact W_line hf hg hθ hu t _ _
  simp only [jet, Prod.snd_add, Prod.smul_snd, AddSubgroupClass.coe_sub,
    Submodule.coe_smul_of_tower, Submodule.coe_add, symmetrize_eq (D.heightForm_symm hu hθ h),
    symmetrize_eq (D.heightForm_symm hu hθ hf), symmetrize_eq (D.heightForm_symm hu hθ hg),
    D.first_line hf hg hθ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul,
    mul_smul, smul_sub]
  rw [he]
  abel

end Frame
end StrictSupport
end KneserPoulsen
