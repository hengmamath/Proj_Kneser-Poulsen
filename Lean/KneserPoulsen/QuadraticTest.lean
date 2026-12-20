module

public import KneserPoulsen.ProxDerivative

/-!
Ambient quadratic test functions with a prescribed symmetric Hessian.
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

variable {H F : E → ℝ} {x θ : E}

variable [FiniteDimensional ℝ E] {K δ : ℝ}

variable {Z : E →L[ℝ] E}

def quadraticTest (x : E) (h : ℝ) (q : E) (Z : E →L[ℝ] E) (z : E) :=
  h + ⟪q,z-x⟫ + ⟪Z (z-x),z-x⟫ / 2

omit [FiniteDimensional ℝ E] in
theorem quadraticTest_smooth (x : E) (h : ℝ) (q : E) (Z : E →L[ℝ] E) :
    ContDiff ℝ ∞ (quadraticTest x h q Z) := by
  have h₁ : ContDiff ℝ ∞ (fun z : E => z-x) := contDiff_id.sub contDiff_const
  exact (contDiff_const.add ((innerSL ℝ q).contDiff.comp h₁)).add
    (((Z.contDiff.comp h₁).inner ℝ h₁).div_const _)

omit [FiniteDimensional ℝ E] in
theorem quadraticTest_at (x : E) (h : ℝ) (q : E) (Z : E →L[ℝ] E) :
    quadraticTest x h q Z x = h := by simp [quadraticTest]

theorem gradient_quadraticTest (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (x : E) (h : ℝ) (q z : E) :
    gradient (quadraticTest x h q Z) z = q + Z (z-x) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const x
  have h₁ := ((innerSL ℝ q).hasFDerivAt.comp z hd).const_add h
  have h₂ := (((Z.hasFDerivAt.comp z hd).inner ℝ hd).mul_const (2:ℝ)⁻¹)
  have he := h₁.add h₂
  have heq : quadraticTest x h q Z =
      (fun z => h + ⟪q,z-x⟫) + (fun z => ⟪Z (z-x),z-x⟫ * (2:ℝ)⁻¹) := by
    funext y
    simp [quadraticTest, div_eq_mul_inv]
  rw [heq]
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,inner_add_left]
  have hv := DFunLike.congr_fun he.fderiv v
  simp only [Function.comp_def,id_eq,innerSL_apply_apply] at hv
  rw [hv]
  change ⟪q,v⟫ + (2:ℝ)⁻¹ * (⟪Z (z-x),v⟫ + ⟪Z v,z-x⟫) = _
  rw [hz v (z-x)]
  ring

theorem hessian_quadraticTest (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (x : E) (h : ℝ) (q z : E) :
    fderiv ℝ (gradient (quadraticTest x h q Z)) z = Z := by
  rw [show gradient (quadraticTest x h q Z) = _ from funext (gradient_quadraticTest hz x h q)]
  exact ((Z.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x)).const_add q).fderiv

end Radial
end KneserPoulsen
