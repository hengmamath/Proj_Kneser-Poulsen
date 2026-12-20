module

public import KneserPoulsen.RankUpdate
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating homogeneous maps off the origin

The differential of a degree-one map is constant along positive rays.
Its value on the radial direction is the map itself.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

namespace Radial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

def DegreeOne (f : E → F) : Prop := ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t • f x

def DegreeZero (f : E → F) : Prop := ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = f x

theorem deriv_radial (x : E) : HasDerivAt (fun t : ℝ => t • x) x 1 := by
  simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const x

theorem DegreeOne.euler (hh : DegreeOne f) (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x x = f x := by
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 (deriv_radial x) (one_smul _ _).symm
  exact h.unique ((deriv_radial (f x)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht using hh t ht x))

theorem DegreeZero.euler (hh : DegreeZero f) (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x x = 0 := by
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 (deriv_radial x) (one_smul _ _).symm
  exact h.unique ((hasDerivAt_const (1:ℝ) (f x)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds zero_lt_one] with t ht using hh t ht x))

theorem DegreeOne.differential (hh : DegreeOne f) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f x) (hd' : DifferentiableAt ℝ f (t • x)) :
    fderiv ℝ f (t • x) = fderiv ℝ f x := by
  have h := hd'.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  have he : f ∘ (fun y : E => t • y) = t • f := funext fun y => hh t ht y
  rw [he] at h
  have h' := h.unique (hd.hasFDerivAt.const_smul t)
  ext v
  have hv := DFunLike.congr_fun h' v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hv
  exact smul_right_injective _ ht.ne' hv

theorem det_rescale [FiniteDimensional ℝ E] {f : E → E} {c : E → ℝ}
    (hf : DegreeOne f) (hc : DegreeZero c) (hd : DifferentiableAt ℝ f x)
    (hd' : DifferentiableAt ℝ c x) (hn : c x ≠ 0) :
    (fderiv ℝ (c • f) x).det = (c x)^Module.finrank ℝ E * (fderiv ℝ f x).det := by
  have he : fderiv ℝ (c • f) x = c x • (fderiv ℝ f x +
      ((c x)⁻¹ • fderiv ℝ c x).smulRight (fderiv ℝ f x x)) := by
    rw [(hd'.hasFDerivAt.smul hd.hasFDerivAt).fderiv, hf.euler hd]
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_add, smul_eq_mul, smul_smul, mul_inv_cancel_left₀ hn]
  rw [he, det_smul, det_add_image, smul_apply, hc.euler hd', smul_zero, add_zero, mul_one]

end Radial
end KneserPoulsen
