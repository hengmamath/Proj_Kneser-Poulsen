module

public import KneserPoulsen.AmbientLower

/-!
A uniform lower bound on the compact space of positions, unit vectors and bounded gradients.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {G : Space (n+1) → ℝ} (hu : StrictSupport u)
include hu

theorem continuous_lowerExpression (hG : SmoothOne G) (d B : ℝ) :
    Continuous (fun z : Sphere n × Sphere n × closedBall (0 : Space (n+1)) B =>
      lowerExpression u G d z.1.val z.2.1.val z.2.2.val) := by
  have h₁ (F : Space (n+1) → ℝ) (hf : SmoothOne F) :
      Continuous (fun x : Sphere n => gradient F x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.smooth_gradient (ne_zero_of_mem_unit_sphere x)).continuousAt.comp
        continuous_subtypeVal.continuousAt
  have h₂ (F : Space (n+1) → ℝ) (hf : SmoothOne F) :
      Continuous (fun x : Sphere n => fderiv ℝ (gradient F) x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((hf.smooth_gradient (ne_zero_of_mem_unit_sphere x)).fderiv_right (m := 1)
        (by simp)).continuousAt.comp continuous_subtypeVal.continuousAt
  have hR : Continuous (fun x : Sphere n => (R u x.val)⁻¹) :=
    (continuous_const.sub ((h₁ u hu.smoothOne).norm.pow 2)).inv₀
      (fun x => (hu.R_pos (ne_zero_of_mem_unit_sphere x)).ne')
  have hg := h₁ G hG
  have hg' := h₂ G hG
  have hu₁ := h₁ u hu.smoothOne
  have hu₂ := h₂ u hu.smoothOne
  let Y := Sphere n × Sphere n × closedBall (0 : Space (n+1)) B
  have hp : Continuous (fun z : Y => z.1) := continuous_fst
  have hx : Continuous (fun z : Y => z.1.val) := continuous_subtypeVal.comp hp
  have hv : Continuous (fun z : Y => z.2.1.val) := continuous_subtypeVal.comp continuous_snd.fst
  have hw : Continuous (fun z : Y => z.2.2.val) := continuous_subtypeVal.comp continuous_snd.snd
  have hi := hx.inner (𝕜 := ℝ) hv
  have hA := ((((continuous_const (y := d)).mul (((hg'.comp hp).clm_apply hv).inner (𝕜 := ℝ) hv)).neg.sub
    ((((hu₁.comp hp).inner (𝕜 := ℝ) (hw.add ((continuous_const (y := d)).smul (hg.comp hp)))).mul
      (hR.comp hp)).mul (((hu₂.comp hp).clm_apply hv).inner (𝕜 := ℝ) hv))).add
    (((continuous_const (y := (2:ℝ))).mul hi).mul (hw.inner (𝕜 := ℝ) hv))).add
      ((hw.inner (𝕜 := ℝ) hx).mul ((hv.norm.pow 2).sub (hi.pow 2)))
  simp only [Function.comp_def,Pi.add_def,Pi.sub_def,Pi.mul_def,Pi.neg_def] at hA
  simpa only [lowerExpression,div_eq_mul_inv] using! hA

theorem lowerExpression_bound (hG : SmoothOne G) (d B : ℝ) :
    ∃ L : ℝ, ∀ x v : Sphere n, ∀ w : Space (n+1), ‖w‖ ≤ B →
      -L ≤ lowerExpression u G d x.val v.val w := by
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hu.continuous_lowerExpression hG d B).continuousOn
  refine ⟨L,fun x v w hw => ?_⟩
  have hb : w ∈ closedBall (0 : Space (n+1)) B := by simpa using hw
  exact neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hL (x,v,⟨w,hb⟩) (mem_univ _))

end StrictSupport
end KneserPoulsen
