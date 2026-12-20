module

public import KneserPoulsen.BoostedTrace

/-!
A second derivative along a curve through the origin, with the sign convention for the negative cost.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


namespace SecondAtZero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {g g' : ℝ → E} {v w : E}

theorem congr {f h : ℝ → ℝ} {a : ℝ} (hf : SecondAtZero f a) (he : h =ᶠ[𝓝 0] f) :
    SecondAtZero h a := by
  obtain ⟨d,hd,h'⟩ := hf
  refine ⟨d,?_,h'⟩
  filter_upwards [hd,he.eventuallyEq_nhds] with t ht he' using ht.congr_of_eventuallyEq he'

theorem curve (hf : ContDiffAt ℝ 2 F 0) (h₀ : g 0 = 0)
    (hg : ∀ t, HasDerivAt g (g' t) t) (h₁ : g' 0 = v) (hg' : HasDerivAt g' w 0) :
    SecondAtZero (fun t => -F (g t))
      (-(fderiv ℝ (fderiv ℝ F) 0 v v + fderiv ℝ F 0 w)) := by
  refine ⟨fun t => -(fderiv ℝ F (g t) (g' t)),?_,?_⟩
  · have ht := (hg 0).continuousAt.tendsto
    rw [h₀] at ht
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
    exact (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hg t))).neg
  · have h : ContDiffAt ℝ 1 (fderiv ℝ F) (g 0) := by
      rw [h₀]
      exact hf.fderiv_right (by norm_num)
    have hd := ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hg 0)).clm_apply hg'
    simp only [Function.comp_def,h₀,h₁] at hd
    exact hd.neg

theorem straight (hf : ContDiffAt ℝ 2 F 0) (v : E) :
    SecondAtZero (fun t : ℝ => -F (t • v)) (-(fderiv ℝ (fderiv ℝ F) 0 v v)) := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => x • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  simpa using curve hf (g' := fun _ => v) (zero_smul _ _) h rfl (hasDerivAt_const (0:ℝ) v)

theorem cosh_sinh (hf : ContDiffAt ℝ 2 F 0) (v w : E) :
    SecondAtZero (fun t : ℝ => -F ((Real.cosh t - 1) • w + Real.sinh t • v))
      (-(fderiv ℝ (fderiv ℝ F) 0 v v + fderiv ℝ F 0 w)) := by
  refine curve hf (g' := fun t => Real.sinh t • w + Real.cosh t • v)
    (by simp) (fun t => ?_) (by simp) ?_
  · exact (((Real.hasDerivAt_cosh t).sub_const 1).smul_const w).add
      ((Real.hasDerivAt_sinh t).smul_const v)
  · simpa using! ((Real.hasDerivAt_sinh 0).smul_const w).add
      ((Real.hasDerivAt_cosh 0).smul_const v)

end SecondAtZero
end KneserPoulsen
