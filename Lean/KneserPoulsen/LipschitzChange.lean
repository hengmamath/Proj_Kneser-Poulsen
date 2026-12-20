module

public import KneserPoulsen.SignedVariation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
Null images and change of variables for a Lipschitz homeomorphism in finite dimensions.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

namespace WeakJacobian

open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℝ≥0} {f g : E → E}

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

theorem null_image {s : Set E} (hf : LipschitzWith K f) (hs : m s = 0) :
    m (f '' s) = 0 := by
  let μ : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)
  have hm : μ s = 0 := Measure.absolutelyContinuous_isAddHaarMeasure μ m hs
  apply Measure.absolutelyContinuous_isAddHaarMeasure m μ
  apply nonpos_iff_eq_zero.mp
  refine (hf.hausdorffMeasure_image_le
    (show 0 ≤ (Module.finrank ℝ E : ℝ) by positivity) s).trans ?_
  rw [show Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) s = 0 from hm,mul_zero]

theorem full_image {s : Set E} (hf : LipschitzWith K f) (ho : Function.Surjective f)
    (hs : s ∈ ae m) : f '' s ∈ ae m := by
  rw [mem_ae_iff] at hs ⊢
  refine measure_mono_null ?_ (null_image m hf hs)
  intro y hy
  obtain ⟨x,rfl⟩ := ho y
  exact ⟨x,fun h => hy ⟨x,h,rfl⟩,rfl⟩

theorem change (F : E ≃ₜ E) (hf : LipschitzWith K F) (ψ : E → ℝ) :
    (∫ x, ψ x * |(fderiv ℝ F x).det| ∂m) = ∫ y, ψ (F.symm y) ∂m := by
  let s := (toMeasurable m {x | ¬DifferentiableAt ℝ F x})ᶜ
  have hs : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hfull : s ∈ ae m := by
    rw [mem_ae_iff,show sᶜ = _ from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp hf.ae_differentiableAt
  have hd (x : E) (hx : x ∈ s) : HasFDerivWithinAt F (fderiv ℝ F x) s x := by
    have hh : DifferentiableAt ℝ F x :=
      of_not_not fun h => hx (subset_toMeasurable m {x | ¬DifferentiableAt ℝ F x} h)
    exact hh.hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul m hs hd F.injective.injOn
    (fun y => ψ (F.symm y))
  rw [Measure.restrict_eq_self_of_ae_mem (s := F '' s) (μ := m) (full_image m hf F.surjective hfull),
    Measure.restrict_eq_self_of_ae_mem (s := s) (μ := m) hfull] at he
  simpa only [Homeomorph.symm_apply_apply,smul_eq_mul,mul_comm] using he.symm

end WeakJacobian
end KneserPoulsen
