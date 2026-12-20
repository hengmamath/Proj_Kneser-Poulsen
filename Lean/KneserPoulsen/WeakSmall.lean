module

public import KneserPoulsen.WeakTesting

/-!
The continuity of the signed Jacobian of identity plus a small fixed linear combination of Lipschitz maps.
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

theorem stable_small (K : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : E →L[ℝ] E, ‖T‖ * K < δ →
      Stable m K (fun A => (ContinuousLinearMap.id ℝ E + T.comp A).det) := by
  obtain ⟨δ,hδ,he⟩ := det_positive_near E
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro T hT
  refine ⟨ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_const.clm_comp continuous_id)),?_⟩
  intro f F hf hF ht ψ hc hs
  have hk : ‖T‖₊ * K < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_one]
    exact (lt_min_iff.mp hT).2
  have hh (u : E → E) (hu : LipschitzWith K u) :
      (∫ x, ψ x * |(ContinuousLinearMap.id ℝ E + fderiv ℝ (T ∘ u) x).det| ∂m) =
        ∫ x, ψ x * (ContinuousLinearMap.id ℝ E + T.comp (fderiv ℝ u x)).det ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x ∂m, DifferentiableAt ℝ u x from hu.ae_differentiableAt] with x hx
    have hp := he (fderiv ℝ (T ∘ u) x)
      ((norm_fderiv_le_of_lipschitz ℝ (T.lipschitzWith.comp hu)).trans_lt (lt_min_iff.mp hT).1)
    rw [abs_of_pos hp,(T.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  have h := absolute_limit m (T.lipschitzWith.comp hf) (fun i => T.lipschitzWith.comp (hF i))
    (fun x => (T.continuous.tendsto _).comp (ht x)) hk hc hs
  simp_rw [hh _ hf,fun i => hh _ (hF i)] at h
  exact h

end WeakJacobian
end KneserPoulsen
