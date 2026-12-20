module

public import KneserPoulsen.SmallHomeomorphism

/-!
Dominated convergence on the image of a common compact support, followed by the area formula.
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
variable {F : ℕ → E → E} (hf : LipschitzWith K f) (hF : ∀ i, LipschitzWith K (F i))
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))

include ht in
theorem inverse_integral (hk : K < 1) {ψ : E → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ y, ψ ((shift (hF i) hk).symm y) ∂m) atTop
      (𝓝 (∫ y, ψ ((shift hf hk).symm y) ∂m)) := by
  have hs' : IsCompact (tsupport ψ) := hs
  obtain ⟨R,hR⟩ := hs'.exists_bound_of_continuousOn (continuous_id (X := E)).continuousOn
  obtain ⟨M,hM⟩ := hs'.exists_bound_of_continuousOn hc.continuousOn
  let S := closedBall (0:E) (((1+K : ℝ≥0) : ℝ) * R + (‖f 0‖+1))
  have hS : IsCompact S := isCompact_closedBall _ _
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ => |M|))
    (.of_forall fun i => (hc.comp (shift (hF i) hk).symm.continuous).aestronglyMeasurable)
    ?_ (integrable_indicator_iff hS.measurableSet |>.mpr
      (integrableOn_const hS.measure_lt_top.ne)) ?_
  · filter_upwards [(ht 0).norm.eventually_le_const (lt_add_one _)] with i hi
    refine .of_forall fun y => ?_
    let x := (shift (hF i) hk).symm y
    by_cases hx : ψ x = 0
    · rw [show ψ ((shift (hF i) hk).symm y) = 0 from hx,norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hx' : x ∈ tsupport ψ := subset_tsupport ψ (show x ∈ Function.support ψ from hx)
    have hy : y ∈ S := by
      have hd := (shift_lipschitz (hF i) hk).dist_le_mul x 0
      rw [show shift (hF i) hk x = y from (shift _ _).apply_symm_apply _,
        shift_apply,zero_add,dist_zero_right] at hd
      rw [mem_closedBall]
      exact (dist_triangle y (F i 0) 0).trans (add_le_add
        (hd.trans (mul_le_mul_of_nonneg_left (hR _ hx') (by positivity))) (by simpa))
    rw [indicator_of_mem hy]
    exact (hM x hx').trans (le_abs_self _)
  · exact .of_forall fun y => (hc.tendsto _).comp (inverse_tendsto hf hF hk ht y)

theorem fderiv_shift (hk : K < 1) :
    ∀ᵐ x ∂m, fderiv ℝ (shift hf hk) x = ContinuousLinearMap.id ℝ E + fderiv ℝ f x := by
  filter_upwards [show ∀ᵐ x ∂m, DifferentiableAt ℝ f x from hf.ae_differentiableAt] with x hx
  exact ((hasFDerivAt_id x).add hx.hasFDerivAt).fderiv

theorem integral_shift (hk : K < 1) (ψ : E → ℝ) :
    (∫ x, ψ x * |(ContinuousLinearMap.id ℝ E + fderiv ℝ f x).det| ∂m) =
      ∫ y, ψ ((shift hf hk).symm y) ∂m := by
  rw [← change m _ (shift_lipschitz hf hk)]
  refine integral_congr_ae ?_
  filter_upwards [fderiv_shift m hf hk] with x hx
  rw [hx]

include hf hF ht in
theorem absolute_limit (hk : K < 1) {ψ : E → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, ψ x * |(ContinuousLinearMap.id ℝ E + fderiv ℝ (F i) x).det| ∂m)
      atTop (𝓝 (∫ x, ψ x * |(ContinuousLinearMap.id ℝ E + fderiv ℝ f x).det| ∂m)) := by
  simp_rw [integral_shift m hf hk,fun i => integral_shift m (hF i) hk]
  exact inverse_integral m hf hF ht hk hc hs

end WeakJacobian
end KneserPoulsen
