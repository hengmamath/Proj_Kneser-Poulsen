module

public import KneserPoulsen.LipschitzChange

/-!
Small Lipschitz perturbations of the identity and pointwise convergence of the inverse maps.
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


omit [FiniteDimensional ℝ E] in
theorem approx (hf : LipschitzWith K f) :
    ApproximatesLinearOn (fun x => x+f x) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ K := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  have he : (fun x => x+f x) - (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = f := by
    ext x
    change x+f x-x = _
    rw [add_sub_cancel_left]
  rw [he]
  exact hf.lipschitzOnWith

def shift (hf : LipschitzWith K f) (hk : K < 1) : E ≃ₜ E := by
  refine (approx hf).toHomeomorph _ ?_
  rcases subsingleton_or_nontrivial E with h|h
  · exact .inl h
  right
  change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
  have he : ‖ContinuousLinearMap.id ℝ E‖₊ = 1 := by
    apply NNReal.eq
    exact ContinuousLinearMap.norm_id
  rwa [he,inv_one]

theorem shift_apply (hf : LipschitzWith K f) (hk : K < 1) (x : E) :
    shift hf hk x = x+f x := rfl

theorem shift_lipschitz (hf : LipschitzWith K f) (hk : K < 1) :
    LipschitzWith (1+K) (shift hf hk) :=
  LipschitzWith.id.add hf

theorem shift_anti (hf : LipschitzWith K f) (hk : K < 1) :
    AntilipschitzWith (1-K)⁻¹ (shift hf hk) := by
  have hh := AntilipschitzWith.id.add_lipschitzWith hf (by rwa [inv_one])
  rw [inv_one] at hh
  exact hh

theorem inverse_tendsto {ι : Type*} {l : Filter ι} {F : ι → E → E} (hf : LipschitzWith K f)
    (hF : ∀ i, LipschitzWith K (F i)) (hk : K < 1)
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (y : E) :
    Tendsto (fun i => (shift (hF i) hk).symm y) l (𝓝 ((shift hf hk).symm y)) := by
  let x := (shift hf hk).symm y
  have hh : Tendsto (fun i => shift (hF i) hk x) l (𝓝 y) := by
    have h : x+f x = y := (shift hf hk).apply_symm_apply y
    simpa only [h,shift_apply] using (ht x).const_add x
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) (show Tendsto (fun i => (((1-K)⁻¹ : ℝ≥0) : ℝ) * dist y (shift (hF i) hk x))
      l (𝓝 0) from by simpa using ((tendsto_const_nhds (x := y)).dist hh).const_mul (((1-K)⁻¹ : ℝ≥0) : ℝ)))
  simpa only [Homeomorph.apply_symm_apply] using
    (shift_anti (hF i) hk).le_mul_dist ((shift (hF i) hk).symm y) x

theorem det_positive_near (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E →L[ℝ] E, ‖A‖ < δ →
      0 < (ContinuousLinearMap.id ℝ E + A).det := by
  have hc : Continuous (fun A : E →L[ℝ] E => (ContinuousLinearMap.id ℝ E + A).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)
  have he : 0 < (ContinuousLinearMap.id ℝ E + 0).det := by
    rw [add_zero]
    change (0:ℝ) < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    simp
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto 0).eventually_const_lt he)
  exact ⟨δ,hδ,fun _ hA => h (by simpa)⟩

end WeakJacobian
end KneserPoulsen
