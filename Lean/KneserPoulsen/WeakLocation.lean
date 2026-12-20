module

public import KneserPoulsen.WeakPieces

/-!
Weak convergence with continuous spatial coefficients on a compact set.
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
variable {G H : E → (E →L[ℝ] E) → ℝ} {ψ : E → ℝ} {s : Set E}

omit [m.IsAddHaarMeasure] in
theorem local_measurable (hs : IsCompact s) (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hf : LipschitzWith K f) :
    AEStronglyMeasurable (fun x => G x (fderiv ℝ f x)) (m.restrict s) := by
  classical
  have hm := hs.measurableSet.prod (measurableSet_closedBall (x := (0 : E →L[ℝ] E)) (ε := K))
  have he := (hc.measurable_piecewise continuous_zero.continuousOn hm).comp
    (measurable_id.prodMk (measurable_fderiv ℝ f))
  refine he.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact piecewise_eq_of_mem _ _ _ (show (x,fderiv ℝ f x) ∈ s ×ˢ closedBall (0:E →L[ℝ] E) K
    from ⟨hx,by rw [mem_closedBall,dist_zero_right]; exact norm_fderiv_le_of_lipschitz ℝ hf⟩)

omit [m.IsAddHaarMeasure] in
theorem local_integrable (hs : IsCompact s) (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hf : LipschitzWith K f) (hψ : IntegrableOn ψ s m) :
    IntegrableOn (fun x => ψ x * G x (fderiv ℝ f x)) s m := by
  obtain ⟨C,h⟩ := (hs.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine Integrable.mul_bdd hψ (local_measurable m hs hc hf) (c := C) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact h (x,fderiv ℝ f x) ⟨hx,by
    rw [mem_closedBall,dist_zero_right]
    exact norm_fderiv_le_of_lipschitz ℝ hf⟩

omit [m.IsAddHaarMeasure] in
theorem local_error (hs : IsCompact s) (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hf : LipschitzWith K f) (hψ : IntegrableOn ψ s m) {δ : ℝ}
    (hi : IntegrableOn (fun x => ψ x * H x (fderiv ℝ f x)) s m)
    (he : ∀ x ∈ s, ∀ A ∈ closedBall (0:E →L[ℝ] E) K, dist (H x A) (G x A) < δ) :
    dist (∫ x in s, ψ x * H x (fderiv ℝ f x) ∂m)
      (∫ x in s, ψ x * G x (fderiv ℝ f x) ∂m) ≤ (∫ x in s, ‖ψ x‖ ∂m) * δ := by
  rw [dist_eq_norm,← integral_sub hi (local_integrable m hs hc hf hψ), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hψ.norm.mul_const δ) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (he x hx _ (by
    rw [mem_closedBall,dist_zero_right]
    exact norm_fderiv_le_of_lipschitz ℝ hf)).le (norm_nonneg _)

variable {m}

omit [m.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem LocalTest.localize (hh : LocalTest m K H) (hs : MeasurableSet s) :
    LocalTest (m.restrict s) K H := by
  have he (f : E → E) (ψ : E → ℝ) :
      (fun x => s.indicator ψ x * H x (fderiv ℝ f x)) =
      s.indicator (fun x => ψ x * H x (fderiv ℝ f x)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  constructor
  · intro f hf ψ hp
    have hi := hh.1 hf _ ((integrable_indicator_iff hs).mpr hp)
    rw [he,integrable_indicator_iff hs] at hi
    exact hi
  intro f F hf hF ht ψ hp
  have h := hh.2 hf hF ht _ ((integrable_indicator_iff hs).mpr hp)
  simp_rw [he,integral_indicator hs] at h
  exact h

theorem stable_location (hs : IsCompact s) (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hg : ∀ x ∈ s, Stable m K (G x)) {F : ℕ → E → E} (hf : LipschitzWith K f)
    (hF : ∀ i, LipschitzWith K (F i)) (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hψ : IntegrableOn ψ s m) :
    Tendsto (fun i => ∫ x in s, ψ x * G x (fderiv ℝ (F i) x) ∂m) atTop
      (𝓝 (∫ x in s, ψ x * G x (fderiv ℝ f x) ∂m)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let C := ∫ x in s, ‖ψ x‖ ∂m
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε/4/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨H,hH,hg'⟩ := approximate_pieces hs hc hg hδ
  have h := hH.localize hs.measurableSet
  let I := fun (u : E → E) (J : E → (E →L[ℝ] E) → ℝ) => ∫ x in s, ψ x * J x (fderiv ℝ u x) ∂m
  have hh (u : E → E) (hu : LipschitzWith K u) : dist (I u H) (I u G) ≤ ε/4 := by
    refine (local_error m hs hc hu hψ (h.1 hu _ hψ) hg').trans ?_
    change C * δ ≤ _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (lt_add_one C).le hδ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : C+1 ≠ 0))
  filter_upwards [Metric.tendsto_nhds.mp (h.2 hf hF ht _ hψ) _ (half_pos hε)] with i hi
  change dist (I (F i) H) (I f H) < ε/2 at hi
  refine (dist_triangle (I (F i) G) (I (F i) H) (I f G)).trans_lt ?_
  rw [dist_comm (I (F i) G)]
  linarith [hh f hf,hh _ (hF i),dist_triangle (I (F i) H) (I f H) (I f G)]

end WeakJacobian
end KneserPoulsen
