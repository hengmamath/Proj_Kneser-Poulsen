module

public import KneserPoulsen.WeakLocation

/-!
Continuous dependence of weighted Jacobian integrals under pointwise convergence of uniformly Lipschitz maps and perturbation of the coefficients.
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

variable [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
variable {G H : E → (E →L[ℝ] E) → ℝ} {ψ : E → ℝ} {s : Set E}

theorem moving_limit (hs : IsCompact s) (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hg : ∀ x ∈ s, Stable m K (G x)) {F : ℕ → E → E} (hf : LipschitzWith K f)
    (hF : ∀ i, LipschitzWith K (F i)) (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hψ : IntegrableOn ψ s m) {J : ℕ → E → (E →L[ℝ] E) → ℝ}
    (hj : ∀ i, ContinuousOn (fun z : E × (E →L[ℝ] E) => J i z.1 z.2) (s ×ˢ closedBall 0 K))
    (hlim : TendstoUniformlyOn (fun i z => J i z.1 z.2)
      (fun z => G z.1 z.2) atTop (s ×ˢ closedBall 0 K)) :
    Tendsto (fun i => ∫ x in s, ψ x * J i x (fderiv ℝ (F i) x) ∂m) atTop
      (𝓝 (∫ x in s, ψ x * G x (fderiv ℝ f x) ∂m)) := by
  let I := fun (u : E → E) (g : E → (E →L[ℝ] E) → ℝ) => ∫ x in s, ψ x * g x (fderiv ℝ u x) ∂m
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let C := ∫ x in s, ‖ψ x‖ ∂m
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε/2/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ,
    Metric.tendsto_nhds.mp (stable_location hs hc hg hf hF ht hψ) _ (half_pos hε)] with i hi hi'
  change dist (I (F i) G) (I f G) < ε/2 at hi'
  have hb : dist (I (F i) (J i)) (I (F i) G) ≤ ε/2 := by
    refine (local_error m hs hc (hF i) hψ (local_integrable m hs (hj i) (hF i) hψ)
      (δ := δ) (fun x hx A hA => ?_)).trans ?_
    · rw [dist_comm]
      exact hi (x,A) ⟨hx,hA⟩
    change C * δ ≤ _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (lt_add_one C).le hδ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : C+1 ≠ 0))
  refine (dist_triangle (I (F i) (J i)) (I (F i) G) (I f G)).trans_lt ?_
  linarith

theorem continuous_weak {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
    {S : Set D} {P : D → E → E} {B : D → E → (E →L[ℝ] E) → ℝ}
    (hs : IsCompact s) (hf : ∀ p ∈ S, LipschitzWith K (P p))
    (ht : ∀ y : E, ContinuousOn (fun p => P p y) S)
    (hc : ContinuousOn (fun z : D × E × (E →L[ℝ] E) => B z.1 z.2.1 z.2.2)
      (S ×ˢ (s ×ˢ closedBall 0 K)))
    (hg : ∀ p ∈ S, ∀ x ∈ s, Stable m K (B p x)) (hψ : IntegrableOn ψ s m) :
    ContinuousOn (fun p => ∫ x in s, ψ x * B p x (fderiv ℝ (P p) x) ∂m) S := by
  let A := s ×ˢ closedBall (0 : E →L[ℝ] E) K
  have hA : IsCompact A := hs.prod (isCompact_closedBall _ _)
  have hB (p : S) : ContinuousOn (fun z : E × (E →L[ℝ] E) => B p.val z.1 z.2) A :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨p.property,h⟩)
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hq' := (continuous_subtypeVal.tendsto _).comp hq
  refine moving_limit hs (hB p) (hg _ p.property) (hf _ p.property)
    (fun i => hf _ (q i).property) (fun x =>
      ((continuousOn_iff_continuous_domRestrict.mp (ht x)).tendsto p).comp hq)
    hψ (J := fun i => B (q i).val) (fun i => hB (q i)) ?_
  apply uniform_of_moving_points hA (hB p)
  intro a ha z hz y hy ht'
  exact (hc (p.val,y) ⟨p.property,hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(hq'.comp ha).prodMk_nhds ht',.of_forall fun i => ⟨(q (a i)).property,hz i⟩⟩)

end WeakJacobian
end KneserPoulsen
