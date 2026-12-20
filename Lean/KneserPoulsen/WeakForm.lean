module

public import KneserPoulsen.InverseIntegral

/-!
A class of continuous functions of a Lipschitz derivative tested weakly on Euclidean space.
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
variable {G H : (E →L[ℝ] E) → ℝ} {ψ : E → ℝ}

def Stable (K : ℝ≥0) (G : (E →L[ℝ] E) → ℝ) : Prop :=
  Continuous G ∧ ∀ {f : E → E} {F : ℕ → E → E}, LipschitzWith K f →
    (∀ i, LipschitzWith K (F i)) → (∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) →
    ∀ ψ : E → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun i => ∫ x, ψ x * G (fderiv ℝ (F i) x) ∂m) atTop
        (𝓝 (∫ x, ψ x * G (fderiv ℝ f x) ∂m))

omit [MeasurableSpace E] [BorelSpace E] [m.IsAddHaarMeasure] in
theorem uniform_bound (hg : Continuous G) (K : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → E, LipschitzWith K f → ∀ x, ‖G (fderiv ℝ f x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) (K:ℝ)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨|C|+1,by positivity,fun f hf x => (hC _ ?_).trans
    ((le_abs_self _).trans (lt_add_one _).le)⟩
  rw [mem_closedBall,dist_zero_right]
  exact norm_fderiv_le_of_lipschitz ℝ hf

omit [m.IsAddHaarMeasure] in
theorem test_integrable (hg : Continuous G) (hf : LipschitzWith K f) (hψ : Integrable ψ m) :
    Integrable (fun x => ψ x * G (fderiv ℝ f x)) m := by
  obtain ⟨_,_,hb⟩ := uniform_bound hg K
  exact hψ.mul_bdd (hg.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
    (.of_forall (hb _ hf))

variable {m}

omit [m.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Stable.smul (hg : Stable m K G) (c : ℝ) : Stable m K (fun A => c * G A) := by
  refine ⟨continuous_const.mul hg.1,?_⟩
  intro f F hf hF ht ψ hc hs
  simp_rw [mul_left_comm _ c,integral_const_mul]
  exact (hg.2 hf hF ht ψ hc hs).const_mul c

theorem stable_sum {ι : Type*} (S : Finset ι) {g : ι → (E →L[ℝ] E) → ℝ}
    (hg : ∀ i ∈ S, Stable m K (g i)) : Stable m K (fun A => ∑ i ∈ S, g i A) := by
  refine ⟨continuous_finsetSum _ (fun i hi => (hg i hi).1),?_⟩
  intro f F hf hF ht ψ hc hs
  have hi := hc.integrable_of_hasCompactSupport (μ := m) hs
  have he (u : E → E) (hu : LipschitzWith K u) :
      (∫ x, ψ x * (∑ i ∈ S, g i (fderiv ℝ u x)) ∂m) =
        ∑ i ∈ S, ∫ x, ψ x * g i (fderiv ℝ u x) ∂m := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ (fun i h => test_integrable m (hg i h).1 hu hi)
  simp_rw [he _ hf,fun j => he _ (hF j)]
  exact tendsto_finsetSum _ (fun i h => (hg i h).2 hf hF ht _ hc hs)

end WeakJacobian
end KneserPoulsen
