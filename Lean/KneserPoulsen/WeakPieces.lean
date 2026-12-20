module

public import KneserPoulsen.WeakBlock

/-!
Localizing the determinant test to measurable pieces, without differentiating the coefficients.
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

def LocalTest (K : ℝ≥0) (G : E → (E →L[ℝ] E) → ℝ) : Prop :=
  (∀ {f : E → E}, LipschitzWith K f → ∀ ψ : E → ℝ, Integrable ψ m →
    Integrable (fun x => ψ x * G x (fderiv ℝ f x)) m) ∧
  ∀ {f : E → E} {F : ℕ → E → E}, LipschitzWith K f →
    (∀ i, LipschitzWith K (F i)) → (∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) →
    ∀ ψ : E → ℝ, Integrable ψ m →
      Tendsto (fun i => ∫ x, ψ x * G x (fderiv ℝ (F i) x) ∂m) atTop
        (𝓝 (∫ x, ψ x * G x (fderiv ℝ f x) ∂m))

variable {m}

theorem Stable.localTest {G : (E →L[ℝ] E) → ℝ} (h : Stable m K G) :
    LocalTest m K (fun _ => G) :=
  ⟨fun {_} hf _ hp => test_integrable m h.1 hf hp,
    fun {_ _} hf hF ht _ hp => h.integrals hf hF ht hp⟩

omit [m.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem LocalTest.piece (hg : LocalTest m K G) (hh : LocalTest m K H)
    (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    LocalTest m K (s.piecewise G H) := by
  have he (ψ : E → ℝ) (u : E → E) :
      (fun x => ψ x * s.piecewise G H x (fderiv ℝ u x)) =
        fun x => s.indicator ψ x * G x (fderiv ℝ u x) + sᶜ.indicator ψ x * H x (fderiv ℝ u x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx,piecewise]
  constructor
  · intro f hf ψ hψ
    rw [he]
    exact (hg.1 hf _ (hψ.indicator hs)).add (hh.1 hf _ (hψ.indicator hs.compl))
  intro f F hf hF ht ψ hψ
  have h₁ := hψ.indicator hs
  have h₂ := hψ.indicator hs.compl
  have hi (u : E → E) (hu : LipschitzWith K u) :
      (∫ x, ψ x * s.piecewise G H x (fderiv ℝ u x) ∂m) =
        (∫ x, s.indicator ψ x * G x (fderiv ℝ u x) ∂m) +
          ∫ x, sᶜ.indicator ψ x * H x (fderiv ℝ u x) ∂m := by
    rw [he,integral_add (hg.1 hu _ h₁) (hh.1 hu _ h₂)]
  simp_rw [hi _ hf,fun i => hi _ (hF i)]
  exact (hg.2 hf hF ht _ h₁).add (hh.2 hf hF ht _ h₂)

theorem approximate_pieces (hs : IsCompact s)
    (hc : ContinuousOn (fun z : E × (E →L[ℝ] E) => G z.1 z.2) (s ×ˢ closedBall 0 K))
    (hg : ∀ x ∈ s, Stable m K (G x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H, LocalTest m K H ∧ ∀ x ∈ s, ∀ A ∈ closedBall (0 : E →L[ℝ] E) K,
      dist (H x A) (G x A) < ε := by
  classical
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨I,hI,hi,hcov⟩ := finite_cover_balls_of_compact hs hδ
  suffices ∀ J : Set E, J.Finite → J ⊆ s → ∃ H, LocalTest m K H ∧
      ∀ x ∈ s, x ∈ ⋃ y ∈ J, ball y δ → ∀ A ∈ closedBall (0 : E →L[ℝ] E) K,
        dist (H x A) (G x A) < ε by
    obtain ⟨H,hh,he⟩ := this _ hi hI
    exact ⟨H,hh,fun x hx => he x hx (hcov hx)⟩
  intro J hJ
  induction J, hJ using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ _ => 0,⟨by simp,by simp⟩,by simp⟩
  | @insert y J _ _ ih =>
    intro h
    have hy := h (mem_insert y J)
    obtain ⟨H,hh,he⟩ := ih ((subset_insert y J).trans h)
    refine ⟨_,(hg y hy).localTest.piece (s := ball y δ) hh measurableSet_ball,?_⟩
    intro x hx hmem A hA
    by_cases hx' : x ∈ ball y δ
    · rw [piecewise_eq_of_mem _ _ _ hx']
      exact hd (y,A) ⟨hy,hA⟩ (x,A) ⟨hx,hA⟩ (by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]
        exact hx')
    rw [piecewise_eq_of_notMem _ _ _ hx']
    exact he x hx (by simpa [hx'] using hmem) A hA

end WeakJacobian
end KneserPoulsen
