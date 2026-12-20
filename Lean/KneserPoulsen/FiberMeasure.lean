module

public import KneserPoulsen.GraphBalance

/-!
A negative density cannot cancel on a whole fiber where the spherical signed measure is nonnegative.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped ENNReal

namespace weightedDensity

variable {Y : Type} [MeasurableSpace Y] {m : Measure Y} {f : Y → ℝ}
  {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q : Y → Sphere n}

theorem nonnegative_on_preimage (hf : Integrable f m) (hq : Measurable q)
    (he : ∀ ψ : C(Sphere n,ℝ), (∫ y, ψ (q y) * f y ∂m) =
      (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν)
    {U : Set (Sphere n)} (hU : MeasurableSet U) (hle : ν U ≤ μ U)
    (hp : ∀ᵐ y ∂m, q y ∈ U → f y ≤ 0) :
    ∀ᵐ y ∂m, q y ∈ U → 0 ≤ f y := by
  have hz : (weightedDensity m f) (q ⁻¹' U) = 0 := by
    have ha : ∀ᵐ y ∂weightedDensity m f, q y ∉ U := by
      rw [weightedDensity,ae_withDensity_iff' hf.aemeasurable.ennreal_ofReal]
      filter_upwards [hp] with y hy hn hmem
      exact hn (ENNReal.ofReal_eq_zero.mpr (hy hmem))
    simpa only [not_not] using! ae_iff.mp ha
  have h := balance hf hq he U
  rw [add_apply,add_apply,Measure.map_apply hq hU,Measure.map_apply hq hU,hz,add_zero] at h
  have hn := ENNReal.le_of_add_le_add_left (measure_ne_top μ U)
    ((h.trans hle).trans_eq (add_zero _).symm)
  have hneg : ∀ᵐ y ∂weightedDensity m (-f), q y ∉ U := by
    rw [ae_iff]
    simpa only [not_not] using! (nonpos_iff_eq_zero.mp hn)
  rw [weightedDensity,ae_withDensity_iff' hf.neg.aemeasurable.ennreal_ofReal] at hneg
  filter_upwards [hneg] with y hy hmem
  exact le_of_not_gt fun hlt => hy (ENNReal.ofReal_ne_zero_iff.mpr (neg_pos.mpr hlt)) hmem

variable [TopologicalSpace Y] [m.InnerRegular]

theorem nonnegative_on_fibers (hf : Integrable f m) (hq : Measurable q)
    (he : ∀ ψ : C(Sphere n,ℝ), (∫ y, ψ (q y) * f y ∂m) =
      (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν)
    {S : Set (Sphere n)} (hS : MeasurableSet S) (hle : ∀ U ⊆ S, ν U ≤ μ U)
    {R : Set Y} (hR : MeasurableSet R) (hc : ContinuousOn q R)
    (hp : ∀ᵐ z ∂m, ∀ y ∈ R, f y < 0 → q y = q z → f z ≤ 0) :
    ∀ᵐ y ∂m, y ∈ R → q y ∈ S → 0 ≤ f y := by
  let B := (R ∩ q ⁻¹' S) ∩ {y | f y < 0}
  have hm : NullMeasurableSet B m :=
    (hR.inter (hq hS)).nullMeasurableSet.inter
      (nullMeasurableSet_lt hf.aemeasurable aemeasurable_const)
  obtain ⟨D,hD,hD',heq⟩ := hm.exists_measurable_subset_ae_eq
  have hz : m B = 0 := by
    rw [← measure_congr heq,hD'.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    intro K hK hK'
    have hs := hK.trans hD
    have hk (y) (hy : y ∈ K) : y ∈ R ∧ q y ∈ S ∧ f y < 0 :=
      ⟨(hs hy).1.1,(hs hy).1.2,(hs hy).2⟩
    have hi := (hK'.image_of_continuousOn (hc.mono fun _ hy => (hk _ hy).1)).measurableSet
    have hu := hle (q '' K) (image_subset_iff.mpr fun _ hy => (hk _ hy).2.1)
    have hneg : ∀ᵐ z ∂m, q z ∈ q '' K → f z ≤ 0 := by
      filter_upwards [hp] with z h
      rintro ⟨y,hy,he'⟩
      exact h y (hk y hy).1 (hk y hy).2.2 he'
    refine measure_mono_null (t := {z | ¬ (q z ∈ q '' K → 0 ≤ f z)}) ?_
      (ae_iff.mp (nonnegative_on_preimage hf hq he hi hu hneg))
    exact fun y hy h => (hk y hy).2.2.not_ge (h (mem_image_of_mem q hy))
  filter_upwards [ae_iff.mpr (show m {y | ¬ y ∉ B} = 0 by simpa using hz)] with y hy h₁ h₂
  exact le_of_not_gt fun h₃ => hy ⟨⟨h₁,h₂⟩,h₃⟩

end weightedDensity
end KneserPoulsen
