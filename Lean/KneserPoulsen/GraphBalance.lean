module

public import KneserPoulsen.DensityDomain

/-!
Comparing a signed pushforward on continuous functions also compares the measures on sets.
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

theorem difference (hf : Integrable f m) (hq : Measurable q) (ψ : C(Sphere n,ℝ)) :
    (∫ θ, ψ θ ∂(weightedDensity m f).map q) - (∫ θ, ψ θ ∂(weightedDensity m (-f)).map q) =
      ∫ y, ψ (q y) * f y ∂m := by
  rw [integral_map hq.aemeasurable ψ.continuous.aestronglyMeasurable,
    integral_map hq.aemeasurable ψ.continuous.aestronglyMeasurable,apply hf.aemeasurable,
    apply hf.neg.aemeasurable]
  have hi (g : Y → ℝ) (hg : Integrable g m) :
      Integrable (fun y => ψ (q y) * max (g y) 0) m :=
    (hg.sup (integrable_zero Y ℝ m)).bdd_mul
      (ψ.continuous.measurable.comp hq).aestronglyMeasurable
      (Eventually.of_forall fun y => ψ.norm_coe_le_norm (q y))
  rw [← integral_sub (hi f hf) (hi (-f) hf.neg)]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.neg_apply, ← mul_sub]
  congr 1
  rcases le_total (f y) 0 with hy|hy
  · rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy),zero_sub,neg_neg]
  rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),sub_zero]

theorem balance (hf : Integrable f m) (hq : Measurable q)
    (he : ∀ ψ : C(Sphere n,ℝ), (∫ y, ψ (q y) * f y ∂m) =
      (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) :
    μ + (weightedDensity m (-f)).map q ≤ ν + (weightedDensity m f).map q := by
  have := finite hf
  have := finite hf.neg
  apply measure_le_of_smoothTests
  intro ψ _
  have hi (ρ : Measure (Sphere n)) [IsFiniteMeasure ρ] : Integrable ψ ρ :=
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _)]
  linarith [(difference hf hq ψ).trans (he ψ)]

end weightedDensity
end KneserPoulsen
