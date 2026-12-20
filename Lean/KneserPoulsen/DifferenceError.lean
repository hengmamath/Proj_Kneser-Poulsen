module

public import KneserPoulsen.DifferenceIntegral

/-!
Dominated convergence of the deficit uses the lower quadratic support alone.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

open Metric MeasureTheory

variable [FiniteDimensional ℝ E] {K R η : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (φ : RadialKernel E η)

def deficit (H : E → ℝ) (x : E) (d t : ℝ) (y : E) :=
  φ.density y * max (d - L.difference H (x-y) t) 0

theorem integrable_deficit (hc : Continuous H) (x : E) (d t : ℝ) :
    Integrable (L.deficit φ H x d t) :=
  φ.integrable_mul ((continuous_const.sub
    ((L.continuous_difference hc t).comp (continuous_const.sub continuous_id))).sup continuous_const)

theorem deficit_le (hc : Continuous H) (x : E) (d t : ℝ) :
    d - L.difference (smooth φ H) x t ≤ ∫ y, L.deficit φ H x d t y := by
  have hd : (∫ y, φ.density y * d) = d := by rw [integral_mul_const,φ.mass,one_mul]
  rw [L.difference_integral φ hc,← hd,← integral_sub (φ.integrable.mul_const _)
    (shifted_integrable φ (L.continuous_difference hc t) x)]
  rw [hd]
  refine integral_mono ((φ.integrable.mul_const d).sub
    (shifted_integrable φ (L.continuous_difference hc t) x))
    (L.integrable_deficit φ hc x d t) ?_
  intro y
  change φ.density y * d - φ.density y * L.difference H (x-y) t ≤ _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (φ.nonneg y)

theorem tendsto_deficit (hc : Continuous H) (h : LowerBound H K)
    (he : ∀ᵐ y ∂(volume : Measure E), φ.density y ≠ 0 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), d < L.difference H (x-y) t) :
    Tendsto (fun t => ∫ y, L.deficit φ H x d t y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := L.lower_bound hc h (‖x‖+η)
  conv_rhs => rw [← integral_zero E ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => φ.density y * max (d+C) 0)
    (Eventually.of_forall fun t => (L.integrable_deficit φ hc x d t).aestronglyMeasurable)
    ?_ (φ.integrable.mul_const _) ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards with y
    by_cases hy : φ.density y = 0
    · simp [deficit,hy]
    have h₁ := hC (x-y) ((norm_sub_le x y).trans (add_le_add le_rfl (φ.small y hy).le))
      t ht.1 ht.2
    rw [deficit,Real.norm_of_nonneg (mul_nonneg (φ.nonneg y) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (φ.nonneg y)
  filter_upwards [he] with y hy
  by_cases h₀ : φ.density y = 0
  · simp only [deficit,h₀,zero_mul]
    exact tendsto_const_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hy h₀] with t ht
  exact (show L.deficit φ H x d t y = 0 by
    rw [deficit,max_eq_right (sub_nonpos.mpr ht.le),mul_zero]).symm

end LinearTest
end Radial
end KneserPoulsen
