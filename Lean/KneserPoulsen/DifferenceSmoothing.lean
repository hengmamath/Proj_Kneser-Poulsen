module

public import KneserPoulsen.DifferenceError

/-!
Constant-coefficient inequalities for lower tests pass to smooth averages.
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

theorem smoothing (hc : Continuous H) (h : LowerBound H K)
    (hp : ∀ᵐ z ∂(volume : Measure E), dist z x < η →
      ∃ (q : E) (Z : E →L[ℝ] E), LowerTests H z q Z ∧ d ≤ L.value (H z) q Z) :
    d ≤ L.value (smooth φ H x) (gradient (smooth φ H) x) (fderiv ℝ (gradient (smooth φ H)) x) := by
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  obtain ⟨c,hc₁,hc₂⟩ := exists_between ha'
  have ht : ∀ᵐ y ∂(volume : Measure E), φ.density y ≠ 0 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c < L.difference H (x-y) t := by
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hp]
      with y hy hy'
    have he : dist (x-y) x < η := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
      exact φ.small y hy'
    obtain ⟨q,Z,hq,hZ⟩ := hy he
    exact L.lower_difference hq (hc₂.trans_le hZ)
  have he := L.tendsto_deficit φ hc h ht
  obtain ⟨t,ht,ht'⟩ := ((L.upper_difference (smooth_contDiff φ hc) ha).and
    (he.eventually (gt_mem_nhds (sub_pos.mpr hc₁)))).exists
  linarith [L.deficit_le φ hc x c t]

end LinearTest
end Radial
end KneserPoulsen
