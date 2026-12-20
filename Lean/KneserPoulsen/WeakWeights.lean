module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# §§5–6. Continuous weights in a weakly converging family of densities

Each density may have its own exceptional set. Dominated convergence is
used for the difference of the weights alone. No pointwise convergence of
the densities is required.
-/

public section
open MeasureTheory Filter Set
open scoped Topology

namespace KneserPoulsen

variable {D Y : Type} [MetricSpace D] [MeasurableSpace Y]
  {m : Measure Y} [IsFiniteMeasure m] {S : Set D}

theorem continuousOn_weighted_integral {d w : D → Y → ℝ} {M : ℝ}
    (hd : ∀ p ∈ S, AEStronglyMeasurable (d p) m)
    (hb : ∀ p ∈ S, ∀ᵐ y ∂m, ‖d p y‖ ≤ M)
    (hweak : ∀ f : Y → ℝ, Integrable f m →
      ContinuousOn (fun p => ∫ y, f y * d p y ∂m) S)
    (hw : ∀ p ∈ S, AEStronglyMeasurable (w p) m)
    (hwb : ∀ p ∈ S, ∀ᵐ y ∂m, ‖w p y‖ ≤ 1)
    (hc : ∀ᵐ y ∂m, ContinuousOn (fun p => w p y) S) :
    ContinuousOn (fun p => ∫ y, w p y * d p y ∂m) S := by
  intro q hq
  have hwi (p) (hp : p ∈ S) : Integrable (w p) m :=
    (integrable_const (1 : ℝ)).mono' (hw p hp) (hwb p hp)
  have hi (p) (hp : p ∈ S) : Integrable (d p) m :=
    (integrable_const M).mono' (hd p hp) (hb p hp)
  have hlim : Tendsto (fun p => ∫ y, ‖w p y - w q y‖ ∂m) (𝓝[S] q) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝[S] q)
      (F := fun p y => ‖w p y - w q y‖) (f := fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))
    have ht : ∀ᵐ y ∂m, Tendsto (fun p => ‖w p y - w q y‖) (𝓝[S] q) (𝓝 0) := by
      filter_upwards [hc] with y hy
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hy _ hq).tendsto
    rw [← integral_zero Y ℝ (μ := m)]
    refine h ?_ ?_ (integrable_const _) ht
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ((hw p hp).sub (hw q hq)).norm
    · filter_upwards [self_mem_nhdsWithin] with p hp
      filter_upwards [hwb p hp, hwb q hq] with y hp' hq'
      rw [norm_norm]
      linarith [norm_sub_le (w p y) (w q y)]
  have herr : Tendsto (fun p => (∫ y, w p y * d p y ∂m) - ∫ y, w q y * d p y ∂m)
      (𝓝[S] q) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hlim.mul_const M
    rw [zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [← integral_sub ((hi p hp).bdd_mul (hw p hp) (hwb p hp))
      ((hi p hp).bdd_mul (hw q hq) (hwb q hq)), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((hwi p hp).sub (hwi q hq)).norm.mul_const M) ?_
    filter_upwards [hb p hp] with y hy
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hfixed := (hweak _ (hwi q hq) q hq).tendsto
  simpa only [ContinuousWithinAt, sub_add_cancel, zero_add] using herr.add hfixed

end KneserPoulsen
