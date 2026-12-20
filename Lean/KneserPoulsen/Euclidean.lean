module

public import KneserPoulsen.SectorLimits
import Mathlib.MeasureTheory.Integral.Indicator

/-! # §11.2. Remove the auxiliary contraction of the target configuration -/

public section
open Filter Metric Set MeasureTheory
open scoped Topology

namespace KneserPoulsen

namespace Flat

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

private theorem eventually_scale : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with c hc hc' using ⟨hc', hc⟩

omit [Nonempty ι] in
theorem ae_ball_membership [Nontrivial (Space n)] (q : ι → Space n) (r : ι → ℝ) :
    ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ i,
      x ∈ closedBall (c • q i) (r i) ↔ x ∈ closedBall (q i) (r i) := by
  have hb : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ i, dist x (q i) ≠ r i := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simpa only [ne_eq, not_not, sphere] using
      (volume : Measure (Space n)).addHaar_sphere (q i) (r i)
  filter_upwards [hb] with x hx
  apply eventually_all.mpr
  intro i
  have hd : Tendsto (fun c : ℝ => dist x (c • q i)) (𝓝[<] 1) (𝓝 (dist x (q i))) := by
    simpa only [id_eq, one_smul] using
      (tendsto_const_nhds (x := x)).dist
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Iio 1) (tendsto_id (x := 𝓝 (1 : ℝ)))).smul_const
          (q i))
  simp only [mem_closedBall]
  rcases (hx i).lt_or_gt with h | h
  · filter_upwards [hd.eventually_lt_const h] with c hc using iff_of_true hc.le h.le
  · filter_upwards [hd.eventually_const_lt h] with c hc using iff_of_false (not_le.mpr hc) (not_le.mpr h)

theorem scaled_volumes_tendsto [Nontrivial (Space n)] (q : ι → Space n) (r : ι → ℝ) :
    Tendsto (fun c : ℝ => volume (⋃ i, closedBall (c • q i) (r i))) (𝓝[<] 1)
      (𝓝 (volume (⋃ i, closedBall (q i) (r i)))) ∧
    Tendsto (fun c : ℝ => volume (⋂ i, closedBall (c • q i) (r i))) (𝓝[<] 1)
      (𝓝 (volume (⋂ i, closedBall (q i) (r i)))) := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => r i + ‖q i‖) Finset.univ_nonempty
  have hb : ∀ᶠ c in 𝓝[<] (1 : ℝ), (⋃ i, closedBall (c • q i) (r i)) ⊆
      closedBall 0 (r j + ‖q j‖) := by
    filter_upwards [eventually_scale] with c hc
    refine iUnion_subset fun i x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : dist (c • q i) 0 ≤ ‖q i‖ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hc.2.le
    exact (dist_zero_right x).symm.trans_le ((dist_triangle x (c • q i) 0).trans
      ((add_le_add (mem_closedBall.mp hx) h1).trans (hj i (Finset.mem_univ _))))
  constructor
  · refine tendsto_measure_of_ae_tendsto_indicator _
      (MeasurableSet.iUnion fun _ => measurableSet_closedBall)
      (fun _ => MeasurableSet.iUnion fun _ => measurableSet_closedBall)
      measurableSet_closedBall measure_closedBall_lt_top.ne hb ?_
    filter_upwards [ae_ball_membership q r] with x hx
    filter_upwards [hx] with c hc
    rw [mem_iUnion, mem_iUnion]
    exact exists_congr hc
  · have hb' : ∀ᶠ c in 𝓝[<] (1 : ℝ), (⋂ i, closedBall (c • q i) (r i)) ⊆
        closedBall 0 (r j + ‖q j‖) := by
      filter_upwards [hb] with c hc
      exact fun x hx => hc (mem_iUnion.mpr ⟨j, mem_iInter.mp hx j⟩)
    refine tendsto_measure_of_ae_tendsto_indicator _
      (MeasurableSet.iInter fun _ => measurableSet_closedBall)
      (fun _ => MeasurableSet.iInter fun _ => measurableSet_closedBall)
      measurableSet_closedBall measure_closedBall_lt_top.ne hb' ?_
    filter_upwards [ae_ball_membership q r] with x hx
    filter_upwards [hx] with c hc
    rw [mem_iInter, mem_iInter]
    exact forall_congr' hc

end Flat

open Flat

/-- Theorem B implies Theorem A, with no additional geometric or analytic hypotheses. -/
theorem theoremA_of_theoremB (hb : TheoremB) : TheoremA := by
  intro n hn ι _ _ p q r hr hpq
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hu, hi⟩ := scaled_volumes_tendsto q r
  constructor
  · refine le_of_tendsto hu ?_
    filter_upwards [eventually_scale] with c hc using
      (scaled_comparison hb hn p q r hr hpq hc).1
  · refine ge_of_tendsto hi ?_
    filter_upwards [eventually_scale] with c hc using
      (scaled_comparison hb hn p q r hr hpq hc).2

/-- Reduce both main theorems to the smooth spherical comparison. -/
theorem both_of_smoothUnion (hs : ∀ n : ℕ, 2 ≤ n → SmoothUnion n) : TheoremA ∧ TheoremB := by
  have hb := theoremB_of_smoothUnion hs
  exact ⟨theoremA_of_theoremB hb, hb⟩

end KneserPoulsen
