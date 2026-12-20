module

public import KneserPoulsen.SectorBounds
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# §11.2. Passing from sectors of caps to cones over Euclidean balls

The upper chordal distance bound retains every point of a closed ball,
including boundary points. Thus the pointwise limit needs no exceptional set.
-/

public section
open Filter Metric Set MeasureTheory
open scoped Topology

namespace KneserPoulsen.Flat

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

theorem volume_pulledSector_tendsto (p : ι → Space n) (r : ι → ℝ)
    (S : ℝ → Set (Sphere n)) (s : Set (Space n))
    (hm : ∀ ε, MeasurableSet (S ε))
    (hsub : ∀ ε, S ε ⊆ ⋃ i, smallCaps p r ε i)
    (hmem : ∀ x, ∀ᶠ ε in 𝓝[>] (0 : ℝ), chart ε x ∈ S ε ↔ x ∈ s) :
    Tendsto (fun ε => volume (pulledSector ε (S ε))) (𝓝[>] (0 : ℝ)) (𝓝 (volume (cone s))) := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => r i + ‖p i‖) Finset.univ_nonempty
  let R := r j + ‖p j‖
  have hR (i) : r i + ‖p i‖ ≤ R := hj i (Finset.mem_univ _)
  have hlim : Tendsto (fun ε => ε * R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const R
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t x, (t, x) ∈ pulledSector ε (S ε) →
      t ∈ Ioo (0 : ℝ) 1 ∧ ‖x‖ ≤ R := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const zero_lt_one] with ε hε hεR
    exact fun _ _ h => pulledSector_bound hε hεR
      (fun y hy => smallCaps_near hR hε y (hsub ε hy)) h
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : Space n) R)
  refine tendsto_measure_of_tendsto_indicator _ (fun ε => pulledSector_measurable ε (hm ε))
    hk.measurableSet hk.measure_lt_top.ne ?_ ?_
  · filter_upwards [hb] with ε hε
    rintro ⟨t, x⟩ h
    exact ⟨Ioo_subset_Icc_self (hε _ _ h).1, mem_closedBall_zero_iff.mpr (hε _ _ h).2⟩
  · rintro ⟨t, x⟩
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ha : |t| < 1 := (abs_of_pos ht.1).trans_lt ht.2
      filter_upwards [(lift_norm_tendsto t x).eventually_lt_const ha, hmem (t⁻¹ • x)] with ε hd hx
      rw [mem_pulledSector_pos ht.1, and_iff_right hd, hx]
      exact (and_iff_right ht).symm
    · filter_upwards [hb] with ε hε
      exact iff_of_false (fun h => ht (hε _ _ h).1) (fun h => ht h.1)

theorem volume_union_tendsto (p : ι → Space n) (r : ι → ℝ) :
    Tendsto (fun ε => volume (pulledSector ε (⋃ i, smallCaps p r ε i))) (𝓝[>] (0 : ℝ))
      (𝓝 (volume (cone (⋃ i, closedBall (p i) (r i))))) := by
  refine volume_pulledSector_tendsto p r _ _
    (fun _ => MeasurableSet.iUnion fun _ => measurableSet_closedBall) (fun _ => Subset.rfl) ?_
  intro x
  filter_upwards [eventually_all.mpr (fun i => eventually_mem_chart_ball x (p i) (r i))]
    with ε hε
  rw [mem_iUnion, mem_iUnion]
  exact exists_congr hε

theorem volume_inter_tendsto (p : ι → Space n) (r : ι → ℝ) :
    Tendsto (fun ε => volume (pulledSector ε (⋂ i, smallCaps p r ε i))) (𝓝[>] (0 : ℝ))
      (𝓝 (volume (cone (⋂ i, closedBall (p i) (r i))))) := by
  refine volume_pulledSector_tendsto p r _ _
    (fun _ => MeasurableSet.iInter fun _ => measurableSet_closedBall) ?_ ?_
  · intro ε
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (iInter_subset (smallCaps p r ε) i).trans (subset_iUnion (smallCaps p r ε) i)
  · intro x
    filter_upwards [eventually_all.mpr (fun i => eventually_mem_chart_ball x (p i) (r i))]
      with ε hε
    rw [mem_iInter, mem_iInter]
    exact forall_congr' hε

/-- The Euclidean comparisons with one strictly contracted target. -/
theorem scaled_comparison (hb : TheoremB) (hn : 2 ≤ n)
    (p q : ι → Space n) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpq : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    volume (⋃ i, closedBall (c • q i) (r i)) ≤ volume (⋃ i, closedBall (p i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) ≤ volume (⋂ i, closedBall (c • q i) (r i)) := by
  have h := eventually_smallCaps hb hn p q r hr hpq hc
  constructor
  · apply (cone_volume_le_iff (MeasurableSet.iUnion fun _ => measurableSet_closedBall)
      (MeasurableSet.iUnion fun _ => measurableSet_closedBall)).mp
    refine le_of_tendsto_of_tendsto (volume_union_tendsto (fun i => c • q i) r)
      (volume_union_tendsto p r) ?_
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
    exact pulledSector_le hpos (MeasurableSet.iUnion fun _ => measurableSet_closedBall)
      (MeasurableSet.iUnion fun _ => measurableSet_closedBall) hε.1
  · apply (cone_volume_le_iff (MeasurableSet.iInter fun _ => measurableSet_closedBall)
      (MeasurableSet.iInter fun _ => measurableSet_closedBall)).mp
    refine le_of_tendsto_of_tendsto (volume_inter_tendsto p r)
      (volume_inter_tendsto (fun i => c • q i) r) ?_
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
    exact pulledSector_le hpos (MeasurableSet.iInter fun _ => measurableSet_closedBall)
      (MeasurableSet.iInter fun _ => measurableSet_closedBall) hε.2

end KneserPoulsen.Flat
