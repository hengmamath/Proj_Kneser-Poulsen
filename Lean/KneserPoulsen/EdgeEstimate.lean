module

public import KneserPoulsen.LinearHeights

/-!
# Controlling the horizontal edges of a rectangle of smooth heights

On each compact interval of parameters the estimates are uniform in
the point on the sphere. Only the scalar density is required measurable.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SmoothShifts

variable (P : SmoothShifts n) (m : Measure (Sphere n)) [IsFiniteMeasure m]
    {s k : C(Sphere n, ℝ)}

theorem line_bound (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (w : C(Sphere n, ℝ)) {I : Set ℝ} (hi : IsCompact I) :
    ∃ M : ℝ, ∀ r ∈ I, ∀ p, ‖w p * jetDensity (P.frame p) (P.γ p) (P.jet (s + r • k) p)‖ ≤ M := by
  obtain ⟨K,hK,_,hm⟩ := P.compact_line h hs hk hi
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn Ray.continuous_at_zero.continuousOn
  obtain ⟨N,hN,hn⟩ := P.ratio_bound w
  refine ⟨N*M, fun r hr p => ?_⟩
  have he := P.weighted_ray h (h.line _ hs _ hk r) w p 0
  simp only [zero_smul, add_zero] at he
  rw [he, norm_mul]
  exact mul_le_mul (hn p) (hM _ (hm _ hr p)) (norm_nonneg _) hN

theorem line_continuous (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (w : C(Sphere n, ℝ)) :
    Continuous (fun r : ℝ => P.oneForm m (s + r • k) w) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hM⟩ := P.line_bound h hs hk w (isCompact_closedBall x 1)
  unfold ContinuousAt oneForm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun r =>
      (w.continuous.mul (P.continuous_density _ (h.line _ hs _ hk r))).aestronglyMeasurable)
    ?_ (integrable_const M) (Eventually.of_forall fun p => ?_)
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with r hr
    exact Eventually.of_forall (hM r hr)
  · simp only [h.jet_line _ hs _ hk]
    exact tendsto_const_nhds.mul (Ray.continuous_integrand
      (P.frame p, P.γ p, P.jet s p, P.jet k p)).continuousAt

theorem edge_limit (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (w : C(Sphere n, ℝ)) (a b : ℝ) :
    Tendsto (fun T : ℝ => ∫ r in a..b, P.oneForm m (s + r • k + T • P.z) w) atTop (𝓝 0) := by
  obtain ⟨K,hK,hv,hm⟩ := P.compact_line h hs hk (isCompact_uIcc (a := a) (b := b))
  obtain ⟨M,_,hM⟩ := Ray.uniform_decay hK hv
  obtain ⟨N,hN,hn⟩ := P.ratio_bound w
  have ht : Tendsto (fun T : ℝ => (1+T)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : n+1 ≠ 0)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have hlim : Tendsto (fun T : ℝ => N * (M / (1+T)^(n+1)) * m.real univ * |b-a|)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((tendsto_const_nhds (x := M)).div_atTop ht).const_mul N).mul_const (m.real univ)
        |>.mul_const |b-a|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun p => ?_
  rw [P.weighted_ray h (h.line _ hs _ hk r), norm_mul]
  exact mul_le_mul (hn p) (hM _ (hm _ (uIoc_subset_uIcc hr) p) T hT) (norm_nonneg _) hN

end SmoothShifts
end KneserPoulsen
