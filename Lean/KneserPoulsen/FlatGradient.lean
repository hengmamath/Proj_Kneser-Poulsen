module

public import KneserPoulsen.FlatDeficit

/-!
§10.3. A gradient bound at a flat zero of a nonnegative function

A mean value estimate on the line segment gives a remainder bounded by
the local Hessian bound times the squared step. The step points in the
negative gradient direction.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace RegularSupport

variable {s : Set E} {f : E → ℝ} {x y : E} {C : ℝ}

theorem taylor_bound (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hC : 0 ≤ C) (hb : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) :
    f y - f x - fderiv ℝ f x (y-x) ≤ C * ‖y-x‖ ^ 2 := by
  have hsub := hs.segment_subset hx hy
  have h : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y-x‖ := by
    intro z hz
    refine (hs.norm_image_sub_le_of_norm_fderiv_le hd hb hx (hsub hz)).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [mem_closedBall, dist_eq_norm_sub, norm_sub_rev x y] using
      segment_subset_closedBall_left x y hz
  have he := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z (hsub hz)) h (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at he
  exact le_trans (le_abs_self _) he

variable [FiniteDimensional ℝ E]

theorem gradient_bound (hs : Convex ℝ s) (hx : x ∈ s) (hC : 0 < C)
    (hy : x - (2/C) • gradient f x ∈ s) (hp : ∀ y, 0 ≤ f y)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hb : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C/4) :
    ‖gradient f x‖ ^ 2 ≤ C * f x := by
  have h := taylor_bound hs hx hy hf hd (by positivity) hb
  rw [sub_right_comm x _ x, sub_self, zero_sub, map_neg, map_smul, smul_eq_mul,
    ← inner_gradient_left, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul_of_nonneg (by positivity)] at h
  have hi := hp (x - (2/C) • gradient f x)
  field_simp at h
  nlinarith [mul_nonneg hC.le hi]

theorem flat_gradient (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) (hp : ∀ y, 0 ≤ f y)
    (hx : x ≠ 0) (h₁ : fderiv ℝ f x = 0) (h₂ : fderiv ℝ (fderiv ℝ f) x = 0)
    (hC : 0 < C) :
    ∀ᶠ y in 𝓝 x, ‖gradient f y‖ ^ 2 ≤ C * f y := by
  have hd (y : E) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
    (hf y hy).fderiv_right (by simp)
  have hb : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C/4 := by
    have ha : ‖fderiv ℝ (fderiv ℝ f) x‖ < C/4 := by
      rw [h₂]
      exact lt_of_eq_of_lt (@norm_zero (E →L[ℝ] E →L[ℝ] ℝ) _) (by positivity)
    exact (eventually_ne_nhds hx).and
      ((((hd x hx).continuousAt_fderiv (by simp)).norm.tendsto.eventually
        (gt_mem_nhds ha)).mono fun _ h => h.le)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hb
  let T : StrongDual ℝ E ≃L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv
  have hg : Tendsto (gradient f) (𝓝 x) (𝓝 0) := by
    have ht := T.continuous.continuousAt.tendsto.comp (hd x hx).continuousAt.tendsto
    rw [h₁, map_zero] at ht
    exact ht
  have ht : Tendsto (fun y => y - (2/C) • gradient f y) (𝓝 x) (𝓝 x) := by
    simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (hg.const_smul (2/C))
  filter_upwards [ball_mem_nhds x hr, ht.eventually (ball_mem_nhds x hr)] with y hy hy'
  exact gradient_bound (convex_ball x r) hy hC hy' hp
    (fun z hz => (hf z (hs z hz).1).differentiableAt (by simp))
    (fun z hz => (hd z (hs z hz).1).differentiableAt (by simp)) (fun z hz => (hs z hz).2)

end RegularSupport
end KneserPoulsen
