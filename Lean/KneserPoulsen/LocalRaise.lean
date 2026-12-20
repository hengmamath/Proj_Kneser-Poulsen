module

public import KneserPoulsen.GreatestHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §6.2. Raising a strictly admissible lower test

The local analytic input is stability of the constraint under small
changes to the test and a local maximum. The construction of the competing
height, the gluing and all comparisons with the obstacle are independent
of the differential operator.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [MetricSpace X]

/-- The test with a small negative quadratic and a small constant added. -/
def raised (q : X → ℝ) (x : X) (c δ : ℝ) (z : X) :=
  q z - c * dist z x ^ 2 + δ

/-- Local closure under the maximum with a strictly admissible test.
The boundary separation guarantees agreement in a collar. -/
def AllowsPatch (A : Set C(X, ℝ)) (h : C(X, ℝ)) (x : X) (q : X → ℝ) : Prop :=
  ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    (∀ z ∈ sphere x r, raised q x c δ z < h z) →
    ∀ w : C(X, ℝ), (∀ z ∈ closedBall x r, w z = max (h z) (raised q x c δ z)) →
      (∀ z ∉ closedBall x r, w z = h z) → w ∈ A

theorem contact_of_lower_test {A : Set C(X, ℝ)} {h v : C(X, ℝ)} {x : X} {q : X → ℝ}
    (hm : IsGreatest (A ∩ Iic v) h) (he : q x = h x)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt q z)
    (hle : ∀ᶠ z in 𝓝 x, q z ≤ h z) (ha : AllowsPatch A h x q) : h x = v x := by
  classical
  apply le_antisymm (hm.1.2 x)
  by_contra! hlt
  let d := (v x - h x) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hlt)
  have hg : ∀ᶠ z in 𝓝 x, d < v z - h z :=
    (v.continuous.sub h.continuous).continuousAt.eventually (lt_mem_nhds
      (half_lt_self (sub_pos.mpr hlt)))
  obtain ⟨ρ, hρ, hnear⟩ := nhds_basis_closedBall.mem_iff.mp (hc.and (hle.and hg))
  obtain ⟨c, hpatch, hcp⟩ := (ha.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin)).exists
  obtain ⟨r, hr, hr'⟩ := (hpatch.and (Ioc_mem_nhdsGT hρ)).exists
  have hrp : 0 < r := hr'.1
  obtain ⟨δ, hδ, hδ'⟩ := (hr.and (Ioo_mem_nhdsGT
    (lt_min hd (mul_pos hcp (pow_pos hrp 2))))).exists
  have hδp : 0 < δ := hδ'.1
  obtain ⟨hδd, hδc⟩ := lt_min_iff.mp hδ'.2
  have hsub : closedBall x r ⊆ closedBall x ρ := closedBall_subset_closedBall hr'.2
  have hb (z) (hz : z ∈ sphere x r) : raised q x c δ z < h z := by
    have hq : q z ≤ h z := (hnear (hsub (sphere_subset_closedBall hz))).2.1
    rw [raised, mem_sphere.mp hz]
    linarith
  let u := fun z => max (h z) (raised q x c δ z)
  have hu : ContinuousOn u (closure (closedBall x r)) := by
    rw [isClosed_closedBall.closure_eq]
    have hq : ContinuousOn q (closedBall x r) :=
      fun z hz => (hnear (hsub hz)).1.continuousWithinAt
    unfold u raised
    exact h.continuous.continuousOn.sup ((hq.sub
      (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).continuousOn).add
      continuousOn_const)
  have hu' (z) (hz : z ∈ frontier (closedBall x r)) : u z = h z :=
    max_eq_left (hb z (frontier_closedBall_subset_sphere hz)).le
  let w : C(X, ℝ) := ⟨(closedBall x r).piecewise u h,
    continuous_piecewise hu' hu h.continuous.continuousOn⟩
  have hw (z) (hz : z ∈ closedBall x r) : w z = u z := piecewise_eq_of_mem _ _ _ hz
  have hw' (z) (hz : z ∉ closedBall x r) : w z = h z := piecewise_eq_of_notMem _ _ _ hz
  have hwv : w ≤ v := by
    intro z
    change w z ≤ v z
    by_cases hz : z ∈ closedBall x r
    · rw [hw z hz]
      obtain ⟨h₁, h₂⟩ := (hnear (hsub hz)).2
      refine max_le (hm.1.2 z) ?_
      unfold raised
      linarith [mul_nonneg hcp.le (sq_nonneg (dist z x))]
    · rw [hw' z hz]
      exact hm.1.2 z
  have hm' : w x ≤ h x := hm.2 ⟨hδ hb w hw hw', hwv⟩ x
  rw [hw x (mem_closedBall_self hrp.le)] at hm'
  have hq : raised q x c δ x ≤ h x := (le_max_right _ _).trans hm'
  simp only [raised, he, dist_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, sub_zero] at hq
  linarith

end KneserPoulsen
