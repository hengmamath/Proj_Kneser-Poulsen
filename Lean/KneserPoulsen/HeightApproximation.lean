module

public import KneserPoulsen.HeightLevels

/-!
§§6.3 and 8.4. Smooth positive approximations in all sufficiently large levels.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

theorem approximate_level (hs : s ∈ closure P.admissible) {r : ℝ} (hr : 0 < r) :
    ∃ f : C(Sphere n, ℝ), dist f s < r ∧ ∀ᶠ k in atTop, f ∈ P.strictClass (P.level k) := by
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hs _ hr
  have hc : Continuous (fun t : ℝ => dist (w + t • P.z) s) := by fun_prop
  have ha : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), dist (w + t • P.z) s < r :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa [dist_comm] using hd))
  obtain ⟨t, ht, ht'⟩ := (ha.and self_mem_nhdsWithin).exists
  have hp := P.shift_strict hw ht'
  refine ⟨_, ht, ?_⟩
  filter_upwards [P.tendsto_level.eventually (gt_mem_nhds (P.strictClass_floor hp).1)] with k hk
  exact P.strictClass_of_lt hp (P.level_pos k).le hk

theorem approximate (hs : s ∈ closure P.admissible) (r : ℝ) (hr : 0 < r) :
    ∃ f : C(Sphere n, ℝ), dist f s < r ∧ ∀ᶠ k in atTop, f ∈ P.closedClass (P.level k) := by
  obtain ⟨w, hw, he⟩ := P.approximate_level hs hr
  exact ⟨_, hw, he.mono fun _ h => subset_closure (P.strictClass_subset _ h)⟩

theorem level_subset (k : ℕ) : P.closedClass (P.level k) ⊆ closure P.admissible :=
  P.closedClass_anti (P.level_pos k).le

end SmoothShifts

open Flat
namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
  (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem controls_norm : UpperBoundControlsNorm (closure (hu.model hp hg hn).admissible) :=
  fun _ hs _ hM => hu.closed_norm_bound hp hg hn hs hM

theorem compact_below (M : ℝ) :
    IsCompact {s ∈ closure (hu.model hp hg hn).admissible | ∀ x, s x ≤ M} :=
  (hu.controls_norm hp hg hn).compact_below (fun r _ => hu.bounded_compact hp hg hn r) M

theorem level_norm_bound :
    let P := hu.model hp hg hn
    ∃ K : ℝ, ∀ k, ∀ s ∈ P.closedClass (P.level k),
      ‖s‖ ≤ K * P.level k ^ ((-1:ℝ) / ((n:ℝ) + 1)) := by
  let P := hu.model hp hg hn
  exact norm_bound_of_maximum_test P.level_pos (hu.model_maximumTest hp hg hn P.level_pos)
    P.level_subset (hu.controls_norm hp hg hn)

theorem level_compact (k : ℕ) :
    let P := hu.model hp hg hn
    IsCompact (P.closedClass (P.level k)) := by
  let P := hu.model hp hg hn
  obtain ⟨K, h⟩ := hu.level_norm_bound hp hg hn
  exact compact_of_bounded_heights
    (fun r _ => hu.closedClass_compact_ball hp hg hn (P.level_pos k).le r) (h k)

end StrictSupport
end KneserPoulsen
