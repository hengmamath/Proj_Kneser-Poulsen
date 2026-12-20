module

public import KneserPoulsen.GraphComparison
import Mathlib.Tactic.Linarith

/-!
# §§6.2 and 8.2. Projecting below a relaxed obstacle

The graph input is for one solution path. In passing to a boundary
obstacle, the lower competitor need not have a margin. The strictly
feasible mixture is taken after raising the obstacle.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {k v z : C(X, ℝ)} {C : Set C(X, ℝ)} {B : C(X, ℝ) → ℝ}

/-- The local graph and variation inputs for a single application of
Proposition 6.1 with a feasible endpoint. The graph type may include a
finite chart label. No order of the two costs is assumed. -/
def ProjectionData (C : Set C(X, ℝ)) (B : C(X, ℝ) → ℝ) (k v : C(X, ℝ)) : Prop :=
  ∃ P : RelaxedPath k v, P.A P.a = C ∧ v ∈ P.A P.b ∧
    ∃ (Y : Type) (_ : MeasurableSpace Y), Nonempty (GraphVariation P B Y)

theorem ProjectionData.project [BorelSpace X] (h : ProjectionData C B k v) :
    ∃ w ∈ C, (∀ θ, k θ ≤ w θ) ∧ (∀ θ, w θ ≤ v θ) ∧ B w ≤ B v := by
  obtain ⟨P, rfl, hv, Y, m, ⟨Q⟩⟩ := h
  exact Q.projection hv

omit [MeasurableSpace X] in
theorem mix_below_raised (hkv : k ≤ v) (z : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r) • k + r • z ≤ v + δ • (1 : C(X, ℝ)) := by
  have ht : Tendsto (fun r : ℝ => (1 - r) • k + r • z) (𝓝[>] 0) (𝓝 k) := by
    have hc : Continuous (fun r : ℝ => (1 - r) • k + r • z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r, hr, hd⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (ht.eventually (ball_mem_nhds _ hδ))).exists
  refine ⟨r, hr, fun x => ?_⟩
  have he := (ContinuousMap.dist_apply_le_dist (f := (1 - r) • k + r • z) (g := k) x).trans_lt hd
  rw [Real.dist_eq] at he
  change ((1 - r) • k + r • z) x ≤ v x + δ * 1
  linarith [(abs_lt.mp he).2, show k x ≤ v x from hkv x]

def BoundaryInput (C : Set C(X, ℝ)) (B : C(X, ℝ) → ℝ) (z v : C(X, ℝ)) : Prop :=
  Tendsto (fun δ : ℝ => B (v + δ • (1 : C(X, ℝ)))) (𝓝[>] 0) (𝓝 (B v)) ∧
  ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k ∈ C, ∀ r ∈ Ioo (0 : ℝ) 1,
    (1 - r) • k + r • z ≤ v + δ • (1 : C(X, ℝ)) →
      ProjectionData C B ((1 - r) • k + r • z) (v + δ • (1 : C(X, ℝ)))

theorem BoundaryInput.project [BorelSpace X] (h : BoundaryInput C B z v)
    (hc : IsCompact C) (hb : ContinuousOn B C) (hv : v ∈ frontier (obstacles C)) :
    ProjectedBelow C B v (B v) := by
  have hm : v ∈ obstacles C := (isClosed_obstacles hc).closure_eq ▸ hv.1
  obtain ⟨k, hk, hkv⟩ := hm
  have hproj : ∀ᶠ δ : ℝ in 𝓝[>] 0, ProjectedBelow C B (v + δ • (1 : C(X, ℝ)))
      (B (v + δ • (1 : C(X, ℝ)))) := by
    filter_upwards [self_mem_nhdsWithin, h.2] with δ hδ hd
    obtain ⟨r, hr, hle⟩ := mix_below_raised hkv z hδ
    obtain ⟨w, hw, _, hwv, hbw⟩ := (hd k hk r hr hle).project
    exact ⟨w, hw, hwv, hbw⟩
  obtain ⟨w, hw, hwv, hbw⟩ := edge_projection hc hb hv h.1 hproj
  exact ⟨w, hw.1, hwv, hbw⟩

end KneserPoulsen
