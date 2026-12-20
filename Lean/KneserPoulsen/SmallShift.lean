module

public import KneserPoulsen.EdgeProjection
import Mathlib.Tactic.Linarith

/-!
# §8.4. From positive lower bounds to zero

Use a short fixed segment before choosing the density bound. Joint continuity
at the zero shift and zero density makes all costs on this segment small.
This avoids choosing first entry parameters for the entire sequence.
-/

public section
open Set Filter
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {s z : C(X, ℝ)}

theorem boundary_on_segment {K : Set C(X, ℝ)} (hK : IsClosed K) (hs : s ∉ interior K)
    {δ : ℝ} (hδ : 0 < δ) (h : s + δ • z ∈ interior K) :
    ∃ t ∈ Icc (0 : ℝ) δ, s + t • z ∈ frontier K := by
  by_cases hm : s ∈ K
  · refine ⟨0, ⟨le_rfl, hδ.le⟩, ?_⟩
    rw [zero_smul, add_zero, hK.frontier_eq]
    exact ⟨hm, hs⟩
  let g := fun t : ℝ => s + t • z
  have hg : Continuous g := by unfold g; fun_prop
  have hc : IsPreconnected (g '' Icc 0 δ) := isPreconnected_Icc.image g hg.continuousOn
  have hi : (g '' Icc 0 δ ∩ interior K).Nonempty :=
    ⟨_, mem_image_of_mem g ⟨hδ.le, le_rfl⟩, h⟩
  have ho : (g '' Icc 0 δ ∩ Kᶜ).Nonempty :=
    ⟨s, ⟨0, ⟨le_rfl, hδ.le⟩, by simp [g]⟩, hm⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hfront⟩ := connected_crossing hc hK hi ho
  exact ⟨t, ht, hfront⟩

/-- The correction ε times the integral is continuous along the fixed ray
at density zero. Only continuity of the uncorrected cost on that ray is used. -/
theorem shifted_cost_limit {B : C(X, ℝ) → ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {J : C(X, ℝ) → ℝ} (hJ : Continuous J)
    (hB : Tendsto (fun t : ℝ => B (s + t • z)) (𝓝[≥] 0) (𝓝 (B s))) :
    Tendsto (fun p : ℕ × ℝ => B (s + p.2 • z) + ε p.1 * J (s + p.2 • z))
      (atTop ×ˢ 𝓝[≥] 0) (𝓝 (B s)) := by
  have hj : Tendsto (fun t : ℝ => J (s + t • z)) (𝓝[≥] 0) (𝓝 (J s)) := by
    have hc : Continuous (fun t : ℝ => J (s + t • z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
  have h := (hB.comp (tendsto_snd (f := (atTop : Filter ℕ)))).add
    ((hε.comp tendsto_fst).mul (hj.comp tendsto_snd))
  rw [zero_mul, add_zero] at h
  exact h

/-- At density zero a cost strictly below one forces a strictly lower
competitor, assuming the threshold at positive density and the stated
approximation and projection properties. -/
theorem below_of_threshold {A : Set C(X, ℝ)} {B : C(X, ℝ) → ℝ}
    {C : ℕ → Set C(X, ℝ)} {Bε : ℕ → C(X, ℝ) → ℝ}
    (hC : ∀ k, IsCompact (C k)) (hsub : ∀ k, C k ⊆ A) (hcost : B s < 1)
    (hentry : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, s + δ • z ∈ interior (obstacles (C k)))
    (hlim : Tendsto (fun p : ℕ × ℝ => Bε p.1 (s + p.2 • z))
      (atTop ×ˢ 𝓝[≥] 0) (𝓝 (B s)))
    (hproj : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝[≥] 0,
      s + p.2 • z ∈ frontier (obstacles (C p.1)) →
      ProjectedBelow (C p.1) (Bε p.1) (s + p.2 • z) (Bε p.1 (s + p.2 • z)))
    (hthreshold : ∀ b : ℝ, b < 1 → ∀ᶠ k in atTop,
      ∀ x ∈ boundaryHeights (C k), b ≤ Bε k x) :
    ∃ t ∈ A, ∀ θ, t θ < s θ := by
  by_contra hno
  obtain ⟨b, hb, hb'⟩ := exists_between hcost
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.mp
    ((hlim.eventually (gt_mem_nhds hb)).and hproj)
  obtain ⟨δ, hδ, hδV⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hV
  obtain ⟨k, hk, hth, hin⟩ := ((show ∀ᶠ k in atTop, k ∈ U from hU).and
    ((hthreshold b hb').and (hentry δ hδ))).exists
  have hout : s ∉ interior (obstacles (C k)) := by
    intro hs
    obtain ⟨x, hx, hxs⟩ := interior_obstacles_iff.mp hs
    exact hno ⟨x, hsub k hx, hxs⟩
  obtain ⟨t, ht, hfront⟩ := boundary_on_segment (isClosed_obstacles (hC k)) hout hδ hin
  have hpair := hUV (show (k, t) ∈ U ×ˢ V from ⟨hk, hδV ht⟩)
  obtain ⟨x, hx, hle, hx'⟩ := hpair.2 hfront
  exact not_lt_of_ge (hth x (boundaryHeights_of_le hfront hx hle))
    (hx'.trans_lt hpair.1)

end KneserPoulsen
