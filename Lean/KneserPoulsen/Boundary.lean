module

public import KneserPoulsen.NoPositivePlane
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# §8.2. The boundary of the set of feasible obstacles

The compactness of the class at a fixed positive density is an input here.
All statements are made for continuous functions on a compact space.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- Obstacles above some member of the fixed class of heights. -/
def obstacles (C : Set C(X, ℝ)) : Set C(X, ℝ) :=
  {v | ∃ k ∈ C, ∀ θ, k θ ≤ v θ}

def boundaryHeights (C : Set C(X, ℝ)) : Set C(X, ℝ) := C ∩ frontier (obstacles C)

variable {C : Set C(X, ℝ)} {v s z : C(X, ℝ)}

omit [CompactSpace X] in
theorem isClosed_obstacles (hC : IsCompact C) : IsClosed (obstacles C) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  have h : ∀ᶠ u in 𝓝 v, ∀ k ∈ C, ∃ θ, u θ < k θ := by
    apply hC.eventually_forall_of_forall_eventually
    intro k hk
    have hmiss : ¬ ∀ θ, k θ ≤ v θ := fun h => hv ⟨k, hk, h⟩
    push Not at hmiss
    obtain ⟨θ, hθ⟩ := hmiss
    have h₁ : Continuous (fun p : C(X, ℝ) × C(X, ℝ) => p.1 θ) :=
      (continuous_eval_const θ).comp continuous_fst
    have h₂ : Continuous (fun p : C(X, ℝ) × C(X, ℝ) => p.2 θ) :=
      (continuous_eval_const θ).comp continuous_snd
    filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt hθ] with p hp
    exact ⟨θ, hp⟩
  apply mem_of_superset h
  rintro u hu ⟨k, hk, hku⟩
  obtain ⟨θ, hθ⟩ := hu k hk
  exact not_lt_of_ge (hku θ) hθ

theorem interior_obstacles_iff :
    v ∈ interior (obstacles C) ↔ ∃ k ∈ C, ∀ θ, k θ < v θ := by
  constructor
  · intro hv
    have ht : Tendsto (fun t : ℝ => v - t • (1 : C(X, ℝ))) (𝓝[>] 0) (𝓝 v) := by
      have hc : Continuous (fun t : ℝ => v - t • (1 : C(X, ℝ))) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t, ht', hpos⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hv)).and
      self_mem_nhdsWithin).exists
    obtain ⟨k, hk, hkt⟩ := ht'
    refine ⟨k, hk, fun θ => (hkt θ).trans_lt ?_⟩
    change v θ - t * 1 < v θ
    rw [mul_one]
    exact sub_lt_self _ hpos
  · rintro ⟨k, hk, hkv⟩
    have h : ∀ᶠ u in 𝓝 v, ∀ θ ∈ (univ : Set X), k θ < u θ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro θ _
      exact (k.continuous.comp continuous_snd).continuousAt.eventually_lt
        continuous_eval.continuousAt (hkv θ)
    exact mem_interior_iff_mem_nhds.mpr
      (h.mono fun _ hu => ⟨k, hk, fun θ => (hu θ (mem_univ _)).le⟩)

theorem boundaryHeights_iff : s ∈ boundaryHeights C ↔
    s ∈ C ∧ ¬ ∃ k ∈ C, ∀ θ, k θ < s θ := by
  rw [← interior_obstacles_iff, boundaryHeights, mem_inter_iff, frontier, Set.mem_sdiff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_closure ⟨s, h.1, fun _ => le_rfl⟩, h.2⟩⟩

theorem boundaryHeights_of_le (hv : v ∈ frontier (obstacles C)) (hs : s ∈ C)
    (hle : ∀ θ, s θ ≤ v θ) : s ∈ boundaryHeights C := by
  refine boundaryHeights_iff.mpr ⟨hs, ?_⟩
  rintro ⟨k, hk, hks⟩
  exact hv.2 (interior_obstacles_iff.mpr ⟨k, hk, fun θ => (hks θ).trans_le (hle θ)⟩)

omit [CompactSpace X] in
theorem isCompact_boundaryHeights (hC : IsCompact C) : IsCompact (boundaryHeights C) :=
  hC.inter_right isClosed_frontier

theorem boundaryHeights_nonempty (hC : IsCompact C) (hne : C.Nonempty) (θ : X) :
    (boundaryHeights C).Nonempty := by
  obtain ⟨s, hs, hmin⟩ := hC.exists_isMinOn hne
    (show Continuous (fun k : C(X, ℝ) => k θ) from continuous_eval_const θ).continuousOn
  refine ⟨s, boundaryHeights_iff.mpr ⟨hs, ?_⟩⟩
  rintro ⟨k, hk, hlt⟩
  exact not_lt_of_ge (hmin hk) (hlt θ)

theorem exists_boundary_minimum (hC : IsCompact C) (hne : C.Nonempty) (θ : X)
    {B : C(X, ℝ) → ℝ} (hB : ContinuousOn B C) :
    ∃ s ∈ boundaryHeights C, IsMinOn B (boundaryHeights C) s :=
  (isCompact_boundaryHeights hC).exists_isMinOn (boundaryHeights_nonempty hC hne θ)
    (hB.mono inter_subset_left)

theorem opposite_shifts (hs : s ∈ boundaryHeights C) (hz : ∀ θ, 0 < z θ)
    {t : ℝ} (ht : 0 < t) :
    s + t • z ∈ interior (obstacles C) ∧ s - t • z ∉ obstacles C := by
  refine ⟨interior_obstacles_iff.mpr ⟨s, hs.1, fun θ => lt_add_of_pos_right _ (mul_pos ht (hz θ))⟩,
    ?_⟩
  rintro ⟨k, hk, hle⟩
  exact (boundaryHeights_iff.mp hs).2
    ⟨k, hk, fun θ => (hle θ).trans_lt (sub_lt_self _ (mul_pos ht (hz θ)))⟩

end KneserPoulsen
