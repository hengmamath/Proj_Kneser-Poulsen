module

public import KneserPoulsen.CapFraction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# §9.1. The truncated value below a moving obstacle

The feasible set may be empty. Inserting the candidate value one before
taking the infimum implements truncation in ordinary real numbers.
Compactness below a common ceiling, continuity on admissible heights,
the boundary threshold and the single-cap estimate are kept explicit.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KneserPoulsen

structure AdmissibleHeights (n : ℕ) where
  admissible : Set C(Sphere n, ℝ)
  B : C(Sphere n, ℝ) → ℝ
  convex : Convex ℝ admissible
  compact : ∀ M : ℝ, IsCompact {s ∈ admissible | ∀ θ, s θ ≤ M}
  continuous : ContinuousOn B admissible
  below : ∀ s ∈ admissible, B s < 1 → ∃ k ∈ admissible, ∀ θ, k θ < s θ
  single_cap : ∀ s ∈ admissible, ∀ θ, capFraction n (s θ) ≤ B s

namespace AdmissibleHeights

variable {n : ℕ} (P : AdmissibleHeights n)

def feasible (X : Sphere n → ℝ) : Set C(Sphere n, ℝ) :=
  {s ∈ P.admissible | ∀ θ, s θ ≤ X θ}

def value (X : Sphere n → ℝ) : ℝ := sInf (insert 1 (P.B '' P.feasible X))

variable {X : Sphere n → ℝ}

theorem feasible_compact (hX : Continuous X) : IsCompact (P.feasible X) := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hX).bddAbove
  have he : P.feasible X = {s ∈ P.admissible | ∀ θ, s θ ≤ M} ∩
      ⋂ θ, {s : C(Sphere n, ℝ) | s θ ≤ X θ} := by
    ext s
    simp only [feasible, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.1, fun θ => (h.2 θ).trans (hM (mem_image_of_mem X (mem_univ θ)))⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact (P.compact M).inter_right (isClosed_iInter fun θ =>
    isClosed_le (continuous_eval_const θ) continuous_const)

theorem value_isLeast (hX : Continuous X) :
    IsLeast (insert 1 (P.B '' P.feasible X)) (P.value X) := by
  have h := (P.feasible_compact hX).image_of_continuousOn
    (P.continuous.mono (show P.feasible X ⊆ P.admissible from fun _ h => h.1))
  exact (h.insert 1).isLeast_sInf (insert_nonempty _ _)

theorem value_le_one (hX : Continuous X) : P.value X ≤ 1 :=
  (P.value_isLeast hX).2 (mem_insert _ _)

theorem value_le (hX : Continuous X) {s : C(Sphere n, ℝ)} (hs : s ∈ P.feasible X) :
    P.value X ≤ P.B s :=
  (P.value_isLeast hX).2 (mem_insert_of_mem _ (mem_image_of_mem _ hs))

theorem value_attained (hX : Continuous X) (h : P.value X < 1) :
    ∃ s ∈ P.feasible X, P.B s = P.value X :=
  (mem_insert_iff.mp (P.value_isLeast hX).1).resolve_left h.ne

theorem fraction_le_value (hn : 0 < n) (hX : Continuous X) (θ : Sphere n) :
    capFraction n (X θ) ≤ P.value X := by
  rcases (P.value_le_one hX).lt_or_eq with h | h
  · obtain ⟨s, hs, he⟩ := P.value_attained hX h
    exact ((capFraction_antitone hn (hs.2 θ)).trans (P.single_cap s hs.1 θ)).trans_eq he
  exact (capFraction_le_one hn _).trans_eq h.symm

/-- Strict comparison below one gives a strict feasible height below any
larger target value by a convex mixture with arbitrarily small weight. -/
theorem strict_competitor (hX : Continuous X) (h : P.value X < 1)
    {c : ℝ} (hc : P.value X < c) :
    ∃ t ∈ P.admissible, (∀ θ, t θ < X θ) ∧ P.B t < c := by
  obtain ⟨s, hs, he⟩ := P.value_attained hX h
  obtain ⟨k, hk, hks⟩ := P.below s hs.1 (he.trans_lt h)
  let u := fun t : ℝ => (1 - t) • s + t • k
  have hu : Continuous u := by unfold u; fun_prop
  have hu0 : u 0 = s := by simp [u]
  have hf : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[P.admissible] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hu0]
      exact hu.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact P.convex hs.1 hk (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
  have hb := (P.continuous s hs.1).tendsto.comp hf
  obtain ⟨t, hval, hmem, ht⟩ := ((hb.eventually (gt_mem_nhds (he.trans_lt hc))).and
    ((tendsto_nhdsWithin_iff.mp hf).2.and self_mem_nhdsWithin)).exists
  refine ⟨u t, hmem, ?_, hval⟩
  intro θ
  change (1 - t) * s θ + t * k θ < X θ
  have hpos : 0 < t := ht
  nlinarith [hks θ, hs.2 θ]

end AdmissibleHeights
end KneserPoulsen
