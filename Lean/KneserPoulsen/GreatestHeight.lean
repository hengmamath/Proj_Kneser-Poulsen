module

public import KneserPoulsen.LowerMinimum
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §6.1. A greatest height below a continuous obstacle

The upper cones of the feasible heights constitute a directed family of
closed sets. Restricting to heights above one feasible competitor makes
each set compact. This replaces the auxiliary integral maximization.
-/

public section
open Set Metric

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {A : Set C(X, ℝ)} {k v : C(X, ℝ)}

omit [CompactSpace X] in
theorem isClosed_heights_above (k : C(X, ℝ)) : IsClosed (Ici k) := by
  change IsClosed {s : C(X, ℝ) | ∀ x, k x ≤ s x}
  rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval_const x)

theorem compact_heights_between (hc : ∀ r : ℝ, 0 < r → IsCompact (A ∩ closedBall 0 r))
    (k v : C(X, ℝ)) : IsCompact (A ∩ Icc k v) := by
  have he : A ∩ Icc k v = (A ∩ closedBall 0 (‖k‖ + ‖v‖ + 1)) ∩ Icc k v := by
    ext s
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [mem_closedBall, dist_zero_right]
    refine (s.norm_le (by positivity)).mpr fun x => ?_
    have hk := k.norm_coe_le_norm x
    have hv := v.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hk hv ⊢
    have h₁ : k x ≤ s x := h.2.1 x
    have h₂ : s x ≤ v x := h.2.2 x
    exact abs_le.mpr ⟨by linarith [ (abs_le.mp hk).1, norm_nonneg v],
      by linarith [ (abs_le.mp hv).2, norm_nonneg k]⟩
  rw [he]
  exact (hc _ (by positivity)).inter_right
    ((isClosed_heights_above k).inter (isClosed_heights_below v))

theorem exists_greatest_below (hc : ∀ r : ℝ, 0 < r → IsCompact (A ∩ closedBall 0 r))
    (hmax : ∀ u ∈ A, ∀ w ∈ A, u ⊔ w ∈ A) (hk : k ∈ A) (hkv : k ≤ v) :
    ∃ h, IsGreatest (A ∩ Iic v) h := by
  let S := A ∩ Iic v
  let k' : S := ⟨k, hk, hkv⟩
  have : Nonempty S := ⟨k'⟩
  let F := fun u : S => A ∩ Icc (k ⊔ u.val) v
  have hdir : Directed (fun a b => a ⊇ b) F := by
    intro i j
    let w : S := ⟨i.val ⊔ j.val, hmax _ i.property.1 _ j.property.1,
      sup_le (show i.val ≤ v from i.property.2) (show j.val ≤ v from j.property.2)⟩
    refine ⟨w, inter_subset_inter_right _ (Icc_subset_Icc ?_ le_rfl),
      inter_subset_inter_right _ (Icc_subset_Icc ?_ le_rfl)⟩
    · exact sup_le_sup_left le_sup_left _
    · exact sup_le_sup_left le_sup_right _
  have hne (i : S) : (F i).Nonempty :=
    ⟨_, hmax k hk i.val i.property.1, le_rfl, sup_le hkv (show i.val ≤ v from i.property.2)⟩
  have hcomp (i : S) : IsCompact (F i) := compact_heights_between hc _ _
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hdir hne hcomp (fun i => (hcomp i).isClosed)
  have hmem := mem_iInter.mp hh k'
  exact ⟨h, ⟨hmem.1, hmem.2.2⟩, fun u hu => le_sup_right.trans (mem_iInter.mp hh ⟨u, hu⟩).2.1⟩

end KneserPoulsen
