module

public import KneserPoulsen.Rigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §11.1. Extension into a closed hemisphere

Compactness upgrades the one-point lemma from finite constraints to arbitrary
ones. A maximal graph then gives an extension on the whole sphere. This replaces
the countable dense subset and completion argument in the manuscript.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ}

/-- Move from the closed unit ball to the sphere in the hemisphere direction. -/
theorem lift_to_hemisphere (e : Sphere n)
    (w : EuclideanSpace ℝ (Fin (n+1))) (hw : ‖w‖ ≤ 1) :
    ∃ y : Sphere n, 0 ≤ ⟪y.val, e.val⟫ ∧
      ∀ z : Sphere n, 0 ≤ ⟪z.val, e.val⟫ → ⟪z.val, w⟫ ≤ ⟪z.val, y.val⟫ := by
  let a := ⟪w, e.val⟫
  let t := Real.sqrt (a ^ 2 + 1 - ‖w‖ ^ 2) - a
  have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))
  have he : ‖w + t • e.val‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
    have hr := Real.sq_sqrt (show 0 ≤ a ^ 2 + 1 - ‖w‖ ^ 2 by nlinarith [sq_nonneg a])
    change ‖w‖ ^ 2 + 2 * (t * a) + t ^ 2 = 1 ^ 2
    unfold t
    nlinarith
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr he⟩, ?_, ?_⟩
  · change 0 ≤ ⟪w + t • e.val, e.val⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, mul_one]
    change 0 ≤ a + t
    unfold t
    linarith [Real.sqrt_nonneg (a ^ 2 + 1 - ‖w‖ ^ 2)]
  · intro z hz
    change ⟪z.val, w⟫ ≤ ⟪z.val, w + t • e.val⟫
    rw [inner_add_right, real_inner_smul_right]
    exact le_add_of_nonneg_right (mul_nonneg ht hz)

/-- Arbitrarily many constraints, by the finite intersection property. -/
theorem extend_point {ι : Type} (p q : ι → Sphere n)
    (hpq : ∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫)
    (e : Sphere n) (he : ∀ i, 0 ≤ ⟪(q i).val, e.val⟫) (x : Sphere n) :
    ∃ y : Sphere n, 0 ≤ ⟪y.val, e.val⟫ ∧
      ∀ i, ⟪(p i).val, x.val⟫ ≤ ⟪(q i).val, y.val⟫ := by
  let C (i : ι) := {w : EuclideanSpace ℝ (Fin (n+1)) | ⟪(p i).val, x.val⟫ ≤ ⟪(q i).val, w⟫}
  have hc : ∀ i, IsClosed (C i) :=
    fun i => isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hf : ∀ s : Finset ι, (closedBall 0 1 ∩ ⋂ i ∈ s, C i).Nonempty := by
    intro s
    obtain ⟨w, hw, h⟩ := extend_to_ball (fun i : s => (p i.val).val)
      (fun i : s => (q i.val).val) (fun i j => hpq i.val j.val) x.val (by simp)
    exact ⟨w, mem_closedBall_zero_iff.mpr hw, mem_iInter₂.mpr fun i hi => h ⟨i, hi⟩⟩
  obtain ⟨w, hw, h⟩ := (isCompact_closedBall _ _).inter_iInter_nonempty C hc hf
  obtain ⟨y, hy, hxy⟩ := lift_to_hemisphere e w (mem_closedBall_zero_iff.mp hw)
  exact ⟨y, hy, fun i => le_trans (mem_iInter.mp h i) (hxy (q i) (he i))⟩

/-- A partial graph. The pairwise condition forces single-valuedness. -/
private def compatible (e : Sphere n) (G : Set (Sphere n × Sphere n)) : Prop :=
  (∀ a ∈ G, 0 ≤ ⟪a.2.val, e.val⟫) ∧
  (∀ a ∈ G, ∀ b ∈ G, ⟪a.1.val, b.1.val⟫ ≤ ⟪a.2.val, b.2.val⟫)

private theorem compatible_chain (e : Sphere n) (c : Set (Set (Sphere n × Sphere n)))
    (hc : ∀ G ∈ c, compatible e G) (hchain : IsChain (· ⊆ ·) c) : compatible e (⋃₀ c) := by
  constructor
  · intro a ha
    obtain ⟨G, hG, haG⟩ := mem_sUnion.mp ha
    exact (hc G hG).1 a haG
  · intro a ha b hb
    obtain ⟨G, hG, haG⟩ := mem_sUnion.mp ha
    obtain ⟨H, hH, hbH⟩ := mem_sUnion.mp hb
    obtain ⟨K, hK, hGK, hHK⟩ := hchain.directedOn G hG H hH
    exact (hc K hK).2 _ (hGK haG) _ (hHK hbH)

private theorem compatible_total (e : Sphere n) {G : Set (Sphere n × Sphere n)}
    (hG : Maximal (compatible e) G) (x : Sphere n) : ∃ y, (x, y) ∈ G := by
  obtain ⟨y, hy, hxy⟩ := extend_point (fun a : G => a.val.1) (fun a : G => a.val.2)
    (fun a b => hG.1.2 _ a.property _ b.property) e (fun a => hG.1.1 _ a.property) x
  have hnew : compatible e (insert (x,y) G) := by
    constructor
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact hy
      · exact hG.1.1 _ ha
    · intro a ha b hb
      rcases mem_insert_iff.mp ha with rfl | ha <;> rcases mem_insert_iff.mp hb with rfl | hb
      · simp [real_inner_self_eq_norm_sq]
      · rw [real_inner_comm, real_inner_comm y.val]
        exact hxy ⟨b, hb⟩
      · exact hxy ⟨a, ha⟩
      · exact hG.1.2 _ ha _ hb
  exact ⟨y, hG.le_of_ge hnew (subset_insert _ _) (mem_insert _ _)⟩

/-- Exact 1-Lipschitz extension into a prescribed closed hemisphere. -/
theorem hemisphere_extension {ι : Type} (p q : ι → Sphere n)
    (hpq : ∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫)
    (e : Sphere n) (he : ∀ i, 0 ≤ ⟪(q i).val, e.val⟫) :
    ∃ f : Sphere n → Sphere n, LipschitzWith 1 f ∧ (∀ i, f (p i) = q i) ∧
      ∀ x, 0 ≤ ⟪(f x).val, e.val⟫ := by
  let G₀ := range (fun i => (p i, q i))
  have h₀ : compatible e G₀ := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact he i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hpq i j
  obtain ⟨G, hsub, hG⟩ := zorn_subset_nonempty {G | compatible e G}
    (fun c hc hchain _ => ⟨⋃₀ c, compatible_chain e c (fun _ h => hc h) hchain,
      fun _ h => subset_sUnion_of_mem h⟩) G₀ h₀
  choose f hf using compatible_total e (G := G) hG
  have hd : ∀ x y, dist (f x) (f y) ≤ dist x y :=
    fun x y => (gram_iff_dist x y _ _).mp (hG.1.2 _ (hf x) _ (hf y))
  refine ⟨f, LipschitzWith.of_dist_le_mul (by simpa using hd), ?_, fun x => hG.1.1 _ (hf x)⟩
  intro i
  have hi := (gram_iff_dist (p i) (p i) (f (p i)) (q i)).mp
    (hG.1.2 _ (hf (p i)) _ (hsub (mem_range_self i)))
  exact dist_le_zero.mp (by simpa using hi)

end KneserPoulsen
