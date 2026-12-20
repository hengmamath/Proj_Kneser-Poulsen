module

public import KneserPoulsen.HeightValue
public import KneserPoulsen.Hyperbolic
import Mathlib.Tactic.Linarith

/-!
# §9.1. Continuity of the truncated value

For the lower bound we use compactness of the set of low-cost heights
below a common ceiling. All of them violate the obstacle somewhere, and
the violation persists uniformly under small changes of observer. For the
upper bound one strict competitor suffices.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ}

namespace AdmissibleHeights

variable {E : Type} [TopologicalSpace E] (P : AdmissibleHeights n)
    {X : E → Sphere n → ℝ}

private theorem continuous_slice (hX : Continuous (Function.uncurry X)) (v : E) :
    Continuous (X v) := hX.comp (continuous_const.prodMk continuous_id)

private theorem strict_persists (hX : Continuous (Function.uncurry X)) {v : E}
    {s : C(Sphere n, ℝ)} (hs : ∀ θ, s θ < X v θ) :
    ∀ᶠ v' in 𝓝 v, ∀ θ, s θ < X v' θ := by
  have h : ∀ᶠ v' in 𝓝 v, ∀ θ ∈ (univ : Set (Sphere n)), s θ < X v' θ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro θ _
    exact ((s.continuous.comp continuous_snd).continuousAt.eventually_lt
      hX.continuousAt (hs θ))
  exact h.mono fun _ h' θ => h' θ (mem_univ _)

theorem upperSemicontinuous_value (hX : Continuous (Function.uncurry X)) :
    UpperSemicontinuous (fun v => P.value (X v)) := by
  intro v c hc
  by_cases h : P.value (X v) < 1
  · obtain ⟨s, hs, hstrict, hcost⟩ := P.strict_competitor (continuous_slice hX v) h hc
    filter_upwards [strict_persists hX hstrict] with v' hv'
    exact (P.value_le (continuous_slice hX v') ⟨hs, fun θ => (hv' θ).le⟩).trans_lt hcost
  exact Eventually.of_forall fun v' =>
    (P.value_le_one (continuous_slice hX v')).trans_lt ((le_of_not_gt h).trans_lt hc)

theorem lowerSemicontinuous_value (hX : Continuous (Function.uncurry X)) :
    LowerSemicontinuous (fun v => P.value (X v)) := by
  intro v c hc
  obtain ⟨M, hM⟩ := (isCompact_univ.image (continuous_slice hX v)).bddAbove
  have hb : ∀ᶠ v' in 𝓝 v, ∀ θ ∈ (univ : Set (Sphere n)), X v' θ < M + 1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro θ hθ
    exact hX.continuousAt.eventually (gt_mem_nhds
      ((hM (mem_image_of_mem (X v) hθ)).trans_lt (lt_add_one _)))
  let K := {s ∈ P.admissible | ∀ θ, s θ ≤ M + 1}
  have hk : IsCompact K := P.compact _
  have hbcont : ContinuousOn P.B K := P.continuous.mono (fun _ h => h.1)
  have ht : IsCompact (K ∩ P.B ⁻¹' Iic c) :=
    hk.of_isClosed_subset (hbcont.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic)
      inter_subset_left
  have hbad : ∀ᶠ v' in 𝓝 v, ∀ s ∈ K ∩ P.B ⁻¹' Iic c, ∃ θ, X v' θ < s θ := by
    apply ht.eventually_forall_of_forall_eventually
    intro s hs
    have hnot : ¬ ∀ θ, s θ ≤ X v θ := by
      intro hfeas
      have hle := P.value_le (continuous_slice hX v) (s := s) ⟨hs.1.1, hfeas⟩
      exact not_lt_of_ge (hle.trans (show P.B s ≤ c from hs.2)) hc
    push Not at hnot
    obtain ⟨θ, hθ⟩ := hnot
    have h₁ : Continuous (fun z : E × C(Sphere n, ℝ) => X z.1 θ) :=
      hX.comp (continuous_fst.prodMk continuous_const)
    have h₂ : Continuous (fun z : E × C(Sphere n, ℝ) => z.2 θ) :=
      (continuous_eval_const θ).comp continuous_snd
    filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt hθ] with z hz
    exact ⟨θ, hz⟩
  filter_upwards [hbad, hb] with v' hmiss hupper
  by_contra! hle
  have hv : P.value (X v') < 1 :=
    lt_of_le_of_lt hle (lt_of_lt_of_le hc (P.value_le_one (continuous_slice hX v)))
  obtain ⟨s, hs, he⟩ := P.value_attained (continuous_slice hX v') hv
  have hmem : s ∈ K ∩ P.B ⁻¹' Iic c :=
    ⟨⟨hs.1, fun θ => (hs.2 θ).trans (hupper θ (mem_univ _)).le⟩, he.trans_le hle⟩
  obtain ⟨θ, hθ⟩ := hmiss s hmem
  exact not_lt_of_ge (hs.2 θ) hθ

theorem continuous_value (hX : Continuous (Function.uncurry X)) :
    Continuous (fun v => P.value (X v)) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨P.lowerSemicontinuous_value hX, P.upperSemicontinuous_value hX⟩

end AdmissibleHeights

namespace Hyperbolic

def obstacle (a : Sphere n → ℝ) (Q : Sphere n → EuclideanSpace ℝ (Fin (n + 1)))
    (v : EuclideanSpace ℝ (Fin (n + 1))) (θ : Sphere n) : ℝ :=
  κ v * a θ - ⟪v, Q θ⟫

theorem continuous_obstacle {a : Sphere n → ℝ} {Q : Sphere n → EuclideanSpace ℝ (Fin (n + 1))}
    (ha : Continuous a) (hq : Continuous Q) : Continuous (Function.uncurry (obstacle a Q)) :=
  ((continuous_κ.comp continuous_fst).mul (ha.comp continuous_snd)).sub
    (continuous_fst.inner (hq.comp continuous_snd))

theorem obstacle_zero (a : Sphere n → ℝ) (Q : Sphere n → EuclideanSpace ℝ (Fin (n + 1))) :
    obstacle a Q 0 = a := by funext θ; simp [obstacle, κ_zero]

end Hyperbolic
end KneserPoulsen
