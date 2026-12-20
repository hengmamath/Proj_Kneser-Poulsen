module

public import KneserPoulsen.RelaxedHeights

/-!
Return a relaxed class to the original cone by one common ambient translation.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


theorem relaxJet_change (B : Matrix (Fin n) (Fin n) ℝ) (u : HeightJet n) (t : ℝ) :
    ‖jetPair B u - jetPair B (relaxJet u t)‖ ≤ |t| * ‖Bᴴ * B‖ := by
  let w : HeightJet n := (0,t • (identityDirection n).1)
  have he : relaxJet u t = u + w := by
    refine Prod.ext ?_ rfl
    change u.1 = u.1 + 0
    rw [add_zero]
  have hm : (jetMatrix B w).val = t • (Bᴴ * B) := by
    change Bᴴ * (t • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (0 : FirstJet n) 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) * B = _
    simp
  rw [norm_sub_rev,he]
  refine (jetPair_change u w B).trans ?_
  change max ‖(jetMatrix B w).val‖ ‖(0 : FirstJet n)‖ ≤ _
  rw [hm, norm_smul, Real.norm_eq_abs, norm_zero]
  exact max_le le_rfl (by positivity)

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

def RegularFrames : Prop :=
  ∃ K : Set (Matrix (Fin n) (Fin n) ℝ × ℝ), IsCompact K ∧
    (∀ p ∈ K, IsUnit p.1 ∧ 0 < p.2) ∧ ∀ x, (P.frame x,P.γ x) ∈ K

theorem RegularFrames.unit {P : SmoothShifts n} (h : P.RegularFrames) (x : Sphere n) :
    IsUnit (P.frame x) := by
  obtain ⟨_,_,hu,hx⟩ := h
  exact (hu _ (hx x)).1

theorem RegularFrames.bound {P : SmoothShifts n} (h : P.RegularFrames) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖(P.frame x)ᴴ * P.frame x‖ ≤ K := by
  obtain ⟨S,hS,_,hx⟩ := h
  have h : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × ℝ => p.1ᴴ * p.1) :=
    continuous_fst.matrix_conjTranspose.matrix_mul continuous_fst
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn h.continuousOn
  exact ⟨|K|+1,by positivity,fun x => (hK _ (hx x)).trans
    ((le_abs_self _).trans (lt_add_one _).le)⟩

theorem relaxed_restore (hf : P.RegularFrames) (hε : 0 ≤ ε) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ P.relaxedSmooth ε t, s + r • P.z ∈ P.admissible := by
  obtain ⟨K,hK,hb⟩ := hf.bound
  have hL : 0 ≤ P.lengthBound := norm_nonneg _
  let r := 2 * P.lengthBound * (2*(|t| * K)) + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  intro s hs
  refine P.strictClass_subset 0 ⟨P.translate _ hs.1 _ hr.le,fun x => ?_⟩
  rw [strict_zero_iff, P.shift_jet _ hs.1 _ hr.le]
  have hb' := (relaxJet_change (P.frame x) (P.jet s x) t).trans
    (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
  have hg := add_identity_after_change P.dimension
    (zeroFloor_iff.mp ((P.relaxedSmooth_floor hε hs).2 x)) hb'
  have hpos : 0 ≤ 2 * (|t| * K) := by positivity
  have h := add_mem_interior_Γ le_rfl hg (forward_cone P.dimension (P.jet s x)
    (P.ambient x) (P.length_le x) hpos
    (show 2 * P.lengthBound * (2 * (|t| * K)) < r from lt_add_one _))
  rwa [add_sub_cancel] at h

theorem relaxed_translated (hf : P.RegularFrames) (hε : 0 ≤ ε) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ P.relaxedClass ε t ⊆ P.translated r := by
  obtain ⟨r,hr,he⟩ := P.relaxed_restore hf hε t
  refine ⟨r,hr, ?_⟩
  have hc : Continuous (fun f : C(Sphere n, ℝ) => f + r • P.z) :=
    continuous_id.add continuous_const
  exact MapsTo.closure (f := fun f => f + r • P.z) (fun _ hs => he _ hs) hc

end SmoothShifts
end KneserPoulsen
