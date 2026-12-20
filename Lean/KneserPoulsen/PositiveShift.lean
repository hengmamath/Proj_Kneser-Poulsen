module

public import KneserPoulsen.UniformMargin

/-!
# The positive height direction in Sections 4.1 and 7.2

The two ambient identities at the distinguished height make its matrix
a scalar identity with scalar equal to its jet length. This suffices for
both strict admissibility and monotonicity of the numerator.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}

theorem norm_lt_jetLength (x : FirstJet n) : ‖x‖ < jetLength x := by
  by_contra! h
  have hs := pow_le_pow_left₀ (jetLength_pos x).le h 2
  rw [jetLength_sq] at hs
  linarith

theorem jetLength_add_le (x y : FirstJet n) : jetLength (x + y) ≤ jetLength x + ‖y‖ := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have he := mul_le_mul_of_nonneg_right (norm_lt_jetLength x).le (norm_nonneg y)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (add_nonneg (jetLength_pos x).le (norm_nonneg y))
  rw [jetLength_sq]
  linarith [jetLength_sq x]

theorem jetLength_shift_le (x y : FirstJet n) (ht : 0 ≤ t) :
    |jetLength (x + t • y) - jetLength x| ≤ t * jetLength y := by
  have h₁ := jetLength_add_le x (t • y)
  have h₂ := jetLength_add_le (x + t • y) (-(t • y))
  rw [add_neg_cancel_right, norm_neg] at h₂
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h₁ h₂
  have he := mul_le_mul_of_nonneg_left (norm_lt_jetLength y).le ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem zeroFloor_iff : u ∈ admissibleJets B γ 0 ↔ jetPair B u ∈ Γ n n := by
  refine ⟨fun h => (show jetPair B u ∈ admissiblePairs n (0 / γ) from h).1, ?_⟩
  intro h
  refine ⟨h, (jetLength_pos u.1).le, ?_⟩
  rw [zero_div, zero_mul]
  exact (matrixForm_direction le_rfl).nonneg h

theorem strict_zero_iff : u ∈ strictJets B γ 0 ↔ jetPair B u ∈ interior (Γ n n) := by
  refine ⟨fun h => (show jetPair B u ∈ strictPairs n (0 / γ) from h).1, ?_⟩
  intro h
  refine ⟨h, jetLength_pos u.1, ?_⟩
  rw [zero_div, zero_mul]
  rw [Γ, (matrixForm_direction le_rfl).interior_cone] at h
  exact Garding.positive h

theorem ambient_strict (hn : 2 ≤ n) (γ : ℝ)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) :
    v ∈ strictJets B γ 0 := by
  have h := scale_interior_Γ le_rfl (unitPair_interior hn) (jetLength_pos v.1)
  rw [scalarPair_smul, mul_one] at h
  rw [strict_zero_iff, jetPair, hv]
  exact h

theorem jetPair_shift_interior (hn : 2 ≤ n) (u : HeightJet n)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) (ht : 0 < t) :
    jetPair B (u + t • v) - jetPair B u ∈ interior (Γ n n) := by
  have h := scale_interior_Γ le_rfl (unitPair_interior hn) (mul_pos ht (jetLength_pos v.1))
  rw [scalarPair_smul, mul_one] at h
  have he : jetPair B (u + t • v) - jetPair B u =
      ((t * jetLength v.1) • (identityDirection n).1,
        jetLength (u.1 + t • v.1) - jetLength u.1) := by
    refine Prod.ext ?_ rfl
    change jetMatrix B (u + t • v) - jetMatrix B u = _
    rw [map_add, map_smul, hv, smul_smul, add_sub_cancel_left]
  rw [he]
  exact reduce_scalar_interior le_rfl h (mul_pos ht (jetLength_pos v.1))
    (jetLength_shift_le _ _ ht.le)

theorem strict_ambient_shift (hn : 2 ≤ n) (hu : u ∈ admissibleJets B γ 0)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) (ht : 0 < t) :
    u + t • v ∈ strictJets B γ 0 := by
  have h := add_mem_interior_Γ le_rfl (zeroFloor_iff.mp hu) (jetPair_shift_interior hn u hv ht)
  rw [add_sub_cancel] at h
  exact strict_zero_iff.mpr h

theorem numerator_shift (hn : 2 ≤ n) (hu : u ∈ admissibleJets B γ 0)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) (ht : 0 ≤ t) :
    matrixForm n (jetPair B u) ≤ matrixForm n (jetPair B (u + t • v)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := matrixForm_le_add le_rfl (zeroFloor_iff.mp hu)
    (interior_subset (jetPair_shift_interior hn u hv ht))
  rwa [add_sub_cancel] at h

end KneserPoulsen
