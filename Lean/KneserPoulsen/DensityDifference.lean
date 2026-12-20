module

public import KneserPoulsen.JetSize

/-!
§5. Domination and continuity of the density under smooth variations

Both constants are uniform over the entire unbounded admissible set
of base jets. The perturbations can change the sign of the density.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {L K r : ℝ}
open scoped RealInnerProductSpace

theorem jetDensity_scaled {B : Matrix (Fin n) (Fin n) ℝ} (γ : ℝ) (s : HeightJet n) :
    jetDensity B γ s = γ * (matrixForm n (jetPair B s) / jetLength s.1 ^ (2*n+1)) := by
  rw [jetDensity, div_mul_eq_mul_div, mul_div_assoc]

theorem jetDensity_domination (hn : 2 ≤ n) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (s v u w : HeightJet n) (t : ℝ),
      0 < γ → s ∈ admissibleJets B γ 0 →
      jetMatrix B v = jetLength v.1 • (identityDirection n).1 →
      jetLength v.1 ≤ L → jetSize B u ≤ K → jetSize B w ≤ K → |t| ≤ 1 →
      |jetDensity B γ (s+u)| ≤ C * jetDensity B γ (s+r • v) ∧
      |jetDensity B γ (s+u+t • w) - jetDensity B γ (s+u)| ≤
        C * |t| * jetDensity B γ (s+r • v) := by
  let r := 2 * L * (6 * (((n:ℝ)+1)*K)) + 1
  let D := 1 + (r*L+K+K)
  have hr : 0 < r := by unfold r; positivity
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨A, hA, h⟩ := forward_difference hn
  let k := 2*n+1
  let C := (A + (k:ℝ)*K) * D^k
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨r, max (D^k) C, hr, (pow_pos hD k).trans_le (le_max_left _ _), ?_⟩
  intro B γ s v u w t hγ hs hv hl hu hw ht
  have hR : 2*L*(6*(((n:ℝ)+1)*K)) < r := lt_add_one _
  have h₁ := jetPair_change s u B
  have h₂ := jetPair_change (s+u) (t • w) B
  rw [jetSize_smul] at h₂
  have he := h (zeroFloor_iff.mp hs) hv hl hr hR _ _ (h₁.trans hu)
    (h₂.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _))) ht
  rw [add_sub_cancel, add_sub_cancel] at he
  have ha := forward_perturbation hn (zeroFloor_iff.mp hs) hv hl
    ((h₁.trans hu).trans (show K ≤ ((n:ℝ)+1)*K by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])) hR
  rw [add_sub_cancel] at ha
  have hm := (abs_nonneg _).trans ha
  obtain ⟨h₃,h₄⟩ := forward_lengths hu hw ((jetSize_ambient hn hv).trans_le hl) hr.le ht s
  have hx := jetLength_one_le (s+u+t • w).1
  have hy := jetLength_one_le (s+u).1
  have hz := jetLength_pos (s+r • v).1
  have hh := jetLength_change (s+u) (t • w) B
  rw [jetSize_smul] at hh
  have hd := ratio_difference_bound hx hy hz hD.le h₄ h₃ k hm ha he
    (hh.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _)))
  have hp := div_nonneg hm (pow_pos hz k).le
  simp only [jetDensity_scaled]
  constructor
  · have hb := ratio_le_shift (abs_nonneg _) ha (zero_lt_one.trans_le hy) hz h₃ k
    rw [abs_mul, abs_of_pos hγ, abs_div, abs_of_pos (pow_pos (zero_lt_one.trans_le hy) _),
      mul_left_comm (max _ _) γ]
    exact mul_le_mul_of_nonneg_left (hb.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) hγ.le
  · rw [← mul_sub, abs_mul, abs_of_pos hγ, mul_left_comm (max _ _ * _) γ]
    exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) hp)) hγ.le

end KneserPoulsen
