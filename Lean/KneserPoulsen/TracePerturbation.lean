module

public import KneserPoulsen.SmoothWeight

/-!
§8.1. Bounding perturbed polynomials by the identity derivative.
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


theorem matrixForm_perturbation (hn : 2 ≤ n) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : symmetricMatrices n × ℝ, x ∈ Γ n n → 1 ≤ x.2 →
      ∀ y : symmetricMatrices n × ℝ, ‖y‖ ≤ K →
        |matrixForm n (x+y)| ≤ matrixForm n x + C * fderiv ℝ (matrixForm n) x (identityDirection n) := by
  obtain ⟨C,hC,he⟩ := lemma_2_4_part_three hn (K+K)
  refine ⟨C,hC,fun x hx hd y hy => ?_⟩
  have h₁ : ‖y.1.val‖ ≤ K := (norm_fst_le y).trans hy
  have h₂ : |y.2| ≤ K := (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le y).trans hy)
  have hl : |matrixForm n (x+y) - matrixForm n x| ≤
      C * fderiv ℝ (matrixForm n) x (identityDirection n) := by
    rw [matrixForm_fderiv_I]
    exact he x hx hd y.1 y.2 (add_le_add h₁ h₂)
  have h₃ := abs_add_le (matrixForm n x) (matrixForm n (x+y) - matrixForm n x)
  rw [add_sub_cancel,abs_of_nonneg ((matrixForm_direction le_rfl).nonneg hx)] at h₃
  exact h₃.trans (add_le_add le_rfl hl)

theorem jetDensity_perturbation (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u w : HeightJet n),
      0 < γ → u ∈ admissibleJets B γ 0 → jetSize B w ≤ K →
        |jetDensity B γ (u+w)| ≤
          (1+K)^(2*n+1) * (jetDensity B γ u + C*jetTrace B γ u) := by
  obtain ⟨C,hC,hp⟩ := matrixForm_perturbation hn K
  refine ⟨C,hC,fun B γ u w hγ hu hw => ?_⟩
  have he := hp _ (zeroFloor_iff.mp hu) (jetLength_one_le u.1) _
    ((jetPair_change u w B).trans hw)
  rw [add_sub_cancel] at he
  have hd := jetLength_pos (u+w).1
  have hd' := jetLength_pos u.1
  have hl : jetLength u.1 ≤ (1+K) * jetLength (u+w).1 := by
    apply length_ratio (jetLength_one_le _) hK
    linarith [(abs_le.mp ((jetLength_change u w B).trans hw)).1]
  have hd'' : γ / jetLength (u+w).1 ^ (2*n+1) ≤
      (1+K)^(2*n+1) * (γ / jetLength u.1 ^ (2*n+1)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm (_ ^ _) γ,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hl _) hγ.le
  rw [jetDensity,abs_mul,abs_of_pos (by positivity : 0 < γ / jetLength (u+w).1 ^ (2*n+1))]
  refine (mul_le_mul hd'' he (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [jetDensity,jetTrace]
  ring

end KneserPoulsen
