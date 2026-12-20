module

public import KneserPoulsen.TracePerturbation

/-!
§8.1. A uniform mixed comparison, including the scaling component.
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


theorem causal_comparison (hn : 2 ≤ n) {K b R : ℝ} (hK : 0 ≤ K) (hb : 0 < b) :
    ∃ c D : ℝ, 0 < c ∧
      ∀ (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u v w : HeightJet n) (a L : ℝ),
        0 < γ → u ∈ admissibleJets B γ 0 → jetSize B w ≤ K → L ∈ Icc b R →
        jetMatrix B v = L • (identityDirection n).1 → a ≤ 1 → ‖v.1‖^2 + a^2 ≤ L^2 →
        c*jetDensity B γ (u+w) - D*jetDensity B γ u ≤ jetLinearization B γ u (v+a • u) := by
  obtain ⟨α,hα⟩ := largest_root hn
  have ha' := sub_pos.mpr (largest_root_bounds hn hα).2
  obtain ⟨C,hC,hp⟩ := jetDensity_perturbation hn hK
  let A := (1+K)^(2*n+1)
  have hA : 0 < A := by unfold A; positivity
  let c := (1-α) * b / (A*C)
  have hc : 0 < c := div_pos (mul_pos ha' hb) (mul_pos hA hC)
  let D := ((n:ℝ)+1) + (2*(n:ℝ)+1)*R + c*A
  refine ⟨c,D,hc,?_⟩
  intro B γ u v w a L hγ hu hw hL hv ha he
  have h₁ := jetLinearization_causal hα hγ hu (hb.trans_le hL.1) hv ha he
  have h₂ := (le_abs_self _).trans (hp B γ u w hγ hu hw)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.1 ha'.le)
    (jetTrace_pos hn hγ hu).le
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.2
    (by positivity : 0 ≤ 2*(n:ℝ)+1)) ((admissibleJets_iff hγ).mp hu).2
  have h₅ : c * A * C = (1-α)*b := by
    rw [mul_assoc,show c = (1-α) * b / (A*C) from rfl,div_mul_cancel₀ _ (mul_pos hA hC).ne']
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h₂ hc.le) le_rfl).trans ?_
  change c * (A * _) - D * _ ≤ _
  rw [← mul_assoc, mul_add,← mul_assoc (c*A) C, h₅]
  unfold D
  linarith only [h₁,h₃,h₄]

end KneserPoulsen
