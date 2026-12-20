module

public import KneserPoulsen.Dilation

/-!
§§6.4 and 8.1. Both lower estimates from a single cone comparison.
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

variable (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)

include hα

theorem numerator_lower {V : symmetricMatrices n} (hγ : 0 < γ)
    (hu : u ∈ admissibleJets B γ ε) (hL : 0 < L) (hρ : |ρ| ≤ L)
    (hV : (V.val - (β*L) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (β-α)*L*jetTrace B γ u ≤ γ / jetLength u.1 ^ (2*n+1) *
      fderiv ℝ (matrixForm n) (jetPair B u) (V,ρ) := by
  have h₀ := (matrixForm_direction (le_refl n)).add
    (posSemidef_mem_Γ n (V - (β*L) • (identityDirection n).1) hV)
    (scalarPair_bound hα hL hρ)
  have he : (V - (β*L) • (identityDirection n).1, (0:ℝ)) + scalarPair n (α * L) ρ =
      (V,ρ) - ((β-α)*L) • identityDirection n := by
    apply Prod.ext
    · change V - (β*L) • (identityDirection n).1 + (α*L) • (identityDirection n).1 =
        V - ((β-α)*L) • (identityDirection n).1
      module
    · change 0 + ρ = ρ - (β-α)*L*0
      ring
  have hj := matrixForm_fderiv_nonneg le_rfl ((admissibleJets_iff hγ).mp hu).1 h₀
  rw [he,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hj
  rw [jetTrace,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hj (div_nonneg hγ.le (pow_nonneg (jetLength_pos _).le _))

theorem jetLinearization_positive (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0)
    (hv : ((jetMatrix B v).val - (β*jetLength v.1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (β-α) * jetLength v.1 * jetTrace B γ u -
      (2*(n:ℝ)+1) * jetLength v.1 * jetDensity B γ u ≤ jetLinearization B γ u v := by
  let ρ := ⟪u.1,v.1⟫ / jetLength u.1
  have hρ : |ρ| ≤ jetLength v.1 := by
    have he := causal_length u.1 v.1 (a := 0) (jetLength_pos v.1)
      (by rw [jetLength_sq]; norm_num)
    simpa [ρ] using he
  have hu' := ((admissibleJets_iff hγ).mp hu).2
  rw [jetLinearization_formula (ρ := ρ) B γ u v rfl]
  refine sub_le_sub (numerator_lower hα hγ hu (jetLength_pos v.1) hρ hv)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu')
  exact (div_le_iff₀ (jetLength_pos _)).mpr (((le_abs_self ρ).trans hρ).trans
    (le_mul_of_one_le_right (jetLength_pos _).le (jetLength_one_le _)))

theorem jetLinearization_causal {a : ℝ} (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0)
    (hL : 0 < L) (hv : jetMatrix B v = L • (identityDirection n).1)
    (ha : a ≤ 1) (hv' : ‖v.1‖^2 + a^2 ≤ L^2) :
    (1-α) * L * jetTrace B γ u -
      (((n:ℝ)+1) + (2*(n:ℝ)+1) * L) * jetDensity B γ u ≤
        jetLinearization B γ u (v+a • u) := by
  have hρ := causal_length u.1 v.1 hL hv'
  have hx := numerator_lower (β := 1) (V := jetMatrix B v) hα hγ hu hL hρ (by
    rw [one_mul,hv]
    change (L • (1 : Matrix (Fin n) (Fin n) ℝ) - L • 1).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero)
  have he := jetLinearization_dilation (B := B) (u := u) (v := v+a • u)
    (V := jetMatrix B v) (by rw [map_add,map_smul]) (causal_scalar u.1 v.1 a) γ
  rw [he,sub_eq_add_neg,← neg_mul]
  refine add_le_add hx (mul_le_mul_of_nonneg_right ?_ ((admissibleJets_iff hγ).mp hu).2)
  rw [neg_add,sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · rw [neg_mul]
    exact neg_le_neg (mul_le_of_le_one_right (by positivity) ha)
  · apply neg_le_neg
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (jetLength_pos _)).mpr ?_) (by positivity)
    exact ((le_abs_self _).trans hρ).trans (le_mul_of_one_le_right hL.le (jetLength_one_le _))

end KneserPoulsen
