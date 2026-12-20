module

public import KneserPoulsen.ObserverDifferential

/-!
Positivity of the directional derivative controls a difference of two kernels with equal first jets.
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


theorem jet_metric_lower (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0) (h₁ : v.1 = w.1)
    (h₀ : jetMatrix B w = 0)
    (hv : ((jetMatrix B v).val + d • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    -d * jetTrace B γ u ≤ jetLinearization B γ u v - jetLinearization B γ u w := by
  let ρ := ⟪u.1,w.1⟫ / jetLength u.1
  have hj := matrixForm_fderiv_nonneg le_rfl ((admissibleJets_iff hγ).mp hu).1
    (posSemidef_mem_Γ n (jetMatrix B v + d • (identityDirection n).1) hv)
  have he : (jetMatrix B v + d • (identityDirection n).1, (0:ℝ)) =
      (jetMatrix B v,ρ) - (jetMatrix B w,ρ) + d • identityDirection n := by
    apply Prod.ext
    · change _ = jetMatrix B v - jetMatrix B w + d • (identityDirection n).1
      rw [h₀,sub_zero]
    · change 0 = ρ - ρ + d*(0:ℝ)
      ring
  rw [he,map_add,map_sub,map_smul,smul_eq_mul] at hj
  have hb := mul_nonneg (div_nonneg hγ.le (pow_nonneg (jetLength_pos u.1).le (2*n+1))) hj
  rw [jetLinearization_formula _ _ _ _ (ρ := ρ) (by rw [h₁]),
    jetLinearization_formula _ _ _ _ (ρ := ρ) rfl,jetTrace]
  linarith

namespace StrictSupport.Frame

open Flat Radial

variable {U : Space (n+1) → ℝ} {θ : Space (n+1)} (D : Frame U θ)

theorem quadratic_second (hU : StrictSupport U) (hn : θ ≠ 0) (x : Fin n → ℝ) :
    star x ⬝ᵥ D.second *ᵥ x =
      II U θ (∑ i, x i • D.v i) (∑ i, x i • D.v i) := by
  simp only [dotProduct, mulVec, second, of_apply, Pi.star_apply, star_trivial,
    hU.II_formula hn, map_sum, map_smul, sum_inner, real_inner_smul_left, inner_sum,
    real_inner_smul_right, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hU.symmetric hn (D.v i) (D.v j)]
  ring

theorem matrix_lower {F : Space (n+1) → ℝ} (hU : StrictSupport U) (hh : ‖θ‖ = 1)
    (hf : SmoothOne F) (h : ∀ y : Space (n+1), ⟪θ,y⟫ = 0 → 0 ≤ W U F θ y y + d*II U θ y y) :
    ((jetMatrix D.frame (D.jet F)).val + d • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have hc : (D.heightForm F + d • D.second).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
      ((D.heightForm_symm hU hn hf).add ((D.second_symm hU hn).smul d)))
    intro x
    rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
      D.form_quadratic,D.quadratic_second hU hn]
    exact h _ (by simp only [inner_sum,real_inner_smul_right,D.tangent hh,mul_zero,
      Finset.sum_const_zero])
  have ht := hc.conjTranspose_mul_mul_same D.frame
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,D.frame_eq hU hh] at ht
  rw [D.jetMatrix_eq hU hn hf]
  exact ht

end StrictSupport.Frame
end KneserPoulsen
