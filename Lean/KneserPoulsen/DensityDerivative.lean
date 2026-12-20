module

public import KneserPoulsen.TestDerivative

/-!
§§6.4 and 8.1. Differentiating the normalized polynomial on first and second jets.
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

theorem jetLength_deriv (x y : FirstJet n) :
    HasDerivAt (fun a : ℝ => jetLength (x+a • y)) (⟪x,y⟫ / jetLength x) 0 := by
  have hl : HasDerivAt (fun a : ℝ => x+a • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hh : 1 + ‖x+(0:ℝ) • y‖ ^ 2 ≠ 0 := by positivity
  have he := (hl.norm_sq.const_add 1).sqrt hh
  simpa only [zero_smul,add_zero,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),jetLength] using he

theorem jetPair_deriv (B : Matrix (Fin n) (Fin n) ℝ) (u v : HeightJet n) :
    HasDerivAt (fun a : ℝ => jetPair B (u+a • v))
      (jetMatrix B v, ⟪u.1,v.1⟫ / jetLength u.1) 0 := by
  have hM : HasDerivAt (fun a : ℝ => jetMatrix B (u+a • v)) (jetMatrix B v) 0 := by
    simpa only [map_add,map_smul,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (jetMatrix B v)).const_add (jetMatrix B u)
  exact hM.prodMk (jetLength_deriv u.1 v.1)

def jetTrace (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u : HeightJet n) :=
  γ / jetLength u.1 ^ (2*n+1) * fderiv ℝ (matrixForm n) (jetPair B u) (identityDirection n)

theorem jetLinearization_formula (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (u v : HeightJet n)
    (hρ : ⟪u.1,v.1⟫ / jetLength u.1 = ρ) :
    jetLinearization B γ u v =
      γ / jetLength u.1 ^ (2*n+1) * fderiv ℝ (matrixForm n) (jetPair B u) (jetMatrix B v,ρ) -
        (2*(n:ℝ)+1) * (ρ / jetLength u.1) * jetDensity B γ u := by
  have hj := jetLinearization_deriv B γ u v 0
  have hd := (jetLength_deriv u.1 v.1).pow (2*n+1)
  have hA := ((smooth_matrixForm n n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (jetPair_deriv B u v)
  have he : (fun a : ℝ => jetDensity B γ (u+a • v)) *
      ((fun a : ℝ => jetLength (u.1+a • v.1)) ^ (2*n+1)) =
      fun a : ℝ => γ * matrixForm n (jetPair B (u+a • v)) := by
    funext a
    simp only [Pi.mul_apply,Pi.pow_apply,jetDensity,Prod.fst_add,Prod.smul_fst]
    rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ (jetLength_pos _).ne')]
  have hprod := hj.mul hd
  rw [he] at hprod
  have hf := hprod.unique (hA.const_mul γ)
  simp only [zero_smul,add_zero,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat,hρ] at hf
  have hp := jetLength_pos u.1
  rw [pow_succ] at hf ⊢
  field_simp
  linear_combination hf

theorem jetTrace_pos (hn : 2 ≤ n) (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ ε) :
    0 < jetTrace B γ u := by
  have hd := jetLength_pos u.1
  have hT : (jetPair B u).1.val.IsSymm := (jetPair B u).1.property
  have hi := (lemma_2_3_part_one (by omega) le_rfl ((admissibleJets_iff hγ).mp hu).1 hd).2.1
  rw [jetTrace,matrixForm_fderiv_I,(matrix_identityDerivative n _ hT _).deriv]
  exact mul_pos (by positivity) hi

end KneserPoulsen
