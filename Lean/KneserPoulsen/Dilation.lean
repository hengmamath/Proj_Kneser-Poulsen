module

public import KneserPoulsen.DensityDerivative

/-!
§8.1. Dilation cancels the common part of the two density arguments.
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


theorem matrixForm_radial (n : ℕ) (x : symmetricMatrices n × ℝ) :
    fderiv ℝ (matrixForm n) x x = n * matrixForm n x := by
  have ht := matrixForm_line_deriv n x x
  have hd := (((hasDerivAt_id' (0:ℝ)).const_add 1).pow n).mul_const (matrixForm n x)
  have he (t : ℝ) : matrixForm n (x+t • x) = (1+t)^n * matrixForm n x := by
    rw [← (matrixForm_direction le_rfl).homogeneous,add_smul,one_smul]
  simp only [he] at ht
  exact ht.unique (by simpa using hd)

theorem jetLinearization_dilation {a : ℝ} {V : symmetricMatrices n}
    (hT : jetMatrix B v = V + a • jetMatrix B u)
    (hρ : ⟪u.1,v.1⟫ / jetLength u.1 = ρ + a * jetLength u.1) (γ : ℝ) :
    jetLinearization B γ u v =
      γ / jetLength u.1 ^ (2*n+1) * fderiv ℝ (matrixForm n) (jetPair B u) (V,ρ) +
        (-((n:ℝ)+1)*a - (2*(n:ℝ)+1) * (ρ / jetLength u.1)) * jetDensity B γ u := by
  have he : (jetMatrix B v, ρ + a * jetLength u.1) =
      (V,ρ) + a • jetPair B u := Prod.ext hT rfl
  rw [jetLinearization_formula B γ u v hρ,he,map_add,map_smul,smul_eq_mul,matrixForm_radial,
    add_div,mul_div_cancel_right₀ _ (jetLength_pos u.1).ne',jetDensity]
  ring

theorem jetLinearization_radial {a : ℝ} (hT : jetMatrix B v = a • jetMatrix B u)
    (he : ⟪u.1,v.1⟫ = a * jetLength u.1 ^ 2) (γ : ℝ) :
    jetLinearization B γ u v = -((n:ℝ)+1)*a * jetDensity B γ u := by
  have hρ : ⟪u.1,v.1⟫ / jetLength u.1 = 0 + a * jetLength u.1 := by
    rw [he,zero_add,sq,← mul_assoc,mul_div_cancel_right₀ _ (jetLength_pos _).ne']
  rw [jetLinearization_dilation (V := 0) (hT.trans (zero_add _).symm) hρ,
    show ((0,0) : symmetricMatrices n × ℝ) = 0 from rfl,map_zero]
  ring

theorem causal_length (x y : FirstJet n) {a : ℝ} (hL : 0 < L)
    (hy : ‖y‖ ^ 2 + a ^ 2 ≤ L ^ 2) : |(⟪x,y⟫ - a) / jetLength x| ≤ L := by
  rw [abs_div,abs_of_pos (jetLength_pos _),div_le_iff₀ (jetLength_pos _)]
  apply le_of_sq_le_sq _ (mul_pos hL (jetLength_pos x)).le
  refine (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add_left (abs_real_inner_le_norm x y) _)) 2).trans ?_
  rw [mul_pow,jetLength_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 1 + ‖x‖ ^ 2))
  nlinarith [sq_nonneg (‖x‖*|a| - ‖y‖),congrArg (fun r => ‖x‖ ^ 2 * r) (sq_abs a),sq_abs a]

theorem causal_scalar (x y : FirstJet n) (a : ℝ) :
    ⟪x,y+a • x⟫ / jetLength x = (⟪x,y⟫-a) / jetLength x + a * jetLength x := by
  have hx := jetLength_pos x
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  rw [jetLength_sq]
  ring

end KneserPoulsen
