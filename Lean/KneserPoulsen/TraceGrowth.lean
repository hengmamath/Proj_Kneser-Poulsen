module

public import KneserPoulsen.LinearizationLower

/-!
§6.4. Keeping the linear term in the nonnegative identity-shift polynomial.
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


theorem Shift.linear_lower {p : ℝ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (ht : 0 ≤ t) :
    t * p.derivative.eval 0 ≤ p.eval t := by
  have hm := Shift.eval_mono (p := p.divX) (fun i => by rw [coeff_divX]; exact hp _) le_rfl ht
  have he : p.derivative.eval 0 = p.divX.eval 0 := by
    rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_divX]
    simp
  have h0 := hp 0
  rw [coeff_zero_eq_eval_zero] at h0
  rw [he]
  exact (mul_le_mul_of_nonneg_left hm ht).trans
    ((Shift.eval_sub p t).symm.trans_le (sub_le_self _ h0))

theorem matrixForm_linear_lower {x : symmetricMatrices n × ℝ} (hx : x ∈ Γ n n) (ht : 0 ≤ t) :
    t * fderiv ℝ (matrixForm n) x (identityDirection n) ≤
      matrixForm n (x+t • identityDirection n) := by
  have hT : x.1.val.IsSymm := x.1.property
  have hk := ((onBranch_iff le_rfl x).mpr hx).coeff_nonneg
  rw [matrixForm_fderiv_I,matrixForm_shift]
  simp_rw [matrixPolynomial_shift hT]
  rw [((eigenvalueShift n x.1.val.charpoly.roots x.2).hasDerivAt 0).deriv]
  exact Shift.linear_lower hk ht

variable (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)

include hα

theorem ambient_trace_growth (hn : 2 ≤ n) (hu : u ∈ admissibleJets B γ 0)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) (ht : 0 < t) :
    (1-α)*(t*jetLength v.1) * fderiv ℝ (matrixForm n) (jetPair B u) (identityDirection n) ≤
      matrixForm n (jetPair B (u + t • v)) := by
  have h₁ := mul_pos ht (jetLength_pos v.1)
  have h₂ := mul_pos (sub_pos.mpr (largest_root_bounds hn hα).2) h₁
  have hj := zeroFloor_iff.mp hu
  have h₃ := scalarPair_bound hα h₁ (jetLength_shift_le u.1 v.1 ht.le)
  refine (matrixForm_linear_lower hj h₂.le).trans
    ((matrixForm_le_add le_rfl (Garding.strict_subset (Garding.shift_strict hj h₂)) h₃).trans_eq ?_)
  apply congrArg
  apply Prod.ext
  · change jetMatrix B u + ((1-α)*(t*jetLength v.1)) • (identityDirection n).1 +
      (α*(t*jetLength v.1)) • (identityDirection n).1 = jetMatrix B (u+t • v)
    rw [map_add,map_smul,hv]
    module
  · change jetLength u.1 + (1-α)*(t*jetLength v.1)*0 +
      (jetLength (u.1 + t • v.1) - jetLength u.1) = jetLength (u.1 + t • v.1)
    ring

theorem short_trace_lower (hn : 2 ≤ n) (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (ht : t ∈ Ioc 0 (jetLength u.1 / jetLength v.1)) :
    (1-α)*jetLength v.1/2^(2*n+1) * jetTrace B γ u * t ≤ jetDensity B γ (u+t • v) := by
  have hM := ambient_trace_growth hα hn hu hv ht.1
  have hd := jetLength_pos u.1
  have he := jetLength_pos (u+t • v).1
  have hle : jetLength (u+t • v).1 ≤ 2 * jetLength u.1 := by
    have ht' := (le_div_iff₀ (jetLength_pos v.1)).mp ht.2
    change jetLength (u.1 + t • v.1) ≤ _
    linarith [(abs_le.mp (jetLength_shift_le u.1 v.1 ht.1.le)).2]
  have hh := (matrixForm_direction le_rfl).nonneg (zeroFloor_iff.mp
    (strictJets_subset _ _ _ (strict_ambient_shift hn hu hv ht.1)))
  rw [jetDensity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hγ.le (pow_pos he _) (pow_le_pow_left₀ he.le hle _)) hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [jetTrace,mul_pow]
  exact le_of_eq (by ring)

end KneserPoulsen
