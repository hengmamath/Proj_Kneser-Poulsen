module

public import KneserPoulsen.MatrixGradient

/-!
# Positivity of trace pairings and strict matrix monotonicity

Diagonalize the positive semidefinite factor. A nonzero eigenvalue
then pairs with a positive diagonal entry of the positive definite
factor. This also covers singular increments.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B : Matrix (Fin n) (Fin n) ℝ}

theorem trace_pair_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    (A * B).trace = ∑ i, (hB.eigenvectorUnitary.valᴴ * A * hB.eigenvectorUnitary.val) i i *
      hB.eigenvalues i := by
  conv_lhs =>
    rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp, Matrix.star_eq_conjTranspose, trace_mul_cycle', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  simp only [Matrix.trace, diag_apply, Matrix.mul_diagonal]

theorem trace_pair_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  rw [trace_pair_spectrum A hB.isHermitian]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (hA.conjTranspose_mul_mul_same hB.isHermitian.eigenvectorUnitary.val).diag_nonneg
    (hB.eigenvalues_nonneg i)

theorem trace_pair_pos (hA : A.PosDef) (hB : B.PosSemidef) (hn : B ≠ 0) :
    0 < (A * B).trace := by
  let U := hB.isHermitian.eigenvectorUnitary.val
  have hu : IsUnit U :=
    ⟨⟨U, Uᴴ, hB.isHermitian.eigenvectorUnitary.property.2,
      hB.isHermitian.eigenvectorUnitary.property.1⟩, rfl⟩
  have hp := hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  have he : hB.isHermitian.eigenvalues ≠ 0 := mt hB.isHermitian.eigenvalues_eq_zero_iff.mp hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hi' : 0 < hB.isHermitian.eigenvalues i := lt_of_le_of_ne
    (hB.eigenvalues_nonneg i) (Ne.symm hi)
  rw [trace_pair_spectrum A hB.isHermitian]
  exact Finset.sum_pos' (fun j _ => mul_nonneg hp.diag_pos.le (hB.eigenvalues_nonneg j))
    ⟨i, Finset.mem_univ i, mul_pos hp.diag_pos hi'⟩

theorem matrix_strict_increase {u : symmetricMatrices n × ℝ} (hu : u ∈ Γ n n)
    (hd : 0 < u.2) (V : symmetricMatrices n) (hV : V.val.PosSemidef) (hv : V.val ≠ 0) :
    matrixForm n u < matrixForm n (u + (V, (0 : ℝ))) := by
  let f := fun a : ℝ => matrixPolynomial n (u.1.val + a • V.val) u.2
  have hmono : StrictMonoOn f (Icc 0 1) := by
    have hf : Continuous f := (smooth_matrixPolynomial n n u.2).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
    intro a ha
    let w := u + a • (V, (0 : ℝ))
    have hw : w ∈ Γ n n := (matrixForm_direction le_rfl).add hu
      ((matrixForm_direction le_rfl).scale (posSemidef_mem_Γ n V hV) (interior_subset ha).1)
    have hw' : w.2 = u.2 := by simp [w]
    obtain ⟨G, hG, he⟩ := matrix_gradient_pos le_rfl hw (by rwa [hw'])
    have hdiff := (smooth_matrixPolynomial n n u.2).differentiable (by simp) (u.1.val + a • V.val)
    have he' : HasDerivAt (fun t : ℝ => u.1.val + t • V.val) V.val a := by
      simpa using (((hasDerivAt_id' a).smul_const V.val).const_add u.1.val)
    have hder : HasDerivAt f (G * V.val).trace a := by
      rw [← he V.val, hw']
      exact hdiff.hasFDerivAt.comp_hasDerivAt a he'
    rw [hder.deriv]
    exact trace_pair_pos hG hV hv
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simpa [f, matrixForm] using h

end KneserPoulsen
