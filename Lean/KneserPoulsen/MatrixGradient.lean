module

public import KneserPoulsen.DiagonalGradient

/-!
# Trace-pairing version of strict ellipticity

Transport the diagonal representative by an orthogonal eigenbasis.
The trace identity is verified on all matrix increments and hence in
particular on symmetric increments. No simple-spectrum assumption is used.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

variable {U T : Matrix (Fin m) (Fin m) ℝ}

theorem matrixPolynomial_conjugate (n : ℕ) (hU : U * Uᴴ = 1)
    (T : Matrix (Fin m) (Fin m) ℝ) (d : ℝ) :
    matrixPolynomial n (Uᴴ * T * U) d = matrixPolynomial n T d := by
  have hc : (Uᴴ * T * U).charpoly = T.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  unfold matrixPolynomial
  rw [hc]

theorem conjugate_gradient (n : ℕ) (hU : U * Uᴴ = 1) {r : Fin m → ℝ}
    (hT : Uᴴ * T * U = Matrix.diagonal r) (d : ℝ) (V : Matrix (Fin m) (Fin m) ℝ) :
    HasDerivAt (fun a : ℝ => matrixPolynomial n (T + a • V) d)
      (U * diagonalGradient n r d * Uᴴ * V).trace 0 := by
  have he (a : ℝ) : matrixPolynomial n (T + a • V) d =
      matrixPolynomial n (Matrix.diagonal r + a • (Uᴴ * V * U)) d := by
    rw [← matrixPolynomial_conjugate n hU (T + a • V) d, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hT]
  have ht : (diagonalGradient n r d * (Uᴴ * V * U)).trace =
      (U * diagonalGradient n r d * Uᴴ * V).trace := by
    rw [trace_mul_cycle', Matrix.mul_assoc U (diagonalGradient n r d) Uᴴ]
    simp only [Matrix.mul_assoc]
  simp_rw [he, ← ht]
  exact diagonalGradient_line ..

theorem matrix_gradient_pos {u : symmetricMatrices m × ℝ} (hm : m ≤ n)
    (hu : u ∈ Γ n m) (hd : 0 < u.2) :
    ∃ G : Matrix (Fin m) (Fin m) ℝ, G.PosDef ∧
      ∀ V : Matrix (Fin m) (Fin m) ℝ,
        fderiv ℝ (fun A => matrixPolynomial n A u.2) u.1.val V = (G * V).trace := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr
    (show u.1.val.IsSymm from u.1.property)
  let U := hH.eigenvectorUnitary.val
  let r := hH.eigenvalues
  have hU : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  have hU' : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have hT : Uᴴ * u.1.val * U = Matrix.diagonal r := by
    have hs : u.1.val = U * Matrix.diagonal r * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Function.id_comp, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
      Matrix.mul_assoc, hU', Matrix.mul_one]
  have hs := (onBranch_iff hm u).mpr hu
  rw [hH.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp,
    Fin.univ_val_map] at hs
  have hG := diagonalGradient_pos hs hd
  have hi : IsUnit U := ⟨⟨U, Uᴴ, hU, hU'⟩, rfl⟩
  refine ⟨U * diagonalGradient n r u.2 * Uᴴ,
    hG.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hi), ?_⟩
  intro V
  exact (matrixPolynomial_line _ _ V _).unique (conjugate_gradient n hU hT _ V)

end KneserPoulsen
