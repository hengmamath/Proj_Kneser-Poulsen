module

public import KneserPoulsen.SingleEntry

/-!
# The matrix derivative in an eigenbasis

The differential vanishes on off-diagonal matrix units. Each diagonal
entry is exactly the polynomial with the corresponding eigenvalue deleted.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

def diagonalGradient (n : ℕ) (r : Fin m → ℝ) (d : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i => eigenPolynomial n ((↑(List.ofFn r) : Multiset ℝ).erase (r i)) d

theorem diagonalGradient_pos {r : Fin m → ℝ} (h : OnBranch n (List.ofFn r) d)
    (hd : 0 < d) : (diagonalGradient n r d).PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  exact (h.erase hd (show r i ∈ (↑(List.ofFn r) : Multiset ℝ) by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩)).2.1

theorem diagonalGradient_single (n : ℕ) (r : Fin m → ℝ) (d : ℝ) (i j : Fin m) (a : ℝ) :
    fderiv ℝ (fun T => matrixPolynomial n T d) (Matrix.diagonal r) (single i j a) =
      (diagonalGradient n r d * single i j a).trace := by
  have he := matrixPolynomial_line n (Matrix.diagonal r) (single i j a) d
  rw [trace_mul_single]
  change _ = diagonalGradient n r d j i * a
  simp_rw [Matrix.smul_single, smul_eq_mul] at he
  by_cases hij : i = j
  · subst j
    simp_rw [diagonal_entry_value, eigenPolynomial_add] at he
    rw [diagonalGradient, diagonal_apply_eq, mul_comm]
    let s := (↑(List.ofFn r) : Multiset ℝ).erase (r i)
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const a).mul_const (eigenPolynomial n s d)).const_add
      (eigenPolynomial n (r i ::ₘ s) d)
    rw [one_mul] at hd
    exact he.unique hd
  · have hc (t : ℝ) : matrixPolynomial n (Matrix.diagonal r + single i j (t * a)) d =
        matrixPolynomial n (Matrix.diagonal r) d := by
      unfold matrixPolynomial
      rw [offdiag_charpoly _ hij]
    simp_rw [hc] at he
    rw [diagonalGradient, diagonal_apply_ne _ (Ne.symm hij), zero_mul]
    exact he.unique (hasDerivAt_const _ _)

theorem diagonalGradient_trace (n : ℕ) (r : Fin m → ℝ) (d : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) :
    fderiv ℝ (fun T => matrixPolynomial n T d) (Matrix.diagonal r) V =
      (diagonalGradient n r d * V).trace := by
  rw [Matrix.matrix_eq_sum_single V]
  simp_rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, diagonalGradient_single]

theorem diagonalGradient_line (n : ℕ) (r : Fin m → ℝ) (d : ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) :
    HasDerivAt (fun a : ℝ => matrixPolynomial n (Matrix.diagonal r + a • V) d)
      (diagonalGradient n r d * V).trace 0 := by
  rw [← diagonalGradient_trace]
  exact matrixPolynomial_line ..

end KneserPoulsen
