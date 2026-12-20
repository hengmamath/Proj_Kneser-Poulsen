module

public import KneserPoulsen.SeriesIdentity
public import KneserPoulsen.FourFaces

/-!
# The determinant of a height edge in a Lorentz frame

The frame order here is b, N, then the n tangent vectors. In the
parameter domain the extra real coordinate follows the height. The
remaining rows are angular derivatives.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {m : ℕ}

theorem first_column (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hz : ∀ i : Fin m, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]

theorem first_row (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (hz : ∀ i : Fin m, A 0 i.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]

def components (k l : ℂ) (a : Fin n → ℂ) : Fin (n+2) → ℂ :=
  Fin.cons k (Fin.cons l a)

def edgeMatrix (k : ℂ) (w g : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.of (Fin.cons (components k 0 w) (Fin.cons (components 0 Complex.I 0)
    (fun i => components 0 (g i) (D i))))

theorem edgeMatrix_det (k : ℂ) (w g : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    (edgeMatrix k w g D).det = k * (Complex.I * D.det) := by
  rw [first_column _ (by intro i; cases i using Fin.cases <;>
    simp only [edgeMatrix, of_apply, Fin.cons_succ, Fin.cons_zero, components])]
  rw [first_row _ (by intro i; simp [edgeMatrix, components])]
  have he : ((edgeMatrix k w g D).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ = D := by
    ext i j
    simp [edgeMatrix, components]
  rw [he]
  simp [edgeMatrix, components]

def combination (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (k l : ℂ) (w : Fin n → ℂ) : Fin (n+2) → ℂ :=
  k • A 0 + l • A (0 : Fin (n+1)).succ + ∑ i : Fin n, w i • A i.succ.succ

theorem components_mul (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (k l : ℂ) (w : Fin n → ℂ) (j : Fin (n+2)) :
    ∑ i, components k l w i * A i j = combination A k l w j := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [components, Fin.cons_succ, Fin.cons_zero, combination,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_assoc]

theorem frame_det (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (k : ℂ) (w g : Fin n → ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin (n+2)) (Fin (n+2)) ℂ}
    (h₀ : Y 0 = combination A k 0 w)
    (h₁ : Y (0 : Fin (n+1)).succ = Complex.I • A (0 : Fin (n+1)).succ)
    (h₂ : ∀ i : Fin n, Y i.succ.succ = combination A 0 (g i) (D i)) :
    Y.det = k * (Complex.I * D.det) * A.det := by
  have he : Y = edgeMatrix k w g D * A := by
    ext i j
    rw [Matrix.mul_apply]
    cases i using Fin.cases with
    | zero => rw [h₀]; exact (components_mul A k 0 w j).symm
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        rw [h₁]
        simp only [edgeMatrix, of_apply, Fin.cons_succ, Fin.cons_zero, components_mul]
        simp [combination]
      | succ i =>
        rw [h₂]
        simp only [edgeMatrix, of_apply, Fin.cons_succ, components_mul]
  rw [he, det_mul, edgeMatrix_det]

end Stokes
end KneserPoulsen
