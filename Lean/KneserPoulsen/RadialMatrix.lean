module

public import KneserPoulsen.TangentExpansion

/-!
§3.1. Determinants with one radial row

We use rows rather than columns to match the Stokes determinant.
Adding a radial component to other rows preserves the volume.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

def radialRows (x : Space (n+1)) (v : Fin n → Space (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of (Fin.cons (fun j => x j) (fun i j => v i j))

def augment (b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons (b i) (M i))

theorem augment_det (b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (augment b M).det = M.det := by
  rw [StrictSupport.Frame.det_row_zero _ (by intro j; simp [augment])]
  have he : (augment b M).submatrix Fin.succ Fin.succ = M := by
    ext i j
    simp [augment]
  rw [he]
  simp [augment]

theorem augment_zero (b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) :
    (augment b M * X) 0 j = X 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, augment]

theorem augment_succ (b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin n) (j : Fin (n+1)) :
    (augment b M * X) i.succ j = b i * X 0 j + ∑ k, M i k * X k.succ j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, augment, of_apply, Fin.cons_succ, Fin.cons_zero]

theorem radialRows_det (x : Space (n+1)) (v w : Fin n → Space (n+1))
    (M : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i, w i = ∑ j, M i j • v j) :
    (radialRows x w).det = M.det * (radialRows x v).det := by
  have he : radialRows x w = augment 0 M * radialRows x v := by
    ext i j
    cases i using Fin.cases with
    | zero => rw [augment_zero]; simp [radialRows]
    | succ i =>
      rw [augment_succ]
      simp only [radialRows, of_apply, Fin.cons_succ, Pi.zero_apply, zero_mul, zero_add,
        h i, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [he, det_mul, augment_det]

end Stokes

namespace StrictSupport.Frame

open Stokes

variable {u : Space (n+1) → ℝ} {θ : Space (n+1)} (D : Frame u θ)

def Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := of fun i j => D.q i j

theorem radial_det (hu : StrictSupport u) (hθ : θ ≠ 0) :
    (radialRows θ D.v).det = r u θ ^ (n+1) * D.Q.det := by
  let c := fun i : Fin n => -(r u θ * ⟪θ,D.q i.succ⟫)
  have he : r u θ • D.q 0 = θ := by
    rw [D.q_zero hu hθ, b, smul_inv_smul₀ (hu.r_pos hθ).ne']
  have h : radialRows θ D.v = augment c 1 * (r u θ • D.Q) := by
    ext i j
    have hj : (r u θ • D.Q) 0 j = θ j :=
      congrArg (fun v : Space (n+1) => v j) he
    cases i using Fin.cases with
    | zero => rw [augment_zero, hj]; simp [radialRows]
    | succ i =>
      rw [augment_succ, hj]
      simp [Matrix.one_apply, radialRows, v, c, Q]
      ring
  rw [h, det_mul, augment_det, det_one, one_mul, Matrix.det_smul, Fintype.card_fin]

end StrictSupport.Frame
end KneserPoulsen
