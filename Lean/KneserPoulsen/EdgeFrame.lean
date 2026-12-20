module

public import KneserPoulsen.FrameDeterminant

/-!
# Local evaluation of the Stokes integrand

The chart has an angular differential R in an orthonormal frame A.
The product of their determinants records the signed volume factor.
There is no nonsingularity assumption on R or on the Hessian pencil.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

open SeriesIntegral

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ} {i : Fin (n+3)}
    {r u k : ℝ} {y : Fin n → ℝ} {S B : Matrix (Fin n) (Fin n) ℝ}
    {U : HeightJet n} {J : ℂ}

def tangentPencil (S : Matrix (Fin n) (Fin n) ℝ) (U : HeightJet n) (t : ℝ) :=
  (U.2.val + U.1 0 • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom +
    (Complex.I * t) • S.map Complex.ofRealHom

def rows (ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ) (i : Fin (n+3)) (x : Fin (n+3) → ℝ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.of (fun j => fderiv ℝ ζ x ((i.removeNth basisVector) j))

/-- The input consists of the component formulas for the derivatives
along the height edge, the imaginary normal and the angular directions. -/
def FrameRows (Y : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (k : ℝ) (J : ℂ) : Prop :=
  ∃ (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (R : Matrix (Fin n) (Fin n) ℂ)
      (w g : Fin n → ℂ), R.det * A.det = J ∧
    Y 0 = combination A k 0 w ∧
    Y (0 : Fin (n+1)).succ = Complex.I • A (0 : Fin (n+1)).succ ∧
    ∀ j : Fin n, Y j.succ.succ = combination A 0 (g j) ((R * D) j)

theorem FrameRows.det_eq {Y : Matrix (Fin (n+2)) (Fin (n+2)) ℂ}
    {D : Matrix (Fin n) (Fin n) ℂ} (h : FrameRows Y D k J) :
    Y.det = Complex.I * J * k * D.det := by
  obtain ⟨A, R, w, g, he, h₀, h₁, h₂⟩ := h
  rw [frame_det A _ w g _ h₀ h₁ h₂, det_mul, ← he]
  ring

structure EdgeData (ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ) (i : Fin (n+3))
    (r u : ℝ) (y : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : HeightJet n) (k : ℝ) (J : ℂ) : Prop where
  length : ∀ t : ℝ, 1 + lorentzSquare (ζ (corner r u t y)) =
    (jetLength U.1 : ℂ)^2 + (t:ℂ)^2
  derivative : ∀ t : ℝ, FrameRows (rows ζ i (corner r u t y)) (tangentPencil S U t) k J

theorem EdgeData.edge_eq (h : EdgeData ζ i r u y S U k J) (t : ℝ) :
    edge (pull ζ) i r u (head t y) = Complex.I * J * k * jetPencil S U t := by
  rw [edge, pull_apply]
  change (rows ζ i (corner r u t y)).det / (1+lorentzSquare (ζ (corner r u t y)))^(n+1) = _
  rw [(h.derivative t).det_eq, h.length, mul_div_assoc, jetPencil, pencil, tangentPencil]

theorem EdgeData.integral (h : EdgeData ζ i r u y S U k J)
    (hn : 0 < n) (hB : Bᴴ * S * B = 1) :
    (∫ t : ℝ, edge (pull ζ) i r u (head t y)) =
      Complex.I * J * ((moment n 0 / massConstant n : ℝ) : ℂ) *
        ((k * jetDensity B (massConstant n * S.det) U : ℝ) : ℂ) := by
  simp_rw [h.edge_eq]
  rw [integral_const_mul, series hn hB]
  have he : (∫ t : ℝ, 1 / (1+t^2)^(n+1)) = moment n 0 := by
    simp only [moment, term, pow_zero]
  rw [he]
  push_cast
  ring

end Stokes
end KneserPoulsen
