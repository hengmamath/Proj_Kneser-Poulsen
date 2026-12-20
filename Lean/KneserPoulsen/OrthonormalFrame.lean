module

public import KneserPoulsen.RectangleDerivative

/-!
# Orthogonality and the angular rows of the pencil

In a Lorentz orthonormal frame, the lift has coordinates given by the
first jet. The second fundamental form enters through the derivative
of the unit normal.
-/

@[expose] public section
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

def Orthonormal (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) : Prop :=
  ∀ (k l : ℂ) (w : Fin n → ℂ), lorentzSquare (combination A k l w) =
    k^2 - l^2 + ∑ j, w j ^ 2

def liftVector (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (x : FirstJet n) :=
  combination A (x 0) 0 (fun j : Fin n => (x j.succ : ℂ))

theorem Orthonormal.length {A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ}
    (h : Orthonormal A) (x : FirstJet n) (t : ℝ) :
    1 + lorentzSquare (liftVector A x + t • (Complex.I • A (0 : Fin (n+1)).succ)) =
      (jetLength x : ℂ)^2 + (t:ℂ)^2 := by
  have he : liftVector A x + t • (Complex.I • A (0 : Fin (n+1)).succ) =
      combination A (x 0) ((t:ℂ)*Complex.I) (fun j : Fin n => (x j.succ : ℂ)) := by
    rw [liftVector, combination, combination, ← Complex.coe_smul, smul_smul, zero_smul]
    abel
  rw [he, h, mul_pow, Complex.I_sq, ← Complex.ofReal_pow (jetLength x), jetLength_coordinates]
  push_cast
  ring

theorem length_lower (x : FirstJet n) (t : ℝ) :
    1+t^2 ≤ ‖(jetLength x : ℂ)^2 + (t:ℂ)^2‖ := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), jetLength_sq]
  linarith [sq_nonneg ‖x‖]

def heightMatrix (U : HeightJet n) : Matrix (Fin n) (Fin n) ℂ :=
  (U.2.val + U.1 0 • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom

theorem combine_angular (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (g : ℂ) (x y : Fin n → ℂ) (t : ℝ) :
    combination A 0 g x + t • (Complex.I • combination A 0 0 y) =
      combination A 0 g (x + (Complex.I * t) • y) := by
  rw [← Complex.coe_smul, smul_smul, mul_comm (t:ℂ)]
  simp only [combination, zero_smul, add_zero, zero_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_assoc]

theorem pencil_row (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (S : Matrix (Fin n) (Fin n) ℝ)
    (U : HeightJet n) (g : ℂ) (t : ℝ) (j : Fin n) :
    combination A 0 g ((R * heightMatrix U) j) +
      t • (Complex.I • combination A 0 0 ((R * S.map Complex.ofRealHom) j)) =
      combination A 0 g ((R * tangentPencil S U t) j) := by
  rw [combine_angular, tangentPencil, Matrix.mul_add, Matrix.mul_smul]
  rfl

theorem liftVector_line (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (x y : FirstJet n) (r : ℝ) :
    liftVector A (x + r • y) = liftVector A x + r • liftVector A y := by
  simp only [liftVector, combination, zero_smul, add_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, add_smul, Finset.sum_add_distrib]
  rw [← Complex.coe_smul r, smul_add, smul_smul, Finset.smul_sum]
  simp only [smul_smul]
  abel

end Stokes
end KneserPoulsen
