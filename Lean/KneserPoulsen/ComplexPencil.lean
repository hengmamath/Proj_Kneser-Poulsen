module

public import KneserPoulsen.DeterminantSeries

/-!
# The complex determinant pencil and the original integration variable

Restoring t = d x gives the power 2n+1, with the zeroth moment
independent of both the matrix and its length parameter.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace SeriesIntegral

variable (T : Matrix (Fin n) (Fin n) ℝ)

def pencil (W S : Matrix (Fin n) (Fin n) ℝ) (d t : ℝ) : ℂ :=
  (W.map Complex.ofRealHom + (Complex.I * t) • S.map Complex.ofRealHom).det /
    ((d:ℂ)^2 + (t:ℂ)^2)^(n+1)

theorem scale_pencil (d x : ℝ) :
    pencil T 1 d (d*x) = scaledTerm T d x / ((d:ℂ)^2)^(n+1) := by
  rw [pencil, scaledTerm, Matrix.map_one _ (map_zero _) (map_one _), div_div,
    ← mul_pow, Complex.ofReal_mul, mul_comm (1+(x:ℂ)^2), mul_add, mul_one, mul_pow (d:ℂ)]

theorem integrable_pencil (hd : 0 < d) : Integrable (pencil T 1 d) := by
  have h := (((scaled_formula T d).1).div_const (((d:ℂ)^2)^(n+1))).comp_mul_left' (inv_ne_zero hd.ne')
  refine h.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← scale_pencil, mul_inv_cancel_left₀ hd.ne']

theorem pencil_formula (hd : 0 < d) :
    (∫ t : ℝ, pencil T 1 d t) =
      ((matrixPolynomial n T d / d^(2*n+1) * moment n 0 : ℝ) : ℂ) := by
  have h := Measure.integral_comp_mul_left (pencil T 1 d) d
  simp only [scale_pencil, integral_div, (scaled_formula T d).2, abs_of_pos (inv_pos.mpr hd),
    Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div] at h
  have hd' : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [eq_div_iff hd'] at h
  rw [← h]
  push_cast
  field_simp
  ring

variable {B W S : Matrix (Fin n) (Fin n) ℝ}

theorem congruence_det (hB : Bᴴ * S * B = 1) (z : ℂ) :
    (W.map Complex.ofRealHom + z • S.map Complex.ofRealHom).det =
      (S.det : ℂ) * ((Bᴴ * W * B).map Complex.ofRealHom +
        z • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  have h : (S.det:ℂ) * ((Bᴴ.map Complex.ofRealHom).det * (B.map Complex.ofRealHom).det) = 1 := by
    have he := congrArg Matrix.det hB
    rw [det_mul, det_mul, det_one] at he
    change Complex.ofRealHom S.det * ((Complex.ofRealHom.mapMatrix Bᴴ).det *
      (Complex.ofRealHom.mapMatrix B).det) = _
    rw [← RingHom.map_det, ← RingHom.map_det, ← _root_.map_mul, ← _root_.map_mul,
      show S.det * (Bᴴ.det * B.det) = 1 by rw [← he]; ring, _root_.map_one]
  have hm : (Bᴴ.map Complex.ofRealHom) *
      (W.map Complex.ofRealHom + z • S.map Complex.ofRealHom) * B.map Complex.ofRealHom =
      (Bᴴ * W * B).map Complex.ofRealHom + z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hB,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← hm, det_mul, det_mul]
  linear_combination -(W.map Complex.ofRealHom + z • S.map Complex.ofRealHom).det * h

theorem pencil_congruence (hB : Bᴴ * S * B = 1) (d t : ℝ) :
    pencil W S d t = (S.det : ℂ) * pencil (Bᴴ * W * B) 1 d t := by
  rw [pencil, congruence_det hB, pencil, Matrix.map_one _ (map_zero _) (map_one _),
    mul_div_assoc]

end SeriesIntegral
end KneserPoulsen
