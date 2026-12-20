module

public import KneserPoulsen.GraphContinuity

/-!
Orthogonal changes of tangent frame preserve the graph polynomial even at singular derivatives.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory WeakJacobian
open scoped NNReal

namespace GraphPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix ι ι ℝ} {V : Matrix ι (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}

variable {T : Matrix (Fin n) (Fin n) ℝ}

theorem block_conjugate (hT : T * Tᴴ = 1) (a : ℝ) :
    (fromBlocks U (V*T) (V*T)ᴴ (Matrix.scalar (Fin n) a - Tᴴ * D * T)).det =
      (fromBlocks U V Vᴴ (Matrix.scalar (Fin n) a - D)).det := by
  let X := fromBlocks U V Vᴴ (Matrix.scalar (Fin n) a - D)
  let A := fromBlocks (1 : Matrix ι ι ℝ) 0 0 T
  let B := fromBlocks (1 : Matrix ι ι ℝ) 0 0 Tᴴ
  have h₁ : Tᴴ * T = 1 := mul_eq_one_comm.mp hT
  have h₂ : A * B = 1 := by
    simp only [A,B,fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,hT,fromBlocks_one]
  have h₃ : B * X * A =
      fromBlocks U (V*T) (V*T)ᴴ (Matrix.scalar (Fin n) a - Tᴴ * D * T) := by
    simp only [A,B,X,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,
      Matrix.mul_zero,add_zero,zero_add,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.mul_smul,Matrix.smul_mul,h₁,smul_zero,sub_zero]
  rw [← h₃, Matrix.det_mul, Matrix.det_mul, mul_comm B.det, mul_assoc, mul_comm B.det,
    ← Matrix.det_mul,h₂,det_one,mul_one]

theorem density_conjugate (hT : T * Tᴴ = 1) :
    density U (V*T) (Tᴴ * D * T) d γ ε = density U V D d γ ε := by
  simp only [density,numerator,coefficient,block_conjugate hT]

end GraphPolynomial
end KneserPoulsen
