module

public import KneserPoulsen.WeakParameter

/-!
A block determinant formula for the graph density. All expressions make sense for singular derivatives.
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


def coefficient (U : Matrix ι ι ℝ) (V : Matrix ι (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (RealRoots.basis n i).coeff k *
    (fromBlocks U V Vᴴ (Matrix.scalar (Fin n) (i:ℝ)-D)).det

def numerator (U : Matrix ι ι ℝ) (V : Matrix ι (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n/2+1), c n k * d ^ (2*k) *
    ((-1:ℝ) ^ (n-2*k) * coefficient U V D (2*k))

def density (U : Matrix ι ι ℝ) (V : Matrix ι (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (d γ ε : ℝ) :=
  γ / d ^ (2*n+1) * numerator U V D d - ε * U.det

theorem coefficient_eq (hU : IsUnit U) (k : ℕ) :
    coefficient U V D k = U.det * (D + Vᴴ * U⁻¹ * V).charpoly.coeff k := by
  let T := D + Vᴴ * U⁻¹ * V
  have hp : T.charpoly.natDegree ≤ n := by simp
  have he : T.charpoly.coeff k = ∑ i ∈ Finset.range (n+1),
      T.charpoly.eval (i:ℝ) * (RealRoots.basis n i).coeff k := by
    simpa only [finsetSum_coeff,← C_mul',coeff_C_mul] using
      congrArg (fun p : ℝ[X] => p.coeff k) (RealRoots.interpolate hp)
  change coefficient U V D k = U.det * T.charpoly.coeff k
  rw [he,Finset.mul_sum,coefficient]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_block_inverse U V Vᴴ _ hU,Matrix.eval_charpoly,sub_sub]
  unfold T
  ring

theorem numerator_eq (hU : IsUnit U) :
    numerator U V D d = U.det * matrixPolynomial n (D + Vᴴ * U⁻¹ * V) d := by
  rw [numerator,matrixPolynomial,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coefficient_eq hU]; ring

theorem density_eq (hU : IsUnit U) :
    density U V D d γ ε =
      U.det * (γ / d ^ (2*n+1) * matrixPolynomial n (D + Vᴴ * U⁻¹ * V) d - ε) := by
  rw [density,numerator_eq hU]
  ring

end GraphPolynomial
end KneserPoulsen
