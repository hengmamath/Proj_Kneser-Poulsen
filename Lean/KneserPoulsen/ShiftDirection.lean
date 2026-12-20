module

public import KneserPoulsen.MatrixDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2.4 (1). The derivative in an allowed direction

The scalar pair (α L I, ρ) belongs to the closed cone. Its contribution
is nonnegative. The remaining multiple of I is strictly positive by
Lemma 2.3.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

theorem scalarPair_fderiv (n : ℕ) (u : symmetricMatrices m × ℝ) (t ρ : ℝ) :
    fderiv ℝ (matrixForm n) u (scalarPair m t ρ) =
      t * deriv (fun a : ℝ => matrixPolynomial n (u.1.val + a • 1) u.2) 0 +
        ρ * deriv (matrixPolynomial n u.1.val) u.2 := by
  have he : scalarPair m t ρ = t • identityDirection m + ρ • ((0, 1) :
      symmetricMatrices m × ℝ) := by
    apply Prod.ext
    · change t • (identityDirection m).1 = t • (identityDirection m).1 +
        ρ • (0 : symmetricMatrices m)
      rw [smul_zero, add_zero]
    · change ρ = t • (0 : ℝ) + ρ • (1 : ℝ)
      simp
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    matrixForm_fderiv_I, matrixForm_fderiv_d]

theorem lemma_2_4_part_one (hn : 2 ≤ n)
    (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)
    {u : symmetricMatrices n × ℝ} (hu : u ∈ Γ n n) (hd : 0 < u.2)
    (hL : 0 < L) (hρ : |ρ| ≤ L) :
    let derivI := deriv (fun a : ℝ => matrixPolynomial n (u.1.val + a • 1) u.2) 0
    let derivD := deriv (matrixPolynomial n u.1.val) u.2
    (1 - α) * L * derivI ≤ L * derivI + ρ * derivD ∧ 0 < (1 - α) * L * derivI ∧
    ∀ t d' : ℝ, 0 < t → 0 < d' → d' ≤ u.2 + t * L →
      (u.1 + (t * L) • (identityDirection n).1, d') ∈ interior (Γ n n) := by
  have h := matrixForm_fderiv_nonneg le_rfl hu (scalarPair_bound hα hL hρ)
  rw [scalarPair_fderiv] at h
  have hI := (lemma_2_3_part_one (by omega) le_rfl hu hd).2.1
  have hT : u.1.val.IsSymm := u.1.property
  rw [← (matrix_identityDerivative n _ hT _).deriv] at hI
  dsimp only
  refine ⟨by linarith, mul_pos (mul_pos (sub_pos.mpr (largest_root_bounds hn hα).2) hL) hI, ?_⟩
  intro t d' ht hd' hle
  exact shift_interior hn hu hd hL ht (by rwa [abs_of_pos hd'])

end KneserPoulsen
