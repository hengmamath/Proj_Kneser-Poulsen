module

public import KneserPoulsen.ScalarSection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the matrix polynomial and its differential

Use the operator norm on matrices for differentiation. Principal
minors are finite sums of products of continuous linear entries.
The differential at a cone point is nonnegative on cone directions.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

theorem smooth_matrixForm (n m : ℕ) :
    ContDiff ℝ ∞ (matrixForm n : symmetricMatrices m × ℝ → ℝ) := by
  have hentry (i j : Fin m) :
      ContDiff ℝ ∞ (fun x : symmetricMatrices m × ℝ => x.1.val i j) :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.comp
      ((symmetricMatrices m).subtypeL.contDiff.comp contDiff_fst)
  have hcoeff (k : ℕ) (hk : k ≤ Fintype.card (Fin m)) :
      ContDiff ℝ ∞ (fun x : symmetricMatrices m × ℝ => x.1.val.charpoly.coeff k) := by
    have he (x : symmetricMatrices m × ℝ) :=
      Matrix.charpoly_coeff_eq_sum_minors x.1.val (Fintype.card (Fin m) - k) (Nat.sub_le _ _)
    simp only [Nat.sub_sub_self hk] at he
    simp_rw [he, Matrix.det_apply']
    refine contDiff_const.mul (ContDiff.sum fun s _ => ContDiff.sum fun σ _ => ?_)
    exact contDiff_const.mul (contDiff_prod fun i _ => hentry (σ i) i)
  unfold matrixForm matrixPolynomial
  refine ContDiff.sum fun k hk => (contDiff_const.mul (contDiff_snd.pow _)).mul
    (contDiff_const.mul (hcoeff _ ?_))
  rw [Fintype.card_fin]
  rw [Finset.mem_range] at hk
  omega

theorem matrixForm_line_deriv (n : ℕ) (u v : symmetricMatrices m × ℝ) :
    HasDerivAt (fun t : ℝ => matrixForm n (u + t • v)) (fderiv ℝ (matrixForm n) u v) 0 := by
  have hd := ((smooth_matrixForm n m).differentiable (by simp))
    (u + (0 : ℝ) • v)
  have he : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u)
  simpa only [zero_smul, add_zero, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0 he

theorem matrixForm_fderiv_nonneg (hm : m ≤ n) {u v : symmetricMatrices m × ℝ}
    (hu : u ∈ Γ n m) (hv : v ∈ Γ n m) :
    0 ≤ fderiv ℝ (matrixForm n) u v := by
  apply ge_of_tendsto (matrixForm_line_deriv n u v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  rw [smul_eq_mul, zero_add, zero_smul, add_zero]
  exact mul_nonneg (inv_pos.mpr ha).le (sub_nonneg.mpr
    (matrixForm_le_add hm hu ((matrixForm_direction hm).scale hv ha.le)))

theorem matrixForm_fderiv_I (n : ℕ) (u : symmetricMatrices m × ℝ) :
    fderiv ℝ (matrixForm n) u (identityDirection m) =
      deriv (fun t : ℝ => matrixPolynomial n (u.1.val + t • 1) u.2) 0 := by
  have he := matrixForm_line_deriv n u (identityDirection m)
  simp_rw [matrixForm_shift] at he
  exact he.deriv.symm

theorem matrixForm_fderiv_d (n : ℕ) (u : symmetricMatrices m × ℝ) :
    fderiv ℝ (matrixForm n) u (0, 1) = deriv (matrixPolynomial n u.1.val) u.2 := by
  have he := matrixForm_line_deriv n u (0, 1)
  have hc : Differentiable ℝ (matrixPolynomial n u.1.val) := by
    unfold matrixPolynomial
    fun_prop
  have hcomp := (hc (u.2 + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add u.2)
  have he' : HasDerivAt (fun t : ℝ => matrixPolynomial n u.1.val (u.2 + t))
      (fderiv ℝ (matrixForm n) u (0, 1)) 0 := by
    simpa [matrixForm, Prod.smul_fst, Prod.smul_snd] using he
  exact he'.unique (by simpa [Function.comp_def] using hcomp)

end KneserPoulsen
