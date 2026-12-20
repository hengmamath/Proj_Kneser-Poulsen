module

public import KneserPoulsen.AmbientIntegral
public import KneserPoulsen.MainTheorems
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exact normalization by the surface area of the unit sphere

The constant uses the Gamma function as in (Ts). The measure is the
same polar surface measure used to state Theorem B.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory Real

def massConstant (n : ℕ) : ℝ :=
  Real.Gamma (n + 1 / 2) / (π ^ (((n : ℝ) + 1) / 2) * Real.Gamma (n / 2))

theorem massConstant_pos (hn : 0 < n) : 0 < massConstant n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

theorem area_unit_formula (n : ℕ) :
    (area n).real univ = 2 * π ^ (((n : ℝ)+1)/2) / Real.Gamma (((n : ℝ)+1)/2) := by
  have hp : 0 < ((n : ℝ)+1)/2 := by positivity
  have hg := Real.Gamma_pos_of_pos hp
  have he : (√π)^(n+1) = π ^ (((n : ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    push_cast
    congr 1
    ring
  rw [area, Measure.toSphere_real_apply_univ, finrank_euclideanSpace,
    measureReal_def, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, he, Real.Gamma_add_one hp.ne',
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem duplication_factor (hn : 0 < n) :
    Real.Gamma ((n : ℝ)/2) * Real.Gamma (((n : ℝ)+1)/2) =
      ((n-1).factorial : ℝ) * (2 / 2^n) * √π := by
  have hg : Real.Gamma n = ((n-1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.succ_sub_one]
  rw [show ((n : ℝ)+1)/2 = n/2+1/2 by ring, Real.Gamma_mul_Gamma_add_half,
    mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), hg, Real.rpow_sub zero_lt_two,
    Real.rpow_one, Real.rpow_natCast]

theorem massConstant_normalization (hn : 0 < n) :
    massConstant n * ((n-1).factorial : ℝ) / (2*n-1).doubleFactorial =
      1 / (area n).real univ := by
  have hg := Real.Gamma_pos_of_pos (show 0 < (n : ℝ)/2 by positivity)
  have hg' := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ)+1)/2 by positivity)
  have hf : 0 < ((2*n-1).doubleFactorial : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have he := duplication_factor hn
  field_simp at he
  rw [massConstant, Real.Gamma_nat_add_half, area_unit_formula]
  field_simp
  linarith

end KneserPoulsen
