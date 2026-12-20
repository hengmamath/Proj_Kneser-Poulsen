module

public import KneserPoulsen.PolarShell

/-!
A continuous probability density in the radial variable with support in a fixed annulus.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat Radial
open scoped ENNReal NNReal

namespace Annulus

def tent (t : ℝ) := max 0 (min (t-1) (2-t))

theorem continuous_tent : Continuous tent := by unfold tent;fun_prop

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

theorem tent_pos {t : ℝ} : 0 < tent t ↔ t ∈ Ioo 1 2 := by
  simp [tent,lt_min_iff]

def mass (n : ℕ) := ∫ t : ℝ, t^n * tent t

def weight (n : ℕ) (t : ℝ) := tent t / mass n

theorem tent_support (n : ℕ) : Function.support (fun t => t^n * tent t) ⊆ Icc 1 2 := by
  intro t ht
  have he : tent t ≠ 0 := right_ne_zero_of_mul (Function.mem_support.mp ht)
  exact Ioo_subset_Icc_self (tent_pos.mp (lt_of_le_of_ne (tent_nonneg _) he.symm))

theorem continuous_moment (n : ℕ) : Continuous (fun t => t^n * tent t) :=
  (continuous_id.pow n).mul continuous_tent

theorem moment_compact (n : ℕ) : HasCompactSupport (fun t => t^n * tent t) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (tent_support n)

theorem moment_nonneg (n : ℕ) (t : ℝ) : 0 ≤ t^n * tent t := by
  rcases (tent_nonneg t).eq_or_lt with h|h
  · rw [← h,mul_zero]
  exact mul_nonneg (pow_nonneg (zero_le_one.trans (tent_pos.mp h).1.le) _) h.le

theorem mass_pos (n : ℕ) : 0 < mass n :=
  (continuous_moment n).integral_pos_of_hasCompactSupport_nonneg_ne_zero (moment_compact n)
    (moment_nonneg n) (mul_pos (pow_pos (by norm_num : (0:ℝ) < 3/2) _)
      (tent_pos.mpr (by constructor <;> norm_num))).ne'

theorem weight_pos {r : ℝ} : 0 < weight n r ↔ r ∈ Ioo 1 2 := by
  rw [weight,lt_div_iff₀ (mass_pos n), zero_mul,tent_pos]

theorem weight_ne {r : ℝ} : weight n r ≠ 0 ↔ r ∈ Ioo 1 2 := by
  rw [← weight_pos (n := n)]
  rw [ne_comm]
  exact (div_nonneg (tent_nonneg r) (mass_pos n).le).lt_iff_ne.symm

theorem weight_nonneg (n : ℕ) (t : ℝ) : 0 ≤ weight n t :=
  div_nonneg (tent_nonneg t) (mass_pos n).le

theorem weight_continuous (n : ℕ) : Continuous (weight n) :=
  continuous_tent.div_const _

theorem integral_weight (n : ℕ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^n) * ENNReal.ofReal (weight n t)) = 1 := by
  have hi := ((continuous_moment n).integrable_of_hasCompactSupport (μ := volume)
    (moment_compact n)).div_const (mass n)
  have he : ∀ t, ENNReal.ofReal (t^n) * ENNReal.ofReal (weight n t) =
      ENNReal.ofReal ((t^n * tent t) / mass n) := by
    intro t
    rw [← ENNReal.ofReal_mul' (weight_nonneg n t),weight,mul_div_assoc]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall fun t => div_nonneg (moment_nonneg n t) (mass_pos n).le),
    integral_div,setIntegral_eq_integral_of_forall_compl_eq_zero,← mass,
    div_self (mass_pos n).ne', ENNReal.ofReal_one]
  intro t ht
  by_contra h
  exact ht (zero_lt_one.trans_le (tent_support n (Function.mem_support.mpr h)).1)

end Annulus
end KneserPoulsen
