module

public import KneserPoulsen.KernelIntegral

/-!
§7.1. The total integral of the limiting density is one.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

def kernel (x : Space (n+1)) : ℝ :=
  massConstant n / jetLength x ^ (2*n+1)

theorem kernel_eq (x : Space (n+1)) :
    kernel x = massConstant n * (1 + ‖x‖ ^ 2) ^ (-((n:ℝ) + 1/2)) := by
  have h : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [kernel, jetLength, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h.le, Real.rpow_neg h.le,
    div_eq_mul_inv]
  push_cast
  ring_nf

theorem kernel_nonneg (hn : 0 < n) (x : Space (n+1)) : 0 ≤ kernel x :=
  div_nonneg (massConstant_pos hn).le (pow_pos (jetLength_pos _) _).le

theorem kernel_total (hn : 0 < n) : (∫ x : Space (n+1), kernel x) = 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : (Module.finrank ℝ (Space (n+1)) : ℝ) / 2 < (n:ℝ)+1/2 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_succ]
    linarith
  simp_rw [kernel_eq]
  rw [integral_const_mul, kernel_integral _ one_pos hp, finrank_euclideanSpace_fin,
    Nat.cast_succ, Real.one_rpow, mul_one, show (n:ℝ)+1/2-((n:ℝ)+1)/2 = n/2 by ring,
    massConstant]
  have h₁ := Real.Gamma_pos_of_pos (show 0 < (n:ℝ)+1/2 by positivity)
  have h₂ := Real.Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  field_simp

theorem kernel_integrable (hn : 0 < n) : Integrable (kernel (n := n)) :=
  Integrable.of_integral_ne_zero ((kernel_total hn).trans_ne one_ne_zero)

theorem kernel_slice (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, (∫ x : Space n, massConstant n *
      (1 + t ^ 2 + ‖x‖ ^ 2) ^ (-((n:ℝ)+1/2))) = C * capDensity n t := by
  have hp : (Module.finrank ℝ (Space n) : ℝ) / 2 < (n:ℝ)+1/2 := by
    rw [finrank_euclideanSpace_fin]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨massConstant n * (π ^ ((Module.finrank ℝ (Space n) : ℝ)/2) *
    Real.Gamma ((n:ℝ)+1/2-(Module.finrank ℝ (Space n) : ℝ)/2) / Real.Gamma ((n:ℝ)+1/2)), ?_⟩
  intro t
  rw [integral_const_mul, kernel_integral _ (by positivity : 0 < 1+t^2) hp, capDensity,
    show (Module.finrank ℝ (Space n) : ℝ)/2 - ((n:ℝ)+1/2) = -((n:ℝ)+1)/2 by
      rw [finrank_euclideanSpace_fin]; ring, mul_assoc (massConstant n)]

end PointCap
end KneserPoulsen
