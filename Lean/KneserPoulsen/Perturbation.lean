module

public import KneserPoulsen.MatrixOrderBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 2.4 (3). Bounded perturbations of the matrix and scalar

Translate the perturbed pair forward by K times the identity. This
point is in the cone, so reflection of its shift polynomial controls
the original value, even if the original perturbed pair was outside.
A further cone comparison reduces everything to a shift of size 3K.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

variable {K : ℝ}

theorem derivative_growth (n : ℕ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, ∀ d : ℝ, OnBranch n s d → 1 ≤ d →
      (eigenvalueShift n s d).derivative.eval K ≤ C * identityDerivative n s d := by
  obtain ⟨C, hC, h⟩ := derivative_growth_one n K
  refine ⟨C, hC, ?_⟩
  intro s d hs hd
  have hp := zero_lt_one.trans_le hd
  have hu := hs.normalize hp
  apply le_of_mul_le_mul_left _ hp
  unfold identityDerivative
  rw [derivative_rescale n s hp, mul_left_comm d, derivative_rescale n s hp, zero_div,
    mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le _)
  exact (Shift.eval_mono (Shift.derivative_nonneg hu.coeff_nonneg) (div_nonneg hK hp.le)
    (div_le_self hK hd)).trans (h _ hu)

theorem cone_reflection {u : symmetricMatrices n × ℝ} (hu : u ∈ Γ n n) (hK : 0 ≤ K) :
    |matrixForm n (u + (-K) • identityDirection n) - matrixForm n u| ≤
      matrixForm n (u + K • identityDirection n) - matrixForm n u := by
  have hs := (onBranch_iff le_rfl u).mpr hu
  have hT : u.1.val.IsSymm := u.1.property
  have h := Shift.reflection hs.coeff_nonneg hK
  rw [matrixForm_shift, matrixForm_shift, matrixPolynomial_shift hT, matrixPolynomial_shift hT]
  rw [shift_eval_zero, ← matrixPolynomial_eq_eigenPolynomial hT] at h
  exact h

theorem perturbation_comparison {u v : symmetricMatrices n × ℝ} (hu : u ∈ Γ n n)
    (hK : 0 ≤ K) (h₁ : K • identityDirection n + v ∈ Γ n n)
    (h₂ : K • identityDirection n - v ∈ Γ n n) :
    |matrixForm n (u + v) - matrixForm n u| ≤
      matrixForm n (u + (3 * K) • identityDirection n) - matrixForm n u := by
  let w := u + (K • identityDirection n + v)
  have hw : w ∈ Γ n n := (matrixForm_direction le_rfl).add hu h₁
  have he : w + (-K) • identityDirection n = u + v := by
    unfold w
    rw [neg_smul K (identityDirection n)]
    abel
  have hinc : matrixForm n u ≤ matrixForm n w := matrixForm_le_add le_rfl hu h₁
  have hk : w + K • identityDirection n ∈ Γ n n :=
    (matrixForm_direction le_rfl).add hw
      ((matrixForm_direction le_rfl).scale (Garding.strict_subset (matrixForm_direction le_rfl).self_mem) hK)
  have hb := matrixForm_le_add le_rfl hk h₂
  have ha : w + K • identityDirection n + (K • identityDirection n - v) =
      u + (3 * K) • identityDirection n := by
    unfold w
    rw [show 3 * K = K + K + K by ring, add_smul, add_smul]
    abel
  rw [ha] at hb
  have hr := cone_reflection hw hK
  rw [he] at hr
  calc
    _ ≤ |matrixForm n (u + v) - matrixForm n w| + |matrixForm n w - matrixForm n u| :=
      abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr hinc)]; linarith

theorem lemma_2_4_part_three (hn : 2 ≤ n) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : symmetricMatrices n × ℝ, u ∈ Γ n n → 1 ≤ u.2 →
      ∀ V : symmetricMatrices n, ∀ ρ : ℝ, ‖V.val‖ + |ρ| ≤ K →
        |matrixPolynomial n (u.1.val + V.val) (u.2 + ρ) - matrixPolynomial n u.1.val u.2| ≤
        C * deriv (fun t : ℝ => matrixPolynomial n (u.1.val + t • 1) u.2) 0 := by
  by_cases hK : 0 ≤ K
  · have hk : 0 ≤ 3 * K := by positivity
    obtain ⟨C, hC, hg⟩ := derivative_growth n hk
    refine ⟨3 * K * C + 1, by positivity, ?_⟩
    intro u hu hd V ρ hv
    have hT : u.1.val.IsSymm := u.1.property
    have hs := (onBranch_iff le_rfl u).mpr hu
    have hD := hs.identity_pos (by rw [charpoly_roots_card hT]; omega)
      (zero_lt_one.trans_le hd)
    have hb := perturbation_comparison hu hK (bounded_direction_add hn hv) (bounded_direction hn hv)
    have he : matrixForm n (u + (3 * K) • identityDirection n) - matrixForm n u ≤
        3 * K * (eigenvalueShift n u.1.val.charpoly.roots u.2).derivative.eval (3 * K) := by
      rw [matrixForm_shift, matrixPolynomial_shift hT]
      have hi := Shift.increment hs.coeff_nonneg hk
      rw [shift_eval_zero, ← matrixPolynomial_eq_eigenPolynomial hT] at hi
      exact hi
    rw [(matrix_identityDerivative n _ hT _).deriv]
    refine hb.trans (he.trans ?_)
    rw [add_mul, one_mul, mul_assoc (3 * K) C]
    exact (mul_le_mul_of_nonneg_left (hg _ _ hs hd) hk).trans
      (le_add_of_nonneg_right hD.le)
  · refine ⟨1, one_pos, ?_⟩
    intro u hu hd V ρ hv
    exact (hK ((add_nonneg (norm_nonneg _) (abs_nonneg _)).trans hv)).elim

end KneserPoulsen
