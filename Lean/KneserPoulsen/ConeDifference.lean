module

public import KneserPoulsen.ConeDomination

/-!
§5. First differences of the matrix polynomial under bounded perturbations

Interpolation along a line only uses values at the nonnegative integers
from zero through n. Each of these values is controlled by a single
forward mass, with no bound on the initial second derivatives.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

theorem polynomial_linear_bound (p : ℝ[X]) : ∃ A : ℝ, 0 < A ∧
    ∀ t : ℝ, |t| ≤ 1 → |p.eval t - p.eval 0| ≤ A * |t| := by
  have hd : X ∣ p - C (p.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨q, hq⟩ := hd
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    q.continuous.continuousOn
  refine ⟨|a|+1, by positivity, fun t ht => ?_⟩
  have he := ha t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at he
  rw [← show (C (p.eval 0)).eval t = p.eval 0 from eval_C, ← eval_sub, hq, eval_mul, eval_X, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (he.trans ((le_abs_self _).trans (lt_add_one _).le))
    (abs_nonneg _)

theorem polynomial_change (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p : ℝ[X]), p.natDegree ≤ n → ∀ M : ℝ, 0 ≤ M →
      (∀ i : ℕ, i ≤ n → |p.eval (i : ℝ)| ≤ M) →
      ∀ t : ℝ, |t| ≤ 1 → |p.eval t - p.eval 0| ≤ A * |t| * M := by
  choose a ha hb using fun i => polynomial_linear_bound (RealRoots.basis n i)
  let S := Finset.range (n+1)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨∑ i ∈ S, a i, Finset.sum_pos (fun i _ => ha i) hs, ?_⟩
  intro p hp M hM hm t ht
  have he (x : ℝ) : p.eval x = ∑ i ∈ S, p.eval (i : ℝ) * (RealRoots.basis n i).eval x := by
    simpa only [eval_finsetSum, eval_smul, smul_eq_mul] using
      congrArg (eval x) (RealRoots.interpolate hp)
  rw [he t, he 0, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul (hb i t ht) (hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (abs_nonneg _) (mul_nonneg (ha i).le (abs_nonneg _))

variable {L K r : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {u v : HeightJet n}

theorem forward_difference (hn : 2 ≤ n) :
    ∃ A : ℝ, 0 < A ∧ ∀ {B : Matrix (Fin n) (Fin n) ℝ} {u v : HeightJet n} {L K r t : ℝ},
    jetPair B u ∈ Γ n n → jetMatrix B v = jetLength v.1 • (identityDirection n).1 →
    jetLength v.1 ≤ L → 0 < r → 2 * L * (6 * (((n:ℝ)+1) * K)) < r →
    ∀ y w : symmetricMatrices n × ℝ, ‖y‖ ≤ K → ‖w‖ ≤ |t| * K → |t| ≤ 1 →
      |matrixForm n (jetPair B u + y + w) - matrixForm n (jetPair B u + y)| ≤
        A * |t| * matrixForm n (jetPair B (u + r • v)) := by
  obtain ⟨A, ha, hb⟩ := polynomial_change n
  refine ⟨A, ha, ?_⟩
  intro B u v L K r t hu hv hl hr hR y w hy hw ht
  have hK := (norm_nonneg _).trans hy
  have hm := (matrixForm_direction le_rfl).nonneg
    (zeroFloor_iff.mp (strictJets_subset _ (1:ℝ) _
      (strict_ambient_shift hn (zeroFloor_iff.mpr hu) hv hr)))
  by_cases ht' : t = 0
  · rw [ht', abs_zero, zero_mul] at hw
    rw [norm_le_zero_iff.mp hw, add_zero, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg ha.le (abs_nonneg _)) hm
  let d := t⁻¹ • w
  have hd : ‖d‖ ≤ K := by
    rw [show d = t⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr ht')).mpr hw
  obtain ⟨p, hp, _, he⟩ := (matrixForm_direction (le_refl n)).line (jetPair B u + y) d
  have hi (i : ℕ) (hin : i ≤ n) : |p.eval (i : ℝ)| ≤ matrixForm n (jetPair B (u + r • v)) := by
    rw [he, add_assoc]
    apply forward_perturbation hn hu hv hl _ hR
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), add_mul, one_mul, add_comm]
    exact add_le_add (mul_le_mul (by exact_mod_cast hin) hd (norm_nonneg _) (by positivity)) hy
  have h := hb p hp _ hm hi t ht
  rw [he, he, zero_smul, add_zero, show t • d = w from smul_inv_smul₀ ht' _] at h
  exact h

end KneserPoulsen
