module

public import KneserPoulsen.BranchProduct

/-!
§6.3. A strict density gap depending on first jets alone.

The determinant term also covers the zero density level. No compactness
or uniform upper bound on the Hessian is needed.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


theorem matrixForm_floor {T : symmetricMatrices n} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ht : 0 ≤ t) (htd : t ≤ d) (hu : (T,d) ∈ Γ n n) :
    (1 - t/d) ^ n * (1 / (2 * (n:ℝ) - 1)) ^ n ≤ matrixPolynomial n T.val t := by
  have hd' := zero_lt_one.trans_le hd
  have ha := sub_nonneg.mpr ((div_le_one hd').mpr htd)
  have hh := matrixForm_direction (le_refl n)
  have h₀ := reduce_scalar le_rfl hu hd' (by rw [abs_zero]; exact hd'.le : |(0:ℝ)| ≤ d)
  have he : (1 - t/d) • (T,(0:ℝ)) + (t/d) • (T,d) = (T,t) := by
    apply Prod.ext
    · change (1 - t/d) • T + (t/d) • T = T
      rw [← add_smul,sub_add_cancel,one_smul]
    · change (1-t/d)*0 + (t/d)*d = t
      rw [mul_zero,zero_add,div_mul_cancel₀ _ hd'.ne']
  have hl := matrixForm_le_add le_rfl (hh.scale h₀ ha) (hh.scale hu (div_nonneg ht hd'.le))
  rw [he, hh.homogeneous, show matrixForm n (T,0) = T.val.det from matrixPolynomial_det n _] at hl
  exact (mul_le_mul_of_nonneg_left (det_floor hn hd hu) (pow_nonneg ha n)).trans hl

def densityFloor (n : ℕ) (γ ε d t : ℝ) : ℝ :=
  max (ε * d ^ (2*n+1)) (γ * ((1-t/d) ^ n * (1 / (2 * (n:ℝ) - 1)) ^ n)) /
    t ^ (2*n+1)

theorem densityFloor_continuous (n : ℕ) (γ ε : ℝ) (hd : 0 < d) (ht : 0 < t) :
    ContinuousAt (fun p : ℝ × ℝ => densityFloor n γ ε p.1 p.2) (d,t) := by
  unfold densityFloor
  fun_prop (disch := simp only; positivity)

theorem densityFloor_strict (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (ht : 0 < t) (htd : t < d) : ε < densityFloor n γ ε d t := by
  rw [densityFloor,lt_div_iff₀ (by positivity)]
  rcases hε.eq_or_lt with he|he
  · subst ε
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < 2 * (n:ℝ) - 1 := by linarith
    have hq : 0 < 1 - t / d := sub_pos.mpr ((div_lt_one (ht.trans htd)).mpr htd)
    rw [zero_mul]
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ htd ht.le (by omega)) he)

theorem densityFloor_le (hn : 2 ≤ n) (hγ : 0 < γ) (hd : 1 ≤ d)
    {B : Matrix (Fin n) (Fin n) ℝ} {u : HeightJet n}
    (ht : jetLength u.1 ≤ d) (hu : (jetMatrix B u,d) ∈ admissiblePairs n (ε/γ)) :
    densityFloor n γ ε d (jetLength u.1) ≤ jetDensity B γ u := by
  have ht' := jetLength_pos u.1
  have hp : ε / γ * d ^ (2*n+1) ≤ matrixPolynomial n (jetMatrix B u).val d := hu.2.2
  rw [div_mul_eq_mul_div,div_le_iff₀ hγ] at hp
  rw [densityFloor,jetDensity,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine max_le ?_ (mul_le_mul_of_nonneg_left (matrixForm_floor hn hd ht'.le ht hu.1) hγ.le)
  rw [mul_comm γ]
  exact hp.trans (mul_le_mul_of_nonneg_right (reduce_scalar_le le_rfl (by omega) hu.1
    (zero_lt_one.trans_le hd) ((abs_of_pos ht').trans_le ht)) hγ.le)

end KneserPoulsen
