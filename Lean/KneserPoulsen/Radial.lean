module

public import KneserPoulsen.MainTheorems
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §11.1. Homogeneous extension and normalization outside the unit ball -/

public section
open Metric NormedSpace

namespace KneserPoulsen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (11.3), expanded with both radial and angular contributions. -/
theorem ray_dist_sq (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (s t : ℝ) :
    dist (s • x) (t • y) ^ 2 = (s - t) ^ 2 + s * t * dist x y ^ 2 := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hx, hy,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- Radial projection restricted to the exterior of the unit ball is nonexpansive. -/
theorem normalize_dist_le (x y : E) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    dist (normalize x) (normalize y) ≤ dist x y := by
  have hx' : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hy' : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hy)
  have hd := ray_dist_sq _ _ (norm_normalize hx') (norm_normalize hy') ‖x‖ ‖y‖
  rw [norm_smul_normalize, norm_smul_normalize] at hd
  apply le_of_sq_le_sq _ dist_nonneg
  rw [hd]
  exact le_add_of_nonneg_of_le (sq_nonneg _)
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy))

/-- A nonexpansive sphere map extends to the ambient space by preserving lengths. -/
theorem radial_extension {n : ℕ} (e : Sphere n) (f : Sphere n → Sphere n)
    (hf : LipschitzWith 1 f) :
    ∃ F : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)),
      LipschitzWith 1 F ∧ ∀ x : Sphere n, F x.val = (f x).val := by
  have hex : ∀ v : EuclideanSpace ℝ (Fin (n+1)), ∃ x : Sphere n, ‖v‖ • x.val = v := by
    intro v
    by_cases hv : v = 0
    · exact ⟨e, by simp [hv]⟩
    · exact ⟨⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hv)⟩,
        norm_smul_normalize v⟩
  choose u hu using hex
  refine ⟨fun v => ‖v‖ • (f (u v)).val, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [NNReal.coe_one, one_mul]
    have hd : dist (f (u v)).val (f (u w)).val ≤ dist (u v).val (u w).val := by
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using hf.dist_le_mul (u v) (u w)
    have h := ray_dist_sq _ _ (norm_eq_of_mem_sphere (u v)) (norm_eq_of_mem_sphere (u w)) ‖v‖ ‖w‖
    rw [hu, hu] at h
    apply le_of_sq_le_sq _ dist_nonneg
    rw [h, ray_dist_sq _ _ (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hd) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  · intro x
    have hx : u x.val = x := Subtype.ext (by simpa using hu x.val)
    simp [hx]

end KneserPoulsen
