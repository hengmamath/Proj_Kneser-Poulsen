module

public import KneserPoulsen.NormalLine

/-!
# An integrable majorant for every coordinate of the pullback

The numerator is bounded by the operator norm of the alternating
determinant evaluated on tangent vectors of unit length.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

theorem determinant_bound {x : Fin (n+3) → ℝ} {C : ℝ}
    (h : ‖fderiv ℝ ζ x‖ ≤ C) (i : Fin (n+3)) :
    ‖(Matrix.of (fun j => fderiv ℝ ζ x ((i.removeNth basisVector) j))).det‖ ≤
      ‖determinant (n+2)‖ * C^(n+2) := by
  rw [← determinant_apply]
  have he (j : Fin (n+2)) : ‖fderiv ℝ ζ x ((i.removeNth basisVector) j)‖ ≤ C := by
    apply ((fderiv ℝ ζ x).le_opNorm _).trans
    simpa only [Fin.removeNth_apply, basisVector, Pi.norm_single, norm_one, mul_one] using h
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (determinant (n+2)).le_opNorm_mul_prod_of_le
      (m := fun j => fderiv ℝ ζ x ((i.removeNth basisVector) j)) (b := fun _ => C) he

theorem axis_apply (x : Fin (n+3) → ℝ) (t : ℝ) :
    (x + t • basisVector (axis n)) (axis n) = x (axis n) + t := by
  simp [basisVector]

theorem NormalLine.uniform_coeff (h : NormalLine ζ) (hn : 2 ≤ n)
    {K : Set (Fin (n+3) → ℝ)} (hK : IsCompact K) (h0 : ∀ x ∈ K, x (axis n) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ t : ℝ, ∀ i : Fin (n+3),
      ‖pull ζ (x + t • basisVector (axis n)) (i.removeNth basisVector)‖ ≤
        C * (1+t^2)⁻¹ := by
  obtain ⟨M,hM,hm⟩ := h.uniform_derivative hK
  refine ⟨‖determinant (n+2)‖ * M^(n+2) * 2^n, by positivity, fun x hx t i => ?_⟩
  have hl := h.lower (x + t • basisVector (axis n))
  rw [axis_apply, h0 _ hx, zero_add] at hl
  have hc := determinant_bound (hm x hx t) i
  rw [mul_pow M, ← mul_assoc] at hc
  rw [pull_apply, norm_div, norm_pow]
  have hi := hc.trans (mul_le_mul_of_nonneg_left (degree_bound hn t) (by positivity))
  have he := pow_le_pow_left₀ (by positivity) hl (n+1)
  apply (div_le_div₀ (by positivity) hi (by positivity) he).trans
  rw [pow_succ (1+t^2) n]
  have ht : 0 < 1+t^2 := by positivity
  field_simp
  exact le_rfl

theorem insert_add (y : Fin n → ℝ) (i : Fin (n+1)) (t : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i t y =
      Fin.insertNth (α := fun _ => ℝ) i 0 y + t • basisVector i := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [basisVector]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  simp [basisVector, Fin.succAbove_ne]

theorem cap_bound (h : NormalLine ζ) (hn : 2 ≤ n)
    (a b : Fin n → ℝ) (r s u v : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ, ‖cap (pull ζ) a b r s u v t‖ ≤ M * (1+t^2)⁻¹ := by
  let K := Icc (head r (head u a)) (head s (head v b))
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨C,_,hC⟩ := h.uniform_coeff hn (hK.image (continuous_insert (axis n) 0)) (by
    rintro _ ⟨y,_,rfl⟩; simp)
  refine ⟨C * volume.real K, fun t => ?_⟩
  rw [cap, mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro y hy
  rw [signed, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, insert_add]
  exact hC _ (mem_image_of_mem _ hy) t (axis n)

end Stokes
end KneserPoulsen
