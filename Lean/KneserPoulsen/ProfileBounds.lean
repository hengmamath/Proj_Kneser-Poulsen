module

public import KneserPoulsen.LiftProfile

/-!
§10.3. Uniform control of both logarithmically rescaled derivatives
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Lift

theorem profile_pos {t : ℝ} (ht : 0 < t) : 0 < profile t :=
  add_pos_of_pos_of_nonneg ht (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem profile_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |t * deriv profile t / profile t| ≤ C ∧
      |t ^ 2 * deriv (deriv profile) t / profile t| ≤ C := by
  have hp : ∀ t ∈ Icc (1 : ℝ) 2, profile t ≠ 0 := fun _ h =>
    (profile_pos (zero_lt_one.trans_le h.1)).ne'
  have hc := profile_smooth.continuous
  have hd := profile_deriv_smooth.continuous
  have he := (contDiff_infty_iff_deriv.mp profile_deriv_smooth).2.continuous
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_id.mul hd).continuousOn.div hc.continuousOn hp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_id.pow 2).mul he).continuousOn.div hc.continuousOn hp)
  refine ⟨max 2 (max A B), lt_max_of_lt_left (by norm_num), fun t ht => ?_⟩
  rcases le_or_gt t 2 with h | h
  · have ha := hA t ⟨ht,h⟩
    have hb := hB t ⟨ht,h⟩
    simp only [Real.norm_eq_abs] at ha hb
    exact ⟨ha.trans (le_max_left _ _ |>.trans (le_max_right _ _)),
      hb.trans (le_max_right _ _ |>.trans (le_max_right _ _))⟩
  obtain ⟨h₀,h₁,h₂⟩ := profile_quadratic h
  have hpos := zero_lt_one.trans_le ht
  rw [h₀, h₁, h₂, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  constructor
  · exact le_max_of_le_left ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · exact le_max_of_le_left ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem φ_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ t : ℝ, L k ≤ t →
      |t * deriv (φ k) t / φ k t| ≤ C ∧
      |t ^ 2 * deriv (deriv (φ k)) t / φ k t| ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_bound
  refine ⟨C,hC,fun k t ht => ?_⟩
  have hp := L_pos k
  obtain ⟨h₁,h₂⟩ := h _ ((one_le_div hp).mpr ht)
  rw [φ_deriv₂, φ_deriv, φ_eq]
  constructor
  · convert h₁ using 2
    ring
  · convert h₂ using 2
    ring

end Lift
end KneserPoulsen
