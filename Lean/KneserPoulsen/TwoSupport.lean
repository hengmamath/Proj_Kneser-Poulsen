module

public import KneserPoulsen.TwoMonotone

/-!
A uniform quadratic support on the entire ambient space.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable [FiniteDimensional ℝ E] {K δ : ℝ}

namespace TwoBound

variable (h : TwoBound H K)
include h

theorem support (x z : E) :
    H x + ⟪gradient H x,z-x⟫ - K * ‖z-x‖^2 / 2 ≤ H z := by
  let v := z - x
  let g := fun t : ℝ => H (x+t • v) - ⟪gradient H x,v⟫ * t + K * ‖v‖^2 * t^2 / 2
  let d := fun t : ℝ => ⟪gradient H (x+t • v),v⟫ - ⟪gradient H x,v⟫ + K * ‖v‖^2 * t
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have h₁ := (h.diff (x+t • v)).hasFDerivAt.comp_hasDerivAt t hline
    have h₂ := (hasDerivAt_id' t).const_mul ⟪gradient H x,v⟫
    have h₃ := (((hasDerivAt_id' t).pow 2).const_mul (K*‖v‖^2)).div_const 2
    convert (h₁.sub h₂).add h₃ using 1
    · rfl
    · simp [d,inner_gradient_left]
      ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => hg r)
  have hl := h.slope_mono x v ht.1.le
  have hv : x + v = z := add_sub_cancel _ _
  simp only [d,g,zero_smul,one_smul,add_zero,hv,mul_one,mul_zero,one_pow,
    zero_pow (by decide : 2 ≠ 0), sub_zero,div_one,zero_div] at he hl
  change H x + ⟪gradient H x,v⟫ - K * ‖v‖^2 / 2 ≤ H z
  linarith

def forward (H : E → ℝ) (δ : ℝ) (x : E) := x + δ • gradient H x

theorem growth (hδ : 0 < δ) (hk : δ * K ≤ 1/2) (x z : E) :
    ‖x‖^2 / 2 + δ * H x - ⟪x,forward H δ x⟫ + ‖z-x‖^2 / 4 ≤
      ‖z‖^2 / 2 + δ * H z - ⟪z,forward H δ x⟫ := by
  have hl := mul_le_mul_of_nonneg_left (h.support x z) hδ.le
  have he := mul_le_mul_of_nonneg_right hk (sq_nonneg ‖z-x‖)
  simp only [forward, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_sub_right] at hl ⊢
  rw [real_inner_comm x (gradient H x),real_inner_comm z (gradient H x)] at hl
  linarith [norm_sub_sq_real z x]

end TwoBound
end Radial
end KneserPoulsen
