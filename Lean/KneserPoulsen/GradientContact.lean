module

public import KneserPoulsen.ClosedHeights

/-!
A second derivative test for the radial component of a homogeneous gradient.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

variable {F : E → ℝ} (hf : SmoothOne F) (hθ : θ ≠ 0)

include hf hθ in
theorem second_gradient_contact (v : E) :
    SecondAtZero (fun t : ℝ => ⟪θ, gradient F (θ + t • v)⟫)
      (-⟪fderiv ℝ (gradient F) θ v, v⟫) := by
  let H := fun y => ⟪fderiv ℝ (gradient F) y v, v⟫
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => θ + s • v) v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add θ)
  refine ⟨fun t => -t * H (θ + t • v), ?_, ?_⟩
  · have he := (ht 0).continuousAt.tendsto
    rw [zero_smul, add_zero] at he
    filter_upwards [he.eventually (eventually_ne_nhds hθ)] with t hy
    have h := (hasDerivAt_const t θ).inner ℝ
      ((hf.diff_gradient hy).hasFDerivAt.comp_hasDerivAt t (ht t))
    have ha := hf.tangent hy v
    rw [inner_add_left, real_inner_smul_left, real_inner_comm _ v] at ha
    simp only [inner_zero_left, add_zero, Function.comp_def] at h
    unfold H
    rw [neg_mul, ← eq_neg_of_add_eq_zero_left ha]
    exact h
  · have hd : DifferentiableAt ℝ H θ := by
      have hg : ContDiffAt ℝ ∞ (fderiv ℝ (gradient F)) θ :=
        (hf.smooth_gradient hθ).fderiv_right (by simp)
      exact (((hg.clm_apply contDiffAt_const).inner ℝ contDiffAt_const).differentiableAt (by simp))
    have ha := (hasDerivAt_id' (0:ℝ)).neg.mul (Stokes.directional hd v)
    simpa only [zero_smul, add_zero, Pi.neg_apply, neg_zero, zero_mul, neg_one_mul, H] using! ha

include hf hθ in
theorem gradient_maximum (hh : ‖θ‖ = 1) (hm : IsLocalMax (fun x => ‖gradient F x‖) θ)
    (hp : ∀ v : E, ⟪θ,v⟫ = 0 → v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) θ v,v⟫)
    (hne : ∃ v : E, ⟪θ,v⟫ = 0 ∧ v ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ gradient F θ = c • θ := by
  have hl : IsLocalMax (fun x => ⟪gradient F θ, gradient F x⟫) θ := by
    filter_upwards [hm] with x hx
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx
      (norm_nonneg _)).trans_eq (by rw [real_inner_self_eq_norm_sq, sq]))
  let c := ⟪θ, gradient F θ⟫
  let v := gradient F θ - c • θ
  have hv : ⟪θ,v⟫ = 0 := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hh, one_pow, mul_one]
    exact sub_self _
  have he : gradient F θ = c • θ := by
    apply sub_eq_zero.mp
    by_contra h
    have hd := (hasDerivAt_const (0:ℝ) (gradient F θ)).inner ℝ
      (Stokes.directional (hf.diff_gradient hθ) v)
    have ha : IsLocalMax (fun t : ℝ => ⟪gradient F θ, gradient F (θ+t • v)⟫) 0 := by
      have ht := (Stokes.directional (differentiableAt_id (𝕜 := ℝ) (x := θ)) v).continuousAt.tendsto
      simp only [id_eq, zero_smul, add_zero] at ht
      simpa only [IsLocalMax, IsMaxFilter, zero_smul, add_zero] using ht.eventually hl
    have hz := hd.deriv.symm.trans ha.deriv_eq_zero
    simp only [inner_zero_left, add_zero] at hz
    apply (hp v hv h).ne'
    rw [real_inner_comm, show v = gradient F θ - c • θ from rfl, inner_sub_left,
      real_inner_smul_left, hf.tangent hθ, mul_zero, sub_zero]
    exact hz
  refine ⟨c, ?_, he⟩
  obtain ⟨w, hw, hw'⟩ := hne
  have ht := (Stokes.directional (differentiableAt_id (𝕜 := ℝ) (x := θ)) w).continuousAt.tendsto
  simp only [id_eq, zero_smul, add_zero] at ht
  have ha : IsLocalMin (fun t : ℝ => (0:ℝ) - c * ⟪θ, gradient F (θ+t • w)⟫) 0 := by
    filter_upwards [ht.eventually hl] with t h
    change ⟪gradient F θ, gradient F (θ + t • w)⟫ ≤ ⟪gradient F θ, gradient F θ⟫ at h
    rw [zero_smul, add_zero, ← real_inner_smul_left, ← real_inner_smul_left, ← he]
    exact sub_le_sub_left h _
  have hb := ((SecondAtZero.const 0).sub
    ((second_gradient_contact hf hθ w).const_mul c)).nonneg ha
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ c * ⟪fderiv ℝ (gradient F) θ w,w⟫) (hp w hw hw')

end StrictSupport
end KneserPoulsen
