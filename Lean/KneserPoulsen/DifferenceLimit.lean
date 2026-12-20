module

public import KneserPoulsen.LinearDifferences

/-!
Pointwise lower estimates for difference quotients and a matching upper estimate at smooth functions.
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

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

theorem lower_difference (hl : LowerTests H x q Z) (hd : d < L.value (H x) q Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), d < L.difference H x t := by
  obtain ⟨T,hT,hT'⟩ := hl
  have hc : Continuous (fun Z => L.value (H x) q Z) := by
    unfold value
    fun_prop
  obtain ⟨σ,hσ,hu⟩ := (hT'.and (((hc.tendsto Z).comp hT).eventually (lt_mem_nhds hd))).exists
  let P := quadraticTest x (H x) q (T σ)
  have hp (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x + t • v) ≤ H (x + t • v) := by
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => x + t • v)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact ht.eventually hσ
  have hk : ∀ᶠ t in 𝓝[>] (0:ℝ), d < L.value (H x) q (T σ) + t * ⟪T σ L.w,L.w⟫ / 2 := by
    have h : Tendsto (fun t : ℝ => L.value (H x) q (T σ) + t * ⟪T σ L.w,L.w⟫ / 2)
        (𝓝[>] 0) (𝓝 (L.value (H x) q (T σ))) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := L.value (H x) q (T σ))).add
        ((hid.mul_const
          ⟪T σ L.w,L.w⟫).div_const 2)
    exact h.eventually (lt_mem_nhds hu)
  filter_upwards [eventually_all.mpr (fun i => hp (L.v i)),
    eventually_all.mpr (fun i => hp (-L.v i)),hp L.w,hk,self_mem_nhdsWithin] with t ha hb hw hk' ht
  have hle := L.difference_le ht (H := P) (F := H) (quadraticTest_at _ _ _ _) ha
    (fun i => by simpa only [smul_neg,← sub_eq_add_neg] using hb i) hw
  unfold P at hle
  rw [L.quadratic ht] at hle
  exact hk'.trans_le hle

variable [FiniteDimensional ℝ E]

theorem smooth_negative (hh : ContDiff ℝ ∞ H) (x : E) :
    LowerTests (-H) x (-gradient H x) (-(fderiv ℝ (gradient H) x)) := by
  let Z := fderiv ℝ (gradient H) x
  refine ⟨fun t => -(Z + t • ContinuousLinearMap.id ℝ _),?_,?_⟩
  · have hc : Continuous (fun t : ℝ => -(Z + t • ContinuousLinearMap.id ℝ _)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hf (z) : HasFDerivAt H (innerSL ℝ (gradient H z)) z :=
    (hh.differentiable (by simp) z).hasGradientAt.hasFDerivAt
  have hd := ((smooth_gradient_at (hh.contDiffAt (x := x))).differentiableAt (by simp)).hasFDerivAt
  have ht : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  filter_upwards [ht.eventually (dual_quadratic_upper hf hd ht')] with z hz
  rw [add_sub_cancel] at hz
  change H z ≤ H x + ⟪gradient H x,z-x⟫ + (⟪Z (z-x),z-x⟫ + t * ‖z-x‖^2)/2 at hz
  change quadraticTest x (-(H x)) (-gradient H x) (-(Z + t • ContinuousLinearMap.id ℝ _)) z ≤ -H z
  simp only [quadraticTest,neg_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    inner_neg_left,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith

theorem upper_difference (hh : ContDiff ℝ ∞ H) (hd :
    L.value (H x) (gradient H x) (fderiv ℝ (gradient H) x) < d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), L.difference H x t < d := by
  have h : -d < L.value ((-H) x) (-gradient H x) (-(fderiv ℝ (gradient H) x)) := by
    simp only [value,Pi.neg_apply,neg_apply,inner_neg_left,Finset.sum_neg_distrib]
    unfold value at hd
    linarith
  filter_upwards [L.lower_difference (smooth_negative hh x) h] with t ht
  rwa [L.difference_neg,neg_lt_neg_iff] at ht

end LinearTest
end Radial
end KneserPoulsen
