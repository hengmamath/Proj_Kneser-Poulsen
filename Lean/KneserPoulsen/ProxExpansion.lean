module

public import KneserPoulsen.LowerTests
public import KneserPoulsen.LowerQuadratic

/-!
§5. Second-order expansions at regular points of the proximal graph.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen
namespace Radial

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : E → ℝ} {δ : ℝ} {x y : E} {A B : E →L[ℝ] E}

/-- At an invertible differential, preimages of nearby points must lie
near the chosen point. The quadratic growth estimate gives properness. -/
theorem Proximal.near_preimage [FiniteDimensional ℝ E] (h : Proximal H δ)
    (ha : HasFDerivAt (prox H δ) A y) (hs : Function.Surjective A)
    {R : E → Prop} (hr : ∀ᶠ w in 𝓝 y, R w) :
    ∀ᶠ z in 𝓝 (prox H δ y), ∀ w, prox H δ w = z → R w := by
  let x := prox H δ y
  let V := _root_.interior {w | R w}
  have hy : y ∈ V := mem_interior_iff_mem_nhds.mpr hr
  let K := closedBall (0 : E) (2 * (‖x‖ + 1)) ∩ Vᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_interior.isClosed_compl
  have hx : x ∈ (prox H δ '' K)ᶜ := by
    rintro ⟨w, hw, hw'⟩
    exact hw.2 ((h.unique_of_surjective ha hs hw').symm ▸ hy)
  filter_upwards [(hk.image h.lipschitz.continuous).isClosed.isOpen_compl.mem_nhds hx,
    (continuous_norm.tendsto x).eventually_lt_const (lt_add_one _)] with z hz hz' w hw
  by_contra hbad
  refine hz ⟨w, ⟨?_, fun hwv => hbad (interior_subset hwv)⟩, hw⟩
  rw [mem_closedBall, dist_zero_right]
  have hb := (h.strong w).2.1
  rw [hw] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hz'.le (by norm_num))

theorem Proximal.dual_lower (h : Proximal H δ)
    (ha : HasFDerivAt (prox H δ) A y) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ ξ in 𝓝 (0 : E), h.chart.dual y + ⟪prox H δ y, ξ⟫ +
      (⟪A ξ, ξ⟫ - σ * ‖ξ‖ ^ 2) / 2 ≤ h.chart.dual (y + ξ) := by
  have hf (x : E) : HasFDerivAt (-h.chart.dual) (innerSL ℝ ((-prox H δ) x)) x := by
    rw [Pi.neg_apply, map_neg]
    exact (h.chart.dual_derivative x).neg
  filter_upwards [dual_quadratic_upper hf ha.neg hσ] with ξ hξ
  simp only [Pi.neg_apply, show (-A) ξ = -(A ξ) from rfl, inner_neg_left] at hξ
  linarith

theorem Proximal.quadratic_upper (h : Proximal H δ)
    (ha : HasFDerivAt (prox H δ) A y) (hi : ∀ v, A (B v) = v)
    {ξ : E} {σ : ℝ}
    (hl : h.chart.dual y + ⟪prox H δ y, ξ⟫ + (⟪A ξ, ξ⟫ - σ * ‖ξ‖ ^ 2) / 2 ≤
      h.chart.dual (y + ξ)) :
    H (prox H δ (y+ξ)) ≤ h.chart.quadratic y B (prox H δ (y+ξ)) +
      σ * ‖ξ‖ ^ 2 / (2*δ) := by
  let x := prox H δ y
  let z := prox H δ (y+ξ)
  let d := z-x
  have hq : 2*⟪d,ξ⟫ - ⟪A ξ,ξ⟫ ≤ ⟪d,B d⟫ := by
    have hp := h.nonnegative ha (ξ-B d)
    rw [map_sub, hi, inner_sub_left, inner_sub_right, inner_sub_right,
      h.symmetric ha ξ (B d), hi] at hp
    linarith
  change ⟪x,y⟫ - ‖x‖^2/2 - δ*H x + ⟪x,ξ⟫ + (⟪A ξ,ξ⟫ - σ*‖ξ‖^2)/2 ≤
    ⟪z,y+ξ⟫ - ‖z‖^2/2 - δ*H z at hl
  change H z ≤ H x + (⟪d,y-x⟫ + (⟪d,B d⟫ - ‖d‖^2)/2)/δ + σ*‖ξ‖^2/(2*δ)
  have hz : z = d + x := (sub_add_cancel _ _).symm
  have hnorm : ‖z‖^2 = ‖d‖^2+2*⟪d,x⟫+‖x‖^2 := by rw [hz,norm_add_sq_real]
  have hinner : ⟪z,y+ξ⟫ = ⟪d,y⟫ + ⟪d,ξ⟫ + (⟪x,y⟫ + ⟪x,ξ⟫) := by
    rw [hz, inner_add_left, inner_add_right, inner_add_right]
  rw [hnorm, hinner] at hl
  rw [inner_sub_right]
  have hδ := h.1
  field_simp
  linarith

theorem Proximal.quadratic_lower (h : Proximal H δ)
    (hi : ∀ v, A (B v) = v) (z : E) {σ : ℝ}
    (hu : let ξ := B (z - prox H δ y)
      h.chart.dual (y+ξ) ≤ h.chart.dual y + ⟪prox H δ y, ξ⟫ +
        (⟪A ξ, ξ⟫ + σ * ‖ξ‖ ^ 2) / 2) :
    h.chart.quadratic y B z ≤ H z + σ * ‖B (z - prox H δ y)‖ ^ 2 / (2*δ) := by
  let x := prox H δ y
  let d := z-x
  let ξ := B d
  have hl := (h.chart.supports (y+ξ) (x := z) (mem_univ _)).trans hu
  change ⟪z,y+ξ⟫ - ‖z‖^2/2 - δ*H z ≤ ⟪x,y⟫ - ‖x‖^2/2 - δ*H x +
    ⟪x,ξ⟫ + (⟪A (B d),ξ⟫ + σ*‖ξ‖^2)/2 at hl
  change H x + (⟪d,y-x⟫ + (⟪d,ξ⟫ - ‖d‖^2)/2)/δ ≤ H z + σ*‖ξ‖^2/(2*δ)
  have hz : z = d + x := (sub_add_cancel _ _).symm
  have hnorm : ‖z‖^2 = ‖d‖^2+2*⟪d,x⟫+‖x‖^2 := by rw [hz,norm_add_sq_real]
  have hinner : ⟪z,y+ξ⟫ = ⟪d,y⟫ + ⟪d,ξ⟫ + (⟪x,y⟫ + ⟪x,ξ⟫) := by
    rw [hz, inner_add_left, inner_add_right, inner_add_right]
  rw [hnorm, hinner, hi] at hl
  rw [inner_sub_right]
  have hδ := h.1
  field_simp
  linarith

open Asymptotics in
/-- The full second-order expansion, with a two-sided Peano remainder.
Only differentiability at the single graph point is needed. -/
theorem Proximal.second_order [FiniteDimensional ℝ E] (h : Proximal H δ)
    (hs : Function.Surjective (prox H δ)) (ha : HasFDerivAt (prox H δ) A y)
    (hi : ∀ v, A (B v) = v) (hi' : ∀ v, B (A v) = v) :
    (fun z => H z - h.chart.quadratic y B z) =o[𝓝 (prox H δ y)]
      (fun z => ‖z - prox H δ y‖ ^ 2) := by
  have he := (show Function.LeftInverse B A from hi').isEmbedding B.continuous A.continuous
  obtain ⟨c, hc, hbound⟩ := (ha.isTheta_sub he.isInducing).isBigO_symm.exists_pos
  let L := max c ‖B‖
  have hL : 0 < L := hc.trans_le (le_max_left _ _)
  let x := prox H δ y
  refine isLittleO_iff.mpr fun ε hε => ?_
  let σ := 2 * δ * ε / L^2
  have hδ := h.1
  have hσ : 0 < σ := by unfold σ; positivity
  have hsmall (z v : E) (hv : ‖v‖ ≤ L * ‖z-x‖) :
      σ * ‖v‖^2 / (2*δ) ≤ ε * ‖z-x‖^2 := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hσ.le)
      (show 0 ≤ 2*δ by positivity)).trans_eq ?_
    unfold σ
    field_simp
  have hup := dual_quadratic_upper (P := prox H δ) h.chart.dual_derivative ha hσ
  have hlow := h.dual_lower ha hσ
  have ht : Tendsto (fun z => B (z-x)) (𝓝 x) (𝓝 0) := by
    have hc' : Continuous (fun z : E => B (z - x)) := B.continuous.comp
      (show Continuous (fun z : E => z - x) from continuous_id.sub continuous_const)
    simpa using hc'.tendsto x
  have ht' : Tendsto (fun w => w-y) (𝓝 y) (𝓝 0) := by
    have hc' : Continuous (fun w : E => w - y) := continuous_id.sub continuous_const
    simpa using hc'.tendsto y
  have hsurj : Function.Surjective A := fun v => ⟨B v, hi v⟩
  filter_upwards [ht.eventually hup,
    h.near_preimage ha hsurj ((ht'.eventually hlow).and hbound.bound)] with z hu hl
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),abs_le]
  constructor
  · have hb : ‖B (z-x)‖ ≤ L * ‖z-x‖ := (B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h₁ := (h.quadratic_lower hi z (y := y) hu).trans
      (add_le_add_right (hsmall z _ hb) _)
    change -(ε * ‖z-x‖^2) ≤ H z - h.chart.quadratic y B z
    linarith
  obtain ⟨w, hw⟩ := hs z
  obtain ⟨hf, hb⟩ := hl w hw
  have hb' : ‖w-y‖ ≤ L * ‖z-x‖ := by
    rw [← hw]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₂ := h.quadratic_upper ha hi (ξ := w-y) hf
  rw [add_sub_cancel, hw] at h₂
  exact sub_le_iff_le_add'.mpr (h₂.trans (add_le_add_right (hsmall z _ hb') _))

open Asymptotics in
/-- A true expansion provides the limiting lower tests used in smoothing. -/
theorem lowerTests_of_expansion {q : E} {Z : E →L[ℝ] E}
    (he : (fun z => H z - quadraticTest x (H x) q Z z) =o[𝓝 x] (fun z => ‖z-x‖ ^ 2)) :
    LowerTests H x q Z := by
  let T := fun σ : ℝ => Z - (2*σ) • ContinuousLinearMap.id ℝ E
  have hc : Continuous T := by unfold T; fun_prop
  refine ⟨T, ?_, ?_⟩
  · have hz : T 0 = Z := by simp [T]
    exact hz ▸ (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  filter_upwards [he.bound (show 0 < σ from hσ)] with z hz
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hz
  have hl := (abs_le.mp hz).1
  unfold T
  rw [quadraticTest, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold quadraticTest at hl
  linarith

end Radial
end KneserPoulsen
