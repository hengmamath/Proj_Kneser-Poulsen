module

public import KneserPoulsen.DensityProfile

/-!
The derivative of the normalized density is uniformly approximated by slopes on compact sets.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


namespace DensitySamples

def change (a : ℝ) (x : Data n) (t : ℝ) :=
  fderiv ℝ (fun p : Data n × ℝ => profile a p.1 p.2) (x,t) (0,1)

theorem derivative (a : ℝ) (x : Data n) (t : ℝ) (ht : 1+t*a ≠ 0) :
    HasDerivAt (profile a x) (change a x t) t :=
  ((smooth_profile a x t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem change_continuous (a : ℝ) (x : Data n) :
    ContinuousAt (fun p : Data n × ℝ => change a p.1 p.2) (x,0) :=
  (((smooth_profile a x 0 (by simp)).fderiv_right (m := 1) (by simp)).continuousAt).clm_apply
    continuousAt_const

theorem continuous_initial (a : ℝ) :
    Continuous (fun x : Data n => change a x 0) :=
  continuous_iff_continuousAt.mpr fun x =>
    (change_continuous a x).tendsto.comp (show Tendsto (fun y : Data n => (y,(0:ℝ)))
      (𝓝 x) (𝓝 (x,0)) from tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem scale_nonzero (a : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, 1+t*a ≠ 0 :=
  (show Continuous (fun t : ℝ => 1+t*a) by fun_prop).continuousAt.eventually_ne (by simp)

theorem two_sided_slope (f g : ℝ → ℝ) {r : ℝ}
    (hf : ∀ s : ℝ, |s| < r → HasDerivAt f (g s) s)
    (ht : t ≠ 0) (htr : |t| < r) : ∃ s : ℝ, |s| < r ∧ g s = (f t - f 0)/t := by
  rcases ht.lt_or_gt with h | h
  · have hm (s : ℝ) (hs : s ∈ Icc t 0) : |s| < r := by
      rw [abs_of_nonpos hs.2]
      rw [abs_of_neg h] at htr
      exact (neg_le_neg hs.1).trans_lt htr
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun s hs => (hf s (hm s hs)).continuousAt.continuousWithinAt)
      (fun s hs => hf s (hm s (Ioo_subset_Icc_self hs)))
    exact ⟨s,hm s (Ioo_subset_Icc_self hs),by rw [he,zero_sub,div_neg,← neg_div,neg_sub]⟩
  · have hm (s : ℝ) (hs : s ∈ Icc 0 t) : |s| < r := by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((le_abs_self _).trans_lt htr)
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun s hs => (hf s (hm s hs)).continuousAt.continuousWithinAt)
      (fun s hs => hf s (hm s (Ioo_subset_Icc_self hs)))
    exact ⟨s,hm s (Ioo_subset_Icc_self hs), by rwa [sub_zero] at he⟩

theorem uniform_slope (a : ℝ) {K : Set (Data n)} (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, 1+t*a ≠ 0 ∧ ∀ x ∈ K,
      |(profile a x t - profile a x 0)/t - change a x 0| ≤ ε := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, |change a x t - change a x 0| < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hf : ContinuousAt (fun p : ℝ × Data n => change a p.2 p.1) (0,x) :=
      (change_continuous a x).tendsto.comp (show Tendsto (fun p : ℝ × Data n => (p.2,p.1))
        (𝓝 (0,x)) (𝓝 (x,0)) from continuous_swap.continuousAt)
    have hg : ContinuousAt (fun p : ℝ × Data n => change a p.2 0) (0,x) :=
      (continuous_initial a).continuousAt.comp continuousAt_snd
    exact (hf.sub hg).abs.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp ((scale_nonzero a).and h)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hr)] with t ht htr
  have hh (s : ℝ) (hs : |s| < r) := hr' (y := s) (by simpa [Real.dist_eq] using hs)
  have ht' : |t| < r := by simpa [Metric.mem_ball,Real.dist_eq] using htr
  refine ⟨(hh t ht').1, fun x hx => ?_⟩
  obtain ⟨s,hs,he⟩ := two_sided_slope (profile a x) (change a x)
    (fun s hs => derivative a x s (hh s hs).1) ht ht'
  rw [← he]
  exact ((hh s hs).2 x hx).le

theorem change_eq (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) {q : ℝ} (hq : 0 < q)
    (u w : HeightJet n) (a : ℝ) :
    jetLinearization B γ u (a • u + w) = q * change a (data B γ q u w) 0 := by
  have h := jetLinearization_deriv B γ u (a • u + w) 0
  rw [zero_smul, add_zero] at h
  apply h.unique
  apply ((derivative a (data B γ q u w) 0 (by simp)).const_mul q).congr_of_eventuallyEq
  filter_upwards [scale_nonzero a] with t ht using density_eq B γ hq u w a t ht

end DensitySamples
end KneserPoulsen
