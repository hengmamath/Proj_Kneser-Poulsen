module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §§8–9. Second derivatives along curves

A first derivative is required on a neighborhood of zero, and its derivative
at zero is specified. This avoids assigning a value to a nonexistent derivative.
-/

@[expose] public section
open Set Filter Metric
open scoped Topology

namespace KneserPoulsen

def SecondAtZero (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧ HasDerivAt g d 0

namespace SecondAtZero

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem of_contDiffAt (hf : ContDiffAt ℝ 2 f 0) :
    SecondAtZero f (deriv (deriv f) 0) := by
  refine ⟨deriv f, ?_, ?_⟩
  · filter_upwards [hf.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  · exact ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

theorem eq_deriv (hf : SecondAtZero f a) : deriv (deriv f) 0 = a := by
  obtain ⟨g, hg, hd⟩ := hf
  have he : deriv f =ᶠ[𝓝 (0 : ℝ)] g := hg.mono fun _ h => h.deriv
  exact (he.deriv_eq).trans hd.deriv

theorem nonneg (hf : SecondAtZero f a) (hm : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨g, hg, hd⟩ := hf
  have hg0 : g 0 = 0 := (hg.self_of_nhds.deriv.symm).trans hm.deriv_eq_zero
  by_contra! ha
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    rw [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    by_contra! h
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ht')) h) ht
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hg
  obtain ⟨s, hs, hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hloc : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hft, ht⟩ := (hloc.and (Ioo_mem_nhdsGT (lt_min hr hs))).exists
  have hder (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt f (g x) x := by
    apply hb
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (lt_min_iff.mp ht.2).1
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  have hlt : g x < 0 := hs' (show x ∈ Ioo 0 s from
    ⟨hx.1, hx.2.trans (lt_min_iff.mp ht.2).2⟩)
  rw [hx'] at hlt
  exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr hft) (sub_nonneg.mpr ht.1.le)) hlt

theorem const (c : ℝ) : SecondAtZero (fun _ => c) 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem sub (hf : SecondAtZero f a) (hg : SecondAtZero g b) :
    SecondAtZero (fun t => f t - g t) (a - b) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  exact ⟨fun t => u t - v t, (hu.and hv).mono fun _ h => h.1.sub h.2, hu'.sub hv'⟩

theorem const_mul (hf : SecondAtZero f a) (c : ℝ) :
    SecondAtZero (fun t => c * f t) (c * a) := by
  obtain ⟨u, hu, hu'⟩ := hf
  exact ⟨_, hu.mono fun _ h => h.const_mul c, hu'.const_mul c⟩

theorem div_const (hf : SecondAtZero f a) (c : ℝ) :
    SecondAtZero (fun t => f t / c) (a / c) := by
  obtain ⟨u, hu, hu'⟩ := hf
  exact ⟨_, hu.mono fun _ h => h.div_const c, hu'.div_const c⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {d : ι → ℝ}
    (h : ∀ i, SecondAtZero (F i) (d i)) :
    SecondAtZero (fun t => ∑ i, F i t) (∑ i, d i) := by
  unfold SecondAtZero at h
  choose u hu hu' using h
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (F i) (u i t) t := eventually_all.mpr hu
  exact ⟨fun t => ∑ i, u i t, he.mono fun t ht => HasDerivAt.fun_sum (fun i _ => ht i),
    HasDerivAt.fun_sum fun i _ => hu' i⟩

theorem hyperbolic (a b : ℝ) :
    SecondAtZero (fun t => a * Real.cosh t + b * Real.sinh t) a := by
  refine ⟨fun t => a * Real.sinh t + b * Real.cosh t, ?_, ?_⟩
  · exact Eventually.of_forall fun t => ((Real.hasDerivAt_cosh t).const_mul a).add
      ((Real.hasDerivAt_sinh t).const_mul b)
  · have h := ((Real.hasDerivAt_sinh 0).const_mul a).add ((Real.hasDerivAt_cosh 0).const_mul b)
    rw [Real.sinh_zero, Real.cosh_zero, mul_one, mul_zero, add_zero] at h
    exact h

end SecondAtZero
end KneserPoulsen
