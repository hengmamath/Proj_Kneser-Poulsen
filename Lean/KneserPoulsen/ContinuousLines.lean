module

public import KneserPoulsen.MixedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Linear dependence of directional derivatives from continuity in each fixed direction.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


namespace ContinuousLines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {A : E → E → ℝ} {U : Set E} {x : E} {t : ℝ}

variable (ho : IsOpen U) (hd : ∀ x ∈ U, ∀ v : E,
  HasDerivAt (fun t : ℝ => F (x+t • v)) (A x v) 0)
  (hc : ∀ v : E, ContinuousOn (fun x => A x v) U)

include hd

theorem line (v : E) (ht : x+t • v ∈ U) :
    HasDerivAt (fun r : ℝ => F (x+r • v)) (A (x+t • v) v) t := by
  have h : HasDerivAt (fun r : ℝ => r-t) 1 t := (hasDerivAt_id' t).sub_const _
  have h' := hd _ ht v
  rw [← sub_self t] at h'
  have he := h'.comp (h := fun r => r-t) t h
  simp only [Function.comp_def,mul_one] at he
  simpa only [← add_assoc, show ∀ r : ℝ, x+t • v+(r-t) • v = x+r • v from
    fun r => by module] using he

theorem mean (v : E) (hs : ∀ r ∈ Icc (0:ℝ) 1, x+r • v ∈ U) :
    ∃ t ∈ Ioo (0:ℝ) 1, A (x+t • v) v = F (x+v) - F x := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => F (x+r • v))
    (fun r => A (x+r • v) v) zero_lt_one
    (fun _ hh => (line hd v (hs _ hh)).continuousAt.continuousWithinAt)
    (fun _ hh => line hd v (hs _ (Ioo_subset_Icc_self hh)))
  exact ⟨t,ht,by simpa using he⟩

theorem scale (hx : x ∈ U) (v : E) (a : ℝ) : A x (a • v) = a * A x v := by
  have h : HasDerivAt (fun t : ℝ => t*a) a 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const a
  have he := hd x hx v
  rw [← zero_mul a] at he
  have h' := he.comp 0 h
  rw [mul_comm]
  exact (hd x hx _).unique (by simpa only [Function.comp_def,smul_smul] using h')

include ho hc

theorem add (hx : x ∈ U) (v w : E) : A x (v+w) = A x v + A x w := by
  have hf := hasDerivAt_iff_tendsto_slope_zero.mp (hd x hx (v+w))
  have hg := hasDerivAt_iff_tendsto_slope_zero.mp (hd x hx v)
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at hf hg
  apply sub_eq_iff_eq_add'.mp
  apply tendsto_nhds_unique (hf.sub hg)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), x+p.1 • v + p.2 • w ∈ U ∧
      dist (A (x+p.1 • v+p.2 • w) w) (A x w) < ε := by
    have h : Tendsto (fun p : ℝ × ℝ => x+p.1 • v+p.2 • w) (𝓝 (0,0)) (𝓝 x) := by
      simpa using (show Continuous (fun p : ℝ × ℝ => x+p.1 • v+p.2 • w)
        by fun_prop).continuousAt (x := ((0:ℝ),(0:ℝ))) |>.tendsto
    exact (h.eventually (ho.eventually_mem hx)).and
      (((hc w x hx).continuousAt (ho.mem_nhds hx)).tendsto.comp h |>.eventually
        (Metric.ball_mem_nhds _ hε))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hr)] with t ht htr
  have htr' : |t| < r := by simpa [Metric.mem_ball,Real.dist_eq] using htr
  have hu (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) := hr' (y := (t,a*t)) (by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ha.1]
    exact max_lt htr' ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt htr'))
  obtain ⟨a,ha,ha'⟩ := mean hd (x := x+t • v) (t • w)
    (fun a ha => by rw [smul_smul]; exact (hu a ha).1)
  rw [scale hd (by rw [smul_smul]; exact (hu a (Ioo_subset_Icc_self ha)).1),smul_smul] at ha'
  have ht' : t ≠ 0 := ht
  rw [smul_add,← add_assoc,← mul_sub,sub_sub_sub_cancel_right,← ha',inv_mul_cancel_left₀ ht']
  exact (hu a (Ioo_subset_Icc_self ha)).2

end ContinuousLines
end KneserPoulsen
