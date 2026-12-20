module

public import KneserPoulsen.SignedTrace
public import KneserPoulsen.SecondDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# §8.3. Uniform strict increase on a compact arc

Apply the mean-value theorem twice along each ray. Compactness gives a
common radius first. This is the sign convention of the Hessian of -B.
-/

public section
open Set Filter Metric
open scoped Topology

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ}

/-- Derivative of a linear ray. -/
private theorem ray_hasDerivAt (w : E) (t : ℝ) : HasDerivAt (fun r : ℝ => r • w) w t := by
  have h := (hasDerivAt_id' t).smul_const w
  rwa [one_smul] at h

theorem increases_on_ray (hzero : fderiv ℝ F 0 = 0) {w : E} {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc (0 : ℝ) r, ContDiffAt ℝ 2 F (t • w) ∧
      0 < fderiv ℝ (fderiv ℝ F) (t • w) w w) : F 0 < F (r • w) := by
  let g (t : ℝ) := fderiv ℝ F (t • w) w
  let d (t : ℝ) := fderiv ℝ (fderiv ℝ F) (t • w) w w
  have hd (t) (ht : t ∈ Icc 0 r) : HasDerivAt (fun a : ℝ => F (a • w)) (g t) t :=
    ((h t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ray_hasDerivAt w t)
  have hdd (t) (ht : t ∈ Icc 0 r) : HasDerivAt g (d t) t := by
    have hder := (((h t ht).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
    have h' := (hder.comp_hasDerivAt t (ray_hasDerivAt w t)).clm_apply (hasDerivAt_const t w)
    rw [map_zero, add_zero] at h'
    exact h'
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ => F (a • w)) g hr
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hsub : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc le_rfl ht.2.le
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope g d ht.1
    (fun x hx => (hdd x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hdd x (hsub (Ioo_subset_Icc_self hx)))
  have hpos : 0 < d u := (h u (hsub (Ioo_subset_Icc_self hu))).2
  have hg : g 0 = 0 := by simp [g, hzero]
  rw [hu', hg, sub_zero, sub_zero, lt_div_iff₀ ht.1, zero_mul, he, sub_zero, zero_smul,
    lt_div_iff₀ hr, zero_mul] at hpos
  exact sub_pos.mp hpos

/-- Uniformity over a compact set of directions. The additional predicate
encodes the neighborhood in which the variational comparison is justified. -/
theorem increases_on_compact_arc (hF : ContDiffAt ℝ 2 F 0) (hzero : fderiv ℝ F 0 = 0)
    {A : Set E} (hA : IsCompact A)
    (hpos : ∀ w ∈ A, 0 < fderiv ℝ (fderiv ℝ F) 0 w w)
    {P : E → Prop} (hP : ∀ᶠ x in 𝓝 (0 : E), P x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ A, F 0 < F (r • w) ∧ P (r • w) := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ A, ContDiffAt ℝ 2 F (t • w) ∧
      0 < fderiv ℝ (fderiv ℝ F) (t • w) w w ∧ P (t • w) := by
    apply hA.eventually_forall_of_forall_eventually
    intro w hw
    have ht : Tendsto (fun z : ℝ × E => z.1 • z.2) (𝓝 (0, w)) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using
        (show Continuous (fun z : ℝ × E => z.1 • z.2) by fun_prop).tendsto (0, w)
    have hh : ContinuousAt (fderiv ℝ (fderiv ℝ F)) 0 :=
      ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hnear' : ContinuousAt (fun z : ℝ × E => fderiv ℝ (fderiv ℝ F) (z.1 • z.2)) (0, w) := by
      unfold ContinuousAt
      simp only [zero_smul]
      exact hh.tendsto.comp ht
    have hlim : Tendsto (fun z : ℝ × E => fderiv ℝ (fderiv ℝ F) (z.1 • z.2) z.2 z.2)
        (𝓝 (0, w)) (𝓝 (fderiv ℝ (fderiv ℝ F) 0 w w)) :=
      by simpa only [zero_smul] using ((hnear'.clm_apply continuous_snd.continuousAt).clm_apply
          continuous_snd.continuousAt).tendsto
    exact (ht.eventually (hF.eventually (by simp))).and
      ((hlim.eventually (lt_mem_nhds (hpos w hw))).and (ht.eventually hP))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  intro w hw
  have hseg (t) (ht : t ∈ Icc 0 r) : t ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hr.2
  refine ⟨increases_on_ray hzero hr.1 ?_, (hball (hseg r ⟨hr.1.le, le_rfl⟩) w hw).2.2⟩
  intro t ht
  exact ⟨(hball (hseg t ht) w hw).1, (hball (hseg t ht) w hw).2.1⟩

end KneserPoulsen
