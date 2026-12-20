module

public import KneserPoulsen.RadialAverage
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.2. Normalization of homogeneous convex functions

The average of the norm takes a constant value on the unit sphere.
Dividing by that value preserves the upper bound by the norm. By convexity
and homogeneity, the upper bound on the sphere gives the Lipschitz estimate
for the full function, including pairs of points at different radii.
-/

@[expose] public section
noncomputable section
open Set NormedSpace
open scoped ContDiff

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ}

theorem lipschitz_of_sublinear (hc : ConvexOn ℝ univ f)
    (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hu : ∀ x, ‖x‖ = 1 → f x ≤ 1) : LipschitzWith 1 f := by
  have hub (x : E) : f x ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simpa [hx] using (hh (t := 0) le_rfl x).le
    calc
      f x = ‖x‖ * f (normalize x) := by
        rw [← hh (norm_nonneg x), norm_smul_normalize]
      _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) (hu _ (norm_normalize hx))
  have sub (x y : E) : f x - f y ≤ ‖x - y‖ := by
    have h := hc.2 (mem_univ (x - y)) (mem_univ y) (half_pos zero_lt_one).le
      (half_pos zero_lt_one).le (add_halves (1 : ℝ))
    rw [← smul_add, sub_add_cancel, hh (half_pos zero_lt_one).le, smul_eq_mul, smul_eq_mul] at h
    linarith [hub (x - y)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm_sub]
  have h := sub y x
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith, sub x y⟩

theorem smooth_homogeneous_of_restriction
    (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hr : ∀ x, ‖x‖ = 1 → g x = f x)
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x := by
  have hray : f = fun y => ‖y‖ * g (normalize y) := by
    funext y
    by_cases hy : y = 0
    · simpa [hy] using hh (t := 0) le_rfl y
    rw [hr _ (norm_normalize hy), ← hh (norm_nonneg y), norm_smul_normalize]
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hs : ContDiffAt ℝ ∞ (normalize : E → E) x :=
    (hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  rw [hray]
  exact hn.mul (hg.contDiffAt.comp x hs)

namespace RadialKernel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {η : ℝ} (φ : RadialKernel E η) {e : E}

theorem norm_mass (he : ‖e‖ = 1) :
    1 ≤ φ.average (‖·‖) e 1 ∧ φ.average (‖·‖) e 1 ≤ 1 + η := by
  have h := φ.le_average continuous_norm convexOn_univ_norm e zero_le_one
  have h' := (abs_le.mp (φ.average_error lipschitzWith_one_norm e)).2
  change ‖e‖ ≤ _ at h
  rw [he] at h
  refine ⟨h, ?_⟩
  change _ - ‖e‖ ≤ η at h'
  rw [he] at h'
  linarith

theorem smoothing_factor (he : ‖e‖ = 1) (hη : 0 < η) (hη' : η < 1)
    {d : ℝ} (hd : d = (1 - η) / φ.average (‖·‖) e 1) :
    0 < d ∧ d ≤ 1 ∧ 1 - d ≤ 2 * η ∧ d * φ.average (‖·‖) e 1 = 1 - η := by
  obtain ⟨hlo, hhi⟩ := φ.norm_mass he
  have hp := zero_lt_one.trans_le hlo
  have heq : d * φ.average (‖·‖) e 1 = 1 - η := by rw [hd, div_mul_cancel₀ _ hp.ne']
  have hdp : 0 < d := hd ▸ div_pos (sub_pos.mpr hη') hp
  have hd' : d ≤ 1 := by nlinarith [mul_nonneg hdp.le (sub_nonneg.mpr hlo)]
  exact ⟨hdp, hd', by nlinarith [mul_le_mul_of_nonneg_left hhi hdp.le], heq⟩

/-- A positive multiple of the radial average, plus a small multiple of the norm. -/
def smoothSupport (f : E → ℝ) (d : ℝ) (x : E) : ℝ :=
  d * φ.average f x ‖x‖ + η * ‖x‖

theorem smoothSupport_homogeneous
    (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x) (d : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    φ.smoothSupport f d (t • x) = t * φ.smoothSupport f d x := by
  unfold smoothSupport
  rw [norm_smul_of_nonneg ht, φ.average_smul hh ht]
  ring

theorem smoothSupport_convex (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    {d : ℝ} (hd : 0 ≤ d) :
    ConvexOn ℝ univ (fun x => φ.smoothSupport f d x - η * ‖x‖) := by
  simp only [smoothSupport, add_sub_cancel_right]
  exact (φ.convexOn_radial_average hf hc).smul hd

theorem smoothSupport_lipschitz (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hu : ∀ x, f x ≤ ‖x‖)
    (he : ‖e‖ = 1) (hη : 0 ≤ η) {d : ℝ} (hd : 0 ≤ d)
    (heq : d * φ.average (‖·‖) e 1 = 1 - η) :
    LipschitzWith 1 (φ.smoothSupport f d) := by
  refine lipschitz_of_sublinear ?_ (φ.smoothSupport_homogeneous hh d) ?_
  · exact ((φ.convexOn_radial_average hf hc).smul hd).add (convexOn_univ_norm.smul hη)
  intro x hx
  unfold smoothSupport
  rw [hx, mul_one]
  have h := φ.average_le_average hf continuous_norm hu x 1
  rw [φ.average_norm_congr (hx.trans he.symm)] at h
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem smoothSupport_error (hf : LipschitzWith 1 f)
    (he : ‖e‖ = 1) (hη : 0 < η) (hη' : η < 1)
    {d : ℝ} (hd : d = (1 - η) / φ.average (‖·‖) e 1) {x : E}
    (hx : ‖x‖ = 1) (hb : |f x| ≤ 1) :
    |φ.smoothSupport f d x - f x| ≤ 4 * η := by
  obtain ⟨hp, hl, hd', _⟩ := φ.smoothing_factor he hη hη' hd
  have hsub : |d * (φ.average f x 1 - f x)| ≤ η := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (φ.average_error hf x)
  have hdiff : |(1 - d) * f x| ≤ 2 * η := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hl) hb).trans hd'
  rw [smoothSupport, hx, mul_one]
  obtain ⟨ha, hb'⟩ := abs_le.mp hsub
  obtain ⟨hc, hd''⟩ := abs_le.mp hdiff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RadialKernel
end KneserPoulsen
