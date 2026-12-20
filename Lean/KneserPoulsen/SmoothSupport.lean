module

public import KneserPoulsen.Sublinear
public import KneserPoulsen.FlatConvolution
public import KneserPoulsen.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.2. Smooth approximation, with a plateau at one

The identity for the normalized deficit is only asserted on the unit sphere.
This permits use of the *fixed* radius convolution to give a global smooth
representative of the deficit on the sphere. Its full ambient jet vanishes
at each of its zeroes.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory NormedSpace
open scoped ContDiff RealInnerProductSpace

namespace KneserPoulsen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ambient formulation of the properties used for the fixed support
function before the shrinkage in §10.2. -/
structure RegularSupport (u : E → ℝ) : Prop where
  homogeneous : ∀ {t : ℝ}, 0 ≤ t → ∀ x, u (t • x) = t * u x
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x
  convex : ∃ η : ℝ, 0 < η ∧ ConvexOn ℝ univ (fun x => u x - η * ‖x‖)
  lipschitz : LipschitzWith 1 u
  flat : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, ‖x‖ = 1 → g x = 1 - u x) ∧
    ∀ x, ‖x‖ = 1 → u x = 1 → ∀ k : ℕ, iteratedFDeriv ℝ k g x = 0

theorem RegularSupport.norm_fderiv_le {u : E → ℝ} (hu : RegularSupport u) (x : E) :
    ‖fderiv ℝ u x‖ ≤ 1 := by
  simpa using (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hu.lipschitz)

theorem RegularSupport.abs_le {u : E → ℝ} (hu : RegularSupport u) (x : E) :
    |u x| ≤ ‖x‖ := by
  have hz : u 0 = 0 := by simpa using hu.homogeneous (t := 0) le_rfl x
  simpa [hz, Real.norm_eq_abs] using hu.lipschitz.dist_le_mul x 0

namespace RadialKernel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {η : ℝ} (φ : RadialKernel E η) {e : E} {f : E → ℝ}

theorem smoothSupport_deficit (hf : Continuous f) (he : ‖e‖ = 1)
    {d : ℝ} (heq : d * φ.average (‖·‖) e 1 = 1 - η) {x : E} (hx : ‖x‖ = 1) :
    φ.average (fun y => d * (‖y‖ - f y)) x 1 = 1 - φ.smoothSupport f d x := by
  rw [smoothSupport, hx, mul_one]
  rw [← φ.average_norm_congr (hx.trans he.symm)] at heq
  have hs : φ.average (fun y => d * (‖y‖ - f y)) x 1 =
      d * (φ.average (‖·‖) x 1 - φ.average f x 1) := by
    unfold average
    rw [← integral_sub (φ.integrable_average continuous_norm _ _)
      (φ.integrable_average hf _ _), ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp only
    ring
  rw [hs, mul_sub, heq]
  ring

theorem regularSupport (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hu : ∀ x, f x ≤ ‖x‖)
    (he : ‖e‖ = 1) (hη : 0 < η) (hη' : η < 1)
    {d : ℝ} (hd : d = (1 - η) / φ.average (‖·‖) e 1) :
    RegularSupport (φ.smoothSupport f d) := by
  obtain ⟨hp, _, _, heq⟩ := φ.smoothing_factor he hη hη' hd
  let g (y : E) := d * (‖y‖ - f y)
  have hg : Continuous g := continuous_const.mul (continuous_norm.sub hf)
  have hs := φ.smooth_average_one hg
  have hjet (x : E) (hx : ‖x‖ = 1) :
      φ.average g x 1 = 1 - φ.smoothSupport f d x := φ.smoothSupport_deficit hf he heq hx
  have hhom : ∀ {t : ℝ}, 0 ≤ t → ∀ x, φ.smoothSupport f d (t • x) = t * φ.smoothSupport f d x :=
    φ.smoothSupport_homogeneous hh d
  refine ⟨hhom, ?_, ⟨η, hη, φ.smoothSupport_convex hf hc hp.le⟩,
    φ.smoothSupport_lipschitz hf hc hh hu he hη.le hp.le heq, ?_⟩
  · intro x hx
    exact smooth_homogeneous_of_restriction hhom ((contDiff_const (c := (1 : ℝ))).sub hs)
      (fun y hy => by rw [hjet y hy]; ring) hx
  · refine ⟨_, hs, hjet, ?_⟩
    intro x hx h k
    exact φ.flat_average hg (fun y => mul_nonneg hp.le (sub_nonneg.mpr (hu y)))
      (by rw [hjet x hx, h, sub_self]) k

/-- The averaging at a unit vector only visits directions within 2η of it. -/
theorem smoothSupport_eq_one (hh : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (he : ‖e‖ = 1) (hη' : η < 1) {d : ℝ}
    (heq : d * φ.average (‖·‖) e 1 = 1 - η) {x : E} (hx : ‖x‖ = 1)
    (h : ∀ z, ‖z‖ = 1 → dist z x < 2 * η → f z = 1) :
    φ.smoothSupport f d x = 1 := by
  have hlocal : φ.average f x 1 = φ.average (‖·‖) x 1 := by
    apply φ.average_congr
    intro y hy
    rw [one_smul]
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (fun he => by rw [← he, hx] at hy; linarith)
    have hd : dist (x - y) x = ‖y‖ := by
      rw [dist_eq_norm_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
    have hn : dist (normalize (x - y)) (x - y) ≤ ‖y‖ := by
      have hr := abs_norm_sub_norm_le (x - y) x
      rw [← dist_eq_norm_sub (x - y) x, hd, hx, abs_sub_comm] at hr
      calc
        _ = ‖(1 - ‖x - y‖) • normalize (x - y)‖ := by
          rw [dist_eq_norm_sub, sub_smul, one_smul, norm_smul_normalize]
        _ ≤ _ := by rw [norm_smul, norm_normalize hne, mul_one, Real.norm_eq_abs]; exact hr
    have hdist : dist (normalize (x - y)) x < 2 * η :=
      (dist_triangle _ (x - y) _).trans_lt (by linarith)
    have ht := hh (norm_nonneg (x - y)) (normalize (x - y))
    rwa [norm_smul_normalize, h _ (norm_normalize hne) hdist, mul_one] at ht
  rw [smoothSupport, hx, mul_one, hlocal, φ.average_norm_congr (hx.trans he.symm), heq]
  ring

end RadialKernel

/-- Existence of smooth homogeneous approximants, with a quantitative
error and exact preservation of regions where the support equals one. -/
theorem smooth_capSupport {ι : Type} {n : ℕ} {p : ι → Sphere n} {h : ι → ℝ}
    (hne : (capBody p h).Nonempty) (e : Sphere n) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, RegularSupport u ∧
      (∀ θ : Sphere n, |u θ.val - capSupport p h θ.val| ≤ 4 * η) ∧
      ∀ θ : Sphere n, (∀ z : Sphere n, dist z θ < 2 * η → z.val ∈ capBody p h) → u θ.val = 1 := by
  obtain ⟨φ⟩ := RadialKernel.exists_of_pos (EuclideanSpace ℝ (Fin (n + 1))) hη
  let d := (1 - η) / φ.average (‖·‖) e.val 1
  have he := norm_eq_of_mem_sphere e
  have hl := lipschitz_capSupport hne
  have hu : ∀ x, capSupport p h x ≤ ‖x‖ := by
    intro x
    obtain ⟨ξ, hξ, hξ', _⟩ := capSupport_attained hne x
    rw [hξ']
    exact (abs_le.mp (abs_real_inner_le_norm x ξ)).2.trans
      (mul_le_of_le_one_right (norm_nonneg _) ((mem_capBody p h).mp hξ).1)
  refine ⟨φ.smoothSupport (capSupport p h) d,
    φ.regularSupport hl.continuous (convexOn_capSupport hne) (capSupport_smul hne)
      hu he hη hη' rfl, ?_, ?_⟩
  · exact fun θ => φ.smoothSupport_error hl he hη hη' rfl (norm_eq_of_mem_sphere θ)
      (abs_capSupport_le_one hne θ)
  intro θ hθ
  apply φ.smoothSupport_eq_one (capSupport_smul hne) he hη'
    (φ.smoothing_factor he hη hη' rfl).2.2.2 (norm_eq_of_mem_sphere θ)
  intro z hz hdist
  let zUnit : Sphere n := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  exact (capSupport_eq_one_iff hne zUnit).mpr (hθ zUnit hdist)

end KneserPoulsen
