module

public import KneserPoulsen.Extension
public import KneserPoulsen.Convolution
public import KneserPoulsen.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # §11.1. Theorem B is equivalent to the smooth open-union comparison -/

public section
open Metric NormedSpace
open scoped RealInnerProductSpace ContDiff

namespace KneserPoulsen

variable {n : ℕ}

theorem smooth_hemisphere (f : Sphere n → Sphere n) (hf : LipschitzWith 1 f)
    (e : Sphere n) (he : ∀ x, 0 ≤ ⟪(f x).val, e.val⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Sphere n → Sphere n, SmoothOnSphere g ∧ LipschitzWith 1 g ∧
      ∀ x, dist (g x) (f x) ≤ ε := by
  obtain ⟨F, hF, hFx⟩ := radial_extension e f hf
  let δ := ε / 2
  let η := min δ (Real.sqrt (1 + δ ^ 2) - 1)
  have hδ : 0 < δ := half_pos hε
  have hη : 0 < η := lt_min hδ (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith)))
  obtain ⟨G, hs, hl, hclose⟩ := smooth_nonexpansive hF hη
  let H := fun v => G v + δ • e.val
  have hnorm (x : Sphere n) : 1 ≤ ‖H x.val‖ := by
    have hshift : Real.sqrt (1 + δ ^ 2) ≤ ‖(f x).val + δ • e.val‖ := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨norm_nonneg _, ?_⟩
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one]
      linarith [mul_nonneg hδ.le (he x)]
    have hd : dist (H x.val) ((f x).val + δ • e.val) ≤ η := by
      unfold H
      rw [dist_add_right, ← hFx]
      exact hclose x.val
    rw [dist_eq_norm_sub] at hd
    have hgap : η ≤ Real.sqrt (1 + δ ^ 2) - 1 := min_le_right _ _
    linarith [norm_le_norm_add_norm_sub (H x.val) ((f x).val + δ • e.val)]
  have hne (x : Sphere n) : H x.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hnorm x))
  let g : Sphere n → Sphere n := fun x =>
    ⟨normalize (H x.val), mem_sphere_zero_iff_norm.mpr (norm_normalize (hne x))⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨fun v => normalize (H v), fun x => ⟨?_, rfl⟩⟩
    have hd : ContDiffAt ℝ ∞ H x.val := (hs.add contDiff_const).contDiffAt
    exact ((hd.norm ℝ (hne x)).inv (norm_ne_zero_iff.mpr (hne x))).smul hd
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (normalize_dist_le _ _ (hnorm x) (hnorm y)).trans ?_
    unfold H
    rw [dist_add_right, Subtype.dist_eq]
    exact hl.dist_le_mul _ _
  · intro x
    have hd := normalize_dist_le _ _ (hnorm x) (norm_eq_of_mem_sphere (f x)).ge
    rw [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (f x))] at hd
    refine hd.trans ((dist_triangle _ (G x.val) _).trans ?_)
    have ht : dist (H x.val) (G x.val) = δ := by
      unfold H
      rw [add_comm (G x.val), dist_add_self_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
        norm_eq_of_mem_sphere, mul_one]
    rw [ht, ← hFx]
    have hηδ : η ≤ δ := min_le_left _ _
    linarith [hclose x.val, show δ = ε / 2 from rfl]

/-- Smooth approximate interpolation holds for every finite spherical contraction. -/
theorem smoothApproximation (n : ℕ) : SmoothApproximation n := by
  intro ι _ _ p q hpq ε hε
  by_cases h : ∃ e : Sphere n, ∀ i, 0 ≤ ⟪(q i).val, e.val⟫
  · obtain ⟨e, he⟩ := h
    obtain ⟨f, hl, hi, hh⟩ := hemisphere_extension p q hpq e he
    obtain ⟨g, hs, hg, he'⟩ := smooth_hemisphere f hl e hh hε
    exact ⟨g, hs, hg, fun i => by simpa only [hi i] using he' (p i)⟩
  · obtain ⟨f, hs, hl, hi⟩ := smooth_of_no_hemisphere p q hpq h
    exact ⟨f, hs, hl, fun i => by simpa only [hi, dist_self] using hε.le⟩

/-- §11.1, including both open/closed comparisons and all extreme thresholds. -/
theorem theoremB_of_smoothUnion (hs : ∀ n : ℕ, 2 ≤ n → SmoothUnion n) : TheoremB :=
  theoremB_iff_openUnion.mpr fun n hn => openUnion_of_approximation (smoothApproximation n) (hs n hn)

/-- Every smooth comparison here is a special case of Theorem B, so this
reduction is exact even with the ambient smoothness convention. -/
theorem theoremB_iff_smoothUnion : TheoremB ↔ ∀ n : ℕ, 2 ≤ n → SmoothUnion n := by
  refine ⟨?_, theoremB_of_smoothUnion⟩
  intro hb n hn f _ hl ι _ _ p h _
  apply theoremB_iff_openUnion.mp hb n hn ι p (fun i => f (p i)) h
  intro i j
  exact (gram_iff_dist _ _ _ _).mpr (by simpa using hl.dist_le_mul (p i) (p j))

end KneserPoulsen
