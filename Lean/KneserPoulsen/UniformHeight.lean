module

public import KneserPoulsen.GradientBound

/-!
§§5 and 8. Pointwise upper bounds and a uniform modulus of continuity on the closure.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}

theorem closed_norm_bound (hs : s ∈ closure (hu.model hp hg hn).admissible)
    {M : ℝ} (hM : ∀ θ, s θ ≤ M) : ‖s‖ ≤ M := by
  by_contra! h
  obtain ⟨f, hf, hd⟩ := mem_closure_iff.mp hs _ (half_pos (sub_pos.mpr h))
  have hb : ‖f‖ ≤ M + dist s f := by
    apply hu.model_norm_bound hp hg hn hf
    intro x
    have ha := ContinuousMap.dist_apply_le_dist (f := s) (g := f) x
    rw [Real.dist_eq] at ha
    linarith [(abs_le.mp ha).1, hM x]
  have ha := dist_triangle s f 0
  rw [dist_zero_right, dist_zero_right] at ha
  linarith

theorem extension_change (hs : s ∈ (hu.model hp hg hn).admissible)
    {x y : Sphere n} (hxy : dist x y < 1) :
    |r u x.val * s x - r u y.val * s y| ≤ ‖s‖ * dist x y := by
  have hf : SmoothOne (extension u s) := hs.1
  have hne (z) (hz : z ∈ ball y.val 1) : z ≠ 0 := by
    rintro rfl
    simp [mem_ball, norm_eq_of_mem_sphere y] at hz
  have hb (z) (hz : z ∈ ball y.val 1) : ‖fderiv ℝ (extension u s) z‖ ≤ ‖s‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    exact hu.extension_gradient_bound hp hg hn hs
      (fun a => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        (s.norm_coe_le_norm a))) (hne _ hz)
  have hl := (convex_ball y.val 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf.diff (hne z hz)) hb (mem_ball_self one_pos) (show x.val ∈ ball y.val 1 from hxy)
  rw [extension_unit, extension_unit, Real.norm_eq_abs, ← dist_eq_norm] at hl
  exact hl

theorem closed_change (hs : s ∈ closure (hu.model hp hg hn).admissible)
    {x y : Sphere n} (hxy : dist x y < 1) :
    |r u x.val * s x - r u y.val * s y| ≤ ‖s‖ * dist x y := by
  apply closure_minimal (t := {f : C(Sphere n, ℝ) |
    |r u x.val * f x - r u y.val * f y| ≤ ‖f‖ * dist x y}) _ _ hs
  · exact fun _ h => hu.extension_change hp hg hn h hxy
  · exact isClosed_le (by fun_prop) (by fun_prop)

end StrictSupport
end KneserPoulsen
