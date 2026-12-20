module

public import KneserPoulsen.MetricError

/-!
§9. The smooth representative of a height and the metric inequalities
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

def quotient (u : Space (n+1) → ℝ) (s : C(Sphere n, ℝ)) (x : Space (n+1)) :=
  extension u s x / r u x

variable (hu : StrictSupport u) {s : C(Sphere n, ℝ)}
include hu

theorem quotient_unit (s : C(Sphere n, ℝ)) (x : Sphere n) :
    quotient u s x.val = s x := by
  rw [quotient, extension_unit, mul_div_cancel_left₀ _
    (hu.r_pos (ne_zero_of_mem_unit_sphere x)).ne']

theorem quotient_smooth (hs : s ∈ heights u) (hx : θ ≠ 0) :
    ContDiffAt ℝ ∞ (quotient u s) θ := by
  change SmoothOne (extension u s) at hs
  exact (hs.smooth _ hx).div (hu.r_smooth hx) (hu.r_pos hx).ne'

theorem raised_derivative_small (k : ℕ) (x : Sphere n) (v : Space (n+1))
    (hlt : u x.val / r u x.val < Lift.L k) :
    fderiv ℝ (quotient u (hu.raised k)) x.val v =
      fderiv ℝ (fun y => u y / r u y) x.val v := by
  unfold quotient
  rw [hu.extension_raised, hu.compose_derivative hu.smoothOne (Lift.φ_smooth k)
    (ne_zero_of_mem_unit_sphere x), (Lift.φ_identity hlt).2.1, one_mul]

variable {f : Sphere n → Sphere n} {F : Space (n+1) → Space (n+1)}
    (hf : ∀ x : Sphere n, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val)
    (hl : LipschitzWith 1 f) (x : Sphere n) {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0)

include hf hl hv

theorem small_metric (k : ℕ) (hlt : u x.val / r u x.val < Lift.L k) :
    ‖fderiv ℝ (Lift.centerExtension F (quotient u (hu.raised k))) x.val v‖ ^ 2 -
      (fderiv ℝ (quotient u (hu.raised k)) x.val v) ^ 2 ≤ g u x.val v v := by
  refine (Lift.center_form_le hf hl x ((hu.quotient_smooth (hu.raised_mem k)
    (ne_zero_of_mem_unit_sphere x)).differentiableAt (by simp)) hv).trans_eq ?_
  have he : quotient u (hu.raised k) x.val = u x.val / r u x.val := by
    rw [hu.quotient_unit]
    change Lift.φ k (z u 0 x.val) = _
    rw [z_origin, (Lift.φ_identity hlt).1]
  rw [he, hu.raised_derivative_small k x v hlt, hu.metric_time (norm_eq_of_mem_sphere x) hv]

theorem large_metric {c : ℝ} (hs : s ∈ heights u) (h : ‖v‖ ^ 2 ≤ c * II u x.val v v) :
    ‖fderiv ℝ (Lift.centerExtension F (quotient u s)) x.val v‖ ^ 2 -
      (fderiv ℝ (quotient u s) x.val v) ^ 2 ≤
      g u x.val v v + c * (1 + s x ^ 2) * II u x.val v v := by
  refine (Lift.center_form_le hf hl x ((hu.quotient_smooth hs
    (ne_zero_of_mem_unit_sphere x)).differentiableAt (by simp)) hv).trans ?_
  rw [hu.quotient_unit]
  have hg := (hu.tangent_nonneg (norm_eq_of_mem_sphere x) hv).1
  calc
    _ ≤ (1 + s x ^ 2) * ‖v‖ ^ 2 := sub_le_self _ (by positivity)
    _ ≤ (1 + s x ^ 2) * (c * II u x.val v v) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * (1 + s x ^ 2) * II u x.val v v := by ring
    _ ≤ _ := le_add_of_nonneg_left hg

end StrictSupport
end KneserPoulsen
