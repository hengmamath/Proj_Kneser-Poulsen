module

public import KneserPoulsen.FormMatrix

/-!
§8.2. The constant test at the maximum of a smooth height

At contact the homogeneous extension of the height minus its maximum is
locally nonpositive. The Hessian of the height is precisely its form.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Garding
open scoped Matrix.Norms.L2Operator

variable (hu : StrictSupport u)

include hu in
theorem maximum_hessian {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) (x : Sphere n)
    (hm : ∀ y, s y ≤ s x) (D : Frame u x.val) : (-(D.jet (extension u s)).2.val).PosSemidef := by
  have hx := ne_zero_of_mem_unit_sphere x
  let F := extension u s + (-s x) • r u
  have hf : SmoothOne F := (show SmoothOne (extension u s) from hs).add (hu.r_one.smul _)
  have hl : IsLocalMax F x.val := by
    have h₀ : F x.val = 0 := by
      unfold F
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extension_unit]
      ring
    filter_upwards [eventually_ne_nhds hx] with y hy
    change F y ≤ F x.val
    rw [h₀]
    change r u y * s (direction y) + (-s x) * r u y ≤ 0
    linarith [mul_le_mul_of_nonneg_left (hm (direction y)) (hu.r_pos hy).le]
  have he : D.heightForm F = (D.jet (extension u s)).2.val := by
    rw [eq_sub_of_add_eq (D.hessian_eq hu hx hs), hu.jet_height hs x D]
    ext i j
    rw [Matrix.sub_apply, Frame.heightForm, Frame.heightForm, of_apply, of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    change W u (extension u s + (-s x) • r u) x.val _ _ = _
    rw [W_line (F := extension u s) hs hu.r_one hx hu, hu.W_r hx, D.orthonormal hu hx]
    ring
  rw [← he]
  exact D.negative_form hu hx hf hl

include hu in
theorem Frame.volume_cancellation (D : Frame u θ) (hh : ‖θ‖ = 1) :
    massConstant n * D.second.det * (D.frameᴴ * D.frame).det = massConstant n := by
  have h := congrArg Matrix.det (D.frame_eq hu hh)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
  rw [Matrix.det_mul]
  linear_combination massConstant n * h

end StrictSupport
end KneserPoulsen
