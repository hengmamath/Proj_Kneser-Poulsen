module

public import KneserPoulsen.PolarCoordinates

/-!
§3.4. Scalar identities and formula (Jac)

This calculation includes the conversion from round area to the
volume factor of the induced metric. All radii are strictly positive.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

theorem polar_slope_identity {s c d l a D : ℝ} (hs : 0 < s) (hc : c ^ 2 = 1 + s ^ 2)
    (ha : s * a = d + (s - c) * D) (hl : l * s = d * c - D) :
    d + l = (s + c) * a := by
  apply mul_left_cancel₀ hs.ne'
  linear_combination hl - (s + c) * ha + D * hc

theorem polar_slope (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (hθ : ‖θ‖ = 1) (w : E) {l : ℝ}
    (hl : l * sinhρ u p θ = L u w θ * L u (timeAxis p) θ -
      (κ w * κ (timeAxis p) - ⟪w, timeAxis p⟫)) :
    L u w θ + l = (sinhρ u p θ + L u (timeAxis p) θ) *
      denominator (timeAxis p) w (polarDirection u p θ) :=
  polar_slope_identity (hu.sinhρ_pos hg (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)))
    (hu.polar_sq hp hθ hg) (hu.denominator_mul hp hθ w) hl

theorem volume_curvature (hu : StrictSupport u) (hθ : θ ≠ 0) (n : ℕ) :
    volumeFactor u θ n * curvature u θ n =
      r u θ * (A u θ).det / Real.sqrt (R u θ) ^ (n+1) := by
  have hr := hu.r_pos hθ
  have hR := hu.sqrtR_pos hθ
  rw [volumeFactor, curvature, pow_succ _ (n+1), div_pow]
  field_simp

section

variable {u : Flat.Space (n+1) → ℝ} {p : Flat.Space (n+1)}

def areaDensity (u : Flat.Space (n+1) → ℝ) (p w : Flat.Space (n+1)) (θ : Sphere n) :=
  z u (timeAxis p) θ.val * curvature u θ.val n /
    (sinhρ u p θ.val ^ (n+1) * denominator (timeAxis p) w (polarDirection u p θ.val) ^ n)

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (w : Flat.Space (n+1))

include hu hp hg

theorem areaDensity_pos (θ : Sphere n) : 0 < areaDensity u p w θ := by
  have hθ := norm_eq_of_mem_sphere θ
  have h := ((hu.polarDirection_extension hg).norm θ.val).trans hθ
  exact div_pos (mul_pos (hu.z_pos hp hg hθ) (hu.curvature_positive hθ _))
    (mul_pos (pow_pos (hu.sinhρ_pos hg (ne_zero_of_mem_unit_sphere θ)) _)
      (pow_pos (denominator_pos _ _ h) _))

theorem jacobian (θ : Sphere n) :
    Extension.jacobian (Ω u p w) θ = volumeFactor u θ.val n * areaDensity u p w θ := by
  have hθ := norm_eq_of_mem_sphere θ
  have hn := ne_zero_of_mem_unit_sphere θ
  have hr := hu.r_pos hn
  have hR := hu.sqrtR_pos hn
  rw [Extension.jacobian, abs_of_pos (hu.Ω_det_pos hg w hθ), hu.Ω_det hg w hθ, areaDensity,
    ← mul_div_assoc, mul_left_comm _ (z _ _ _), hu.volume_curvature hn, z_axis _ hp,
    sinhρ, div_pow]
  field_simp

end
end StrictSupport
end KneserPoulsen
