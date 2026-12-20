module

public import KneserPoulsen.GeometricJet

/-!
§3.4. The local mass of two ambient heights

Every entry in the polynomial and in the area density is evaluated
in the same pointwise frame. No volume-change hypothesis is used.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open Garding

theorem normalmass (hn : 0 < n) (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (w : Space (n+1)) (x : Sphere n) (D : Frame u x.val) :
    (∫ t in Ioi (0 : ℝ), z u (timeAxis p) x.val *
      jetDensity D.frame (massConstant n * D.second.det)
        (D.jet (ambient u w) + t • D.jet (ambient u (timeAxis p)))) =
      areaDensity u p w x / (area n).real univ := by
  have hh := norm_eq_of_mem_sphere x
  have hx := ne_zero_of_mem_unit_sphere x
  have hs := hu.sinhρ_pos hg hx
  let l := (L u w x.val * L u (timeAxis p) x.val -
    (κ w * κ (timeAxis p) - ⟪w, timeAxis p⟫)) / sinhρ u p x.val
  have hl : l * sinhρ u p x.val = L u w x.val * L u (timeAxis p) x.val -
      (κ w * κ (timeAxis p) - ⟪w, timeAxis p⟫) := div_mul_cancel₀ _ hs.ne'
  have he : ⟪(D.jet (ambient u w)).1, (D.jet (ambient u (timeAxis p))).1⟫ =
      l * sinhρ u p x.val := (D.ambient_inner hu hx w (timeAxis p)).trans hl.symm
  have ha := hu.polar_slope hp hg hh w hl
  rw [← D.ambient_length hu hx w, ← D.ambient_length hu hx (timeAxis p)] at ha
  have h := Ray.normalmass (u := D.jet (ambient u (timeAxis p))) (v := D.jet (ambient u w))
    (B := D.frame) (l := l) (a := denominator (timeAxis p) w (polarDirection u p x.val))
    hn D.second.det hs (D.axis_norm hu hx hp hg hh)
    he (D.jet_ambient hu hh w) (D.jet_ambient hu hh (timeAxis p)) ha
  have hz : (D.jet (ambient u (timeAxis p))).1 0 = z u (timeAxis p) x.val :=
    D.first_ambient_zero hu hx _
  rw [hz] at h
  rw [h, D.second_det hu hh]
  rfl

end Frame
end StrictSupport
end KneserPoulsen
