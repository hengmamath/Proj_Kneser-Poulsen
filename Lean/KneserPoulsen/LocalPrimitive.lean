module

public import KneserPoulsen.HeightCoordinates

/-!
§3.4. Local primitive on the sphere

Both sides are expressed as measures on the actual parameter sphere.
Restriction to a measurable region commutes with the area formula.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

def density (hu : StrictSupport u) (s : C(Sphere n, ℝ)) (x : Sphere n) :=
  let D := hu.basisAt x
  jetDensity D.frame (massConstant n * D.second.det) (D.jet (extension u s))

def primitive (hu : StrictSupport u) (p : Space (n+1)) (s : C(Sphere n, ℝ)) (x : Sphere n) :=
  ∫ t in Ioi (0 : ℝ), z u (timeAxis p) x.val *
    hu.density (s + t • hu.ambientHeight (timeAxis p)) x

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (w : Space (n+1))

include hu hp hg

theorem primitive_eq (hn : 0 < n) (x : Sphere n) :
    hu.primitive p (hu.ambientHeight w) x = areaDensity u p w x / (area n).real univ := by
  rw [primitive, ← Frame.normalmass hn hu hp hg w x (hu.basisAt x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [density, extension_line, hu.extension_ambient]
  rw [(hu.basisAt x).jet_line (hu.ambient_smooth _) (hu.ambient_smooth _)
    (ne_zero_of_mem_unit_sphere x) hu]

theorem primitive_area (hn : 0 < n) {s : Set (Sphere n)} (hs : MeasurableSet s) :
    (∫ x in s, hu.primitive p (hu.ambientHeight w) x ∂dVg u) =
      (area n).real ((hu.Ω_extension hg w).sphereMap '' s) / (area n).real univ := by
  simp_rw [hu.primitive_eq hp hg w hn]
  rw [integral_div, hu.areaDensity_integral hp hg w hn hs]

theorem primitive_total (hn : 0 < n) :
    (∫ x, hu.primitive p (hu.ambientHeight w) x ∂dVg u) = 1 := by
  simp_rw [hu.primitive_eq hp hg w hn]
  exact hu.areaDensity_total hp hg w hn

end StrictSupport
end KneserPoulsen
