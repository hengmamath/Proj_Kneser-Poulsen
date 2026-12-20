module

public import KneserPoulsen.SphereCoordinates
public import KneserPoulsen.ShiftImplementation
public import KneserPoulsen.SelfAdjoint
public import KneserPoulsen.AmbientArea

/-!
§3.2–3.3. First variation and Lemma 3.1 for the actual support data

Neither the angular chart nor a moving-frame identity is assumed. Both are
constructed from the support and the dimension.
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

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem smoothCost_deriv {s k : C(Sphere n, ℝ)} (hs : s ∈ heights u) (hk : k ∈ heights u)
    (t : ℝ) :
    HasDerivAt (fun r : ℝ => (hu.model hp hg hn).smoothCost (dVg u) (s + r • k))
      (-(∫ x, k x * hu.density (s + t • k) x ∂dVg u)) t := by
  let := hu.volume_finite
  let C : Stokes.RoundChart n := Stokes.sphereChart (by omega)
  exact (C.movingFrame hu hp hg hn).variation (hu.model_linear hp hg hn) hs hk t

theorem firstVariation : (hu.model hp hg hn).FirstVariation (dVg u) := by
  intro s hs w hw t _
  have h := hu.model_linear hp hg hn
  exact hu.smoothCost_deriv hp hg hn hs ((hu.model hp hg hn).sub_smooth h hw hs) t

end StrictSupport

open StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}

theorem lemma_3_1_support (hn : 2 ≤ n) (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    {s k₁ k₂ : C(Sphere n, ℝ)} (hs : s ∈ heights u)
    (hk₁ : k₁ ∈ heights u) (hk₂ : k₂ ∈ heights u) :
    (∫ x, k₁ x * (hu.model hp hg hn).linearization s k₂ x ∂dVg u) =
      ∫ x, k₂ x * (hu.model hp hg hn).linearization s k₁ x ∂dVg u := by
  let := hu.volume_finite
  let C : Stokes.RoundChart n := Stokes.sphereChart (by omega)
  exact lemma_3_1 (hu.model_linear hp hg hn) (C.movingFrame hu hp hg hn) hs hk₁ hk₂

end KneserPoulsen
