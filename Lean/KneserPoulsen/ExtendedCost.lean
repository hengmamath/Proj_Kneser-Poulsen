module

public import KneserPoulsen.ShiftExtension

/-!
§§5 and 7.2. The cost, mass and smooth tests on translated closures

The extended functions are used only at heights admitting a fixed
smooth translation into the closed class. Their values there are
completely determined by the corresponding integrals.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

def B (s : C(Sphere n, ℝ)) := P.extend (P.smoothCost m) s

def mass (s : C(Sphere n, ℝ)) := P.extend (P.smoothMass m) s

def variation (s k : C(Sphere n, ℝ)) := P.extend (fun f => P.oneForm m f k) s

theorem B_smooth (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ P.smooth) : P.B m s = P.smoothCost m s :=
  P.extend_smooth hl (P.cost_regular m hl h) hs

theorem mass_smooth (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ P.smooth) : P.mass m s = P.smoothMass m s :=
  P.extend_smooth hl (P.mass_regular m hl h) hs

theorem variation_smooth (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) : P.variation m s w = P.oneForm m s w :=
  P.extend_smooth hl (P.variation_regular m hl h hw) hs

theorem continuous_B (hl : P.LinearHeights) (h : P.LineVariation m) :
    ContinuousOn (P.B m) (closure P.admissible) :=
  P.continuous_of_backward (P.extend_backward hl (P.cost_regular m hl h))

theorem continuous_mass (hl : P.LinearHeights) (h : P.LineVariation m) :
    ContinuousOn (P.mass m) (closure P.admissible) :=
  P.continuous_of_backward (P.extend_backward hl (P.mass_regular m hl h))

theorem continuous_variation (hl : P.LinearHeights) (h : P.LineVariation m) (hw : w ∈ P.smooth) :
    ContinuousOn (fun f => P.variation m f w) (closure P.admissible) :=
  P.continuous_of_backward (P.extend_backward hl (P.variation_regular m hl h hw))

theorem B_nonnegative (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ closure P.admissible) : 0 ≤ P.B m s := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hs
  exact ge_of_tendsto (P.extend_tendsto hl (P.cost_regular m hl h) hx ht)
    (Eventually.of_forall fun i => P.smoothCost_nonneg m (hx i))

theorem mass_nonnegative (hl : P.LinearHeights) (h : P.LineVariation m)
    (hs : s ∈ closure P.admissible) : 0 ≤ P.mass m s := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hs
  exact ge_of_tendsto (P.extend_tendsto hl (P.mass_regular m hl h) hx ht)
    (Eventually.of_forall fun i => P.smoothMass_nonneg m (hx i))

def shifts (hl : P.LinearHeights) (h : P.LineVariation m) :
    ShiftMass (closure P.admissible) (P.B m) (P.mass m) P.z :=
  P.toShiftMass m _ _ hl.height (fun _ hs =>
    ⟨P.sub_smooth hl hs.1 P.z_smooth, hl.bound _ (P.sub_smooth hl hs.1 P.z_smooth)⟩)
    (P.affine_of_linear hl) (h.first hl) (fun _ => P.B_smooth m hl h)
    (fun _ => P.mass_smooth m hl h)
    (P.extend_backward hl (P.cost_regular m hl h))
    (P.extend_backward hl (P.mass_regular m hl h))

end SmoothShifts

open MeasureTheory Flat
namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
  (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem lineVariation : (hu.model hp hg hn).LineVariation (dVg u) :=
  fun _ hs _ hk => hu.smoothCost_deriv hp hg hn hs hk

def model_shifts :
    let P := hu.model hp hg hn
    ShiftMass (closure P.admissible) (P.B (dVg u)) (P.mass (dVg u)) P.z := by
  let := hu.volume_finite
  exact (hu.model hp hg hn).shifts (dVg u) (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn)

theorem B_ambient (w : Space (n+1)) :
    (hu.model hp hg hn).B (dVg u) (hu.ambientHeight w) = 1 := by
  let := hu.volume_finite
  exact ((hu.model hp hg hn).B_smooth (dVg u) (hu.model_linear hp hg hn)
    (hu.lineVariation hp hg hn) (hu.ambient_mem w)).trans (hu.ambient_cost hp hg hn w)

end StrictSupport
end KneserPoulsen
