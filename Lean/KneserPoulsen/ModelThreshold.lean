module

public import KneserPoulsen.SphereMass
public import KneserPoulsen.FixedGeometry
public import KneserPoulsen.HeightApproximation

/-!
§8.4. All geometric, compactness and mass data for the boundary threshold.

The two constants are parameters for the mixed second variation.
The directions record the time, spatial and scaling coordinates.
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
  {s : C(Sphere n, ℝ)}


variable (c D : ℝ → ℝ) (hc : ∀ t, 0 < t → 0 < c t)

def thresholdData : ThresholdData n := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  exact {
    A := closure M.admissible
    B := M.B (dVg u)
    J := heightIntegral (dVg u)
    z := M.z
    positive := M.positive
    ε := M.level
    density_pos := M.level_pos
    density_zero := M.tendsto_level
    C := fun k => M.closedClass (M.level k)
    compact_ball := fun k r _ => hu.closedClass_compact_ball hp hg hn (M.level_pos k).le r
    z_mem := M.z_closed_level
    subset := M.level_subset
    continuous := M.continuous_B (dVg u) (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn)
    single_cap := fun _ => lemma_7_1 hu hp hg hn
    upper_bound := hu.controls_norm hp hg hn
    maximum_test := hu.model_maximumTest hp hg hn M.level_pos
    mass := M.mass (dVg u)
    shifts := hu.model_shifts hp hg hn
    c := c
    D := D
    c_pos := hc
    e₀ := EuclideanSpace.single 0 1
    e := fun i => EuclideanSpace.single i.succ 1 }

theorem compact_level (k : ℕ) :
    let M := hu.model hp hg hn
    IsCompact (M.closedClass (M.level k)) :=
  (hu.thresholdData hp hg hn (fun _ => 1) (fun _ => 0) (fun _ _ => one_pos)).compact k
end StrictSupport
end KneserPoulsen
