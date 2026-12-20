module

public import KneserPoulsen.LevelRelaxation

/-!
Only projection comparison and recovery of the admissible branch from the variation measure remain in this reduction.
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



def ProjectionInputs : Prop :=
  let M := hu.model hp hg hn
  ∃ b : ℝ, 0 < b ∧ hu.projectionLaw hp hg hn 0 b ∧
    ∀ k, hu.projectionLaw hp hg hn (M.level k) b ∧ hu.recoveryLaw hp hg hn (M.level k) b

theorem obstacles_of_projection (h : hu.ProjectionInputs hp hg hn) :
    hu.ObstacleInputs hp hg hn := by
  obtain ⟨b,hb,h₀,h⟩ := h
  refine ⟨fun k _ hs => hu.relaxation_of_projection hp hg hn hb k (h k).1 (h k).2 hs,?_,?_⟩
  · dsimp only
    intro s hs
    filter_upwards [hu.boundary_eventually hp hg hn hb (fun k => (h k).1) hs] with k hk t ht _
    exact hk _ ht
  · dsimp only
    intro s hs i k hk _ L hL
    exact hu.trial_projection hp hg hn hb h₀ hs i hk L hL

end StrictSupport

open StrictSupport

def AllProjectionInputs (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (u : Space (n+1) → ℝ) (hu : StrictSupport u)
    (p : Space (n+1)) (hp : ‖p‖ < 1) (hg : Separated u p), hu.ProjectionInputs hp hg hn

theorem obstacles_of_projections (h : AllProjectionInputs n) : AllObstacleInputs n :=
  fun hn u hu p hp hg => hu.obstacles_of_projection hp hg hn (h hn u hu p hp hg)

theorem both_of_projection (h : ∀ n : ℕ, 2 ≤ n → AllProjectionInputs n) : TheoremA ∧ TheoremB :=
  both_of_obstacles fun n hn => obstacles_of_projections (h n hn)

end KneserPoulsen
