module

public import KneserPoulsen.KernelLimit
public import KneserPoulsen.DensityCriterion

/-!
Density recovery on each positive level and the two theorems of §1.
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


/-- Nonnegativity of the absolutely continuous density of the corrected
variation recovers the unrelaxed constraint in the uniform closure. -/
theorem density_recovery : hu.DensityCriterion hp hg hn := by
  let := hu.volume_finite
  intro b hb hr ε hε he s hs μ ν hμ hν h hd
  let G := hu.family hp hg hn hε.le b (‖s‖ + 1)
  have hs' : s ∈ G.domain b := G.mem hs (lt_add_one _)
  exact hu.annular_closed hp hg hn hε.le he (G.annular_control hr hb.le hε hs' h hd)

end StrictSupport

/-- Kneser–Poulsen inequalities in Euclidean space and on the sphere. -/
theorem kneser_poulsen : TheoremA ∧ TheoremB :=
  both_of_recovery fun _ _ hn _ hu _ hp hg => hu.density_recovery hp hg hn

/-- Theorem A for finite nonempty families of closed Euclidean balls. -/
theorem theoremA : TheoremA := kneser_poulsen.1

/-- Theorem B for open and closed spherical caps. -/
theorem theoremB : TheoremB := kneser_poulsen.2

end KneserPoulsen
