module

public import KneserPoulsen.SliceContinuity

/-!
Joint continuity of the full graph integrand on the frame space.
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

namespace FrameSpace

open scoped Matrix.Norms.L2Operator
open Garding

variable {X : Type} [TopologicalSpace X] {b : X → FrameSpace u}
    {a δ t : X → ℝ} {q : X → Space (n+1)} {Z : X → Space (n+1) →L[ℝ] Space (n+1)}
    (hu : StrictSupport u)
include hu

variable (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) {d : ℝ}
    (hd : 0 < d) {ε : ℝ}

omit hu in
theorem continuous_ambientMatrix (hz : Continuous Z) :
    Continuous (fun y => Frame.ambientMatrix e (Z y)) := by
  apply continuous_matrix
  intro i j
  simp only [Frame.ambientMatrix_apply]
  exact continuous_const.inner (hz.clm_apply continuous_const)

theorem continuous_columns :
    Continuous (fun b : FrameSpace u => b.D.columns e) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.inner (continuous_v hu j)

include hd in
theorem continuous_graphColumns :
    Continuous (fun b : FrameSpace u => b.D.graphColumns e d) :=
  ((continuous_const.mul (hu.radius_continuous.comp continuous_x)).sqrt.inv₀
    (fun y => (Real.sqrt_pos.2 (mul_pos hd (hu.r_pos (ne_zero_of_mem_unit_sphere y.x)))).ne')).smul
      ((continuous_columns hu e).matrix_mul (continuous_frame hu))

theorem continuous_graphBase (hb : Continuous b) (ha : Continuous a) (hq : Continuous q)
    (ht : Continuous t) :
    Continuous (fun y => (b y).D.graphBase (a y) (q y) d (t y)) := by
  have hc := (continuous_frame hu).comp hb
  exact (hc.matrix_conjTranspose.mul ((continuous_sliceForm hu hb ha hq continuous_const).add
    (ht.smul continuous_const))).mul hc

include hd in
theorem continuous_graphValue (hb : Continuous b) (ha : Continuous a) (hq : Continuous q)
    (ht : Continuous t) (hz : Continuous Z) :
    Continuous (fun y => (b y).D.graphValue e (a y) (q y) d (t y) ε (Z y)) := by
  rw [← continuousOn_univ]
  exact GraphPolynomial.continuousOn_density (continuous_ambientMatrix e hz).continuousOn
    ((continuous_graphColumns hu e hd).comp hb).continuousOn
    (continuous_graphBase hu hb ha hq ht).continuousOn
    ((jetLength_continuous _).comp (continuous_sliceFirst hu hb ha hq)).continuousOn
    (continuous_const.mul ((continuous_second hu).comp hb).matrix_det).continuousOn
    continuousOn_const (fun _ _ => (jetLength_pos _).ne')

end FrameSpace
end StrictSupport
end KneserPoulsen
