module

public import KneserPoulsen.GraphInverse

/-!
Continuity of the spherical two-jet in the base point, frame and ambient variables.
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

theorem continuous_v (i : Fin n) : Continuous (fun b : FrameSpace u => b.D.v i) := by
  have hc := continuous_subtypeVal.comp (continuous_x (u := u))
  have hq := continuous_q hu i.succ
  exact (hu.radius_continuous.comp continuous_x).smul (hq.sub ((hc.inner (𝕜 := ℝ) hq).smul hc))

theorem continuous_tangentMatrix (hb : Continuous b) (hz : Continuous Z) :
    Continuous (fun y => (b y).D.tangentMatrix (Z y)) :=
  continuous_matrix fun i j =>
    (hz.clm_apply ((continuous_v hu j).comp hb)).inner ((continuous_v hu i).comp hb)

omit hu in
theorem continuous_sliceGradient (hb : Continuous b) (ha : Continuous a) (hq : Continuous q) :
    Continuous (fun y => Frame.sliceGradient (b y).x.val (a y) (q y)) := by
  have hc := continuous_subtypeVal.comp (continuous_x.comp hb)
  exact hq.add ((ha.sub (hq.inner hc)).smul hc)

theorem continuous_sliceFirst (hb : Continuous b) (ha : Continuous a) (hq : Continuous q) :
    Continuous (fun y => (b y).D.sliceFirst (a y) (q y)) := by
  have hi (i : Fin (n+1)) : Continuous (fun y => (b y).D.sliceFirst (a y) (q y) i) := by
    simp only [Frame.sliceFirst,OrthonormalBasis.repr_apply_apply]
    exact ((continuous_basis i).comp hb).inner
      (boost_continuous (hu.normal_continuous.comp (continuous_x.comp hb))
        (continuous_sliceGradient hb ha hq))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp (continuous_pi hi)

theorem continuous_offset (hb : Continuous b) (ha : Continuous a) (hq : Continuous q) :
    Continuous (fun y => (b y).D.offsetMatrix (a y) (q y)) := by
  have hc := continuous_subtypeVal.comp (continuous_x.comp hb)
  have hg := (continuous_gradient hu.smoothOne).comp hb
  exact ((ha.sub (hq.inner hc)).smul (continuous_tangentMatrix hu hb continuous_const)).add
    (((hg.inner (continuous_sliceGradient hb ha hq)).div
      (continuous_const.sub (hg.norm.pow 2)) (fun y =>
        (hu.R_pos (ne_zero_of_mem_unit_sphere (b y).x)).ne')).smul
      (continuous_tangentMatrix hu hb ((continuous_hessian hu.smoothOne).comp hb)))

theorem continuous_sliceForm (hb : Continuous b) (ha : Continuous a) (hq : Continuous q)
    (hz : Continuous Z) :
    Continuous (fun y => (b y).D.sliceForm (a y) (q y) (Z y)) :=
  ((hu.radius_continuous.comp (continuous_x.comp hb)).inv₀ (fun y =>
    (hu.r_pos (ne_zero_of_mem_unit_sphere (b y).x)).ne')).smul
      ((continuous_tangentMatrix hu hb hz).add (continuous_offset hu hb ha hq))

theorem continuous_sliceJet (hb : Continuous b) (ha : Continuous a) (hq : Continuous q)
    (hz : Continuous Z) :
    Continuous (fun y => (b y).D.sliceJet (a y) (q y) (Z y)) := by
  have h₁ := continuous_sliceFirst hu hb ha hq
  have hh := continuous_sliceForm hu hb ha hq hz
  have hc : Continuous (fun y => Frame.symmetrize ((b y).D.sliceForm (a y) (q y) (Z y))) :=
    ((continuous_const (y := (2 : ℝ)⁻¹)).smul (hh.add hh.matrix_transpose)).subtype_mk _
  exact h₁.prodMk (hc.sub (((PiLp.continuous_apply _ _ 0).comp h₁).smul continuous_const))

end FrameSpace
end StrictSupport
end KneserPoulsen
