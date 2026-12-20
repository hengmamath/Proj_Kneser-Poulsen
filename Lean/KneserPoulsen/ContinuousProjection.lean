module

public import KneserPoulsen.NearbyFrame

/-!
Continuous dependence of the projected control and its trace on the directions and the frame.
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

namespace FrameSpace

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {X : Type} [TopologicalSpace X] {f : X → FrameSpace u}
    {V' : X → Fin n → Space (n+1)} {M' : X → Matrix (Fin n) (Fin n) ℝ}
    (hu : StrictSupport u)

include hu

theorem continuous_metric {v w : X → Space (n+1)} (hf : Continuous f)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun y => g u (f y).x.val (v y) (w y)) := by
  have hc : Continuous (fun x : Sphere n => fderiv ℝ (b u) x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((hu.b_smooth (ne_zero_of_mem_unit_sphere x)).fderiv_right (m := 1)
        (by simp)).continuousAt.comp continuous_subtypeVal.continuousAt)
  have ht : Continuous (fun x : Sphere n => fderiv ℝ (z u 0) x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((hu.z_smooth 0 (ne_zero_of_mem_unit_sphere x)).fderiv_right (m := 1)
        (by simp)).continuousAt.comp continuous_subtypeVal.continuousAt)
  have hb := hc.comp (continuous_x.comp hf)
  have hz := ht.comp (continuous_x.comp hf)
  simp only [g,← z_origin]
  exact ((hb.clm_apply hv).inner (hb.clm_apply hw)).sub ((hz.clm_apply hv).mul (hz.clm_apply hw))

theorem continuous_rows (hf : Continuous f) (hv : Continuous V') :
    Continuous (fun y => (f y).D.rows (Frame.tangential (f y).x.val (V' y))) := by
  have hc := continuous_subtypeVal.comp (continuous_x.comp hf)
  apply continuous_matrix
  intro i j
  have hi := (continuous_apply i).comp hv
  exact continuous_metric hu hf (hi.sub ((hc.inner (𝕜 := ℝ) hi).smul hc))
    ((continuous_v hu j).comp hf)

theorem continuous_projectedControl (hf : Continuous f) (hv : Continuous V') :
    Continuous (fun y => (f y).D.projectedControl (V' y)) :=
  (continuous_rows hu hf hv).matrix_conjTranspose.matrix_mul (continuous_rows hu hf hv)

theorem continuous_controlVectors (hf : Continuous f) (hm : Continuous M') :
    Continuous (fun y => (f y).D.controlVectors (M' y)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp hm)).smul
    ((continuous_v hu j).comp hf)

omit hu in
theorem continuous_radialTerm {q' : X → Space (n+1)} (hf : Continuous f) (hq : Continuous q')
    (hv : Continuous V') :
    Continuous (fun y => Frame.radialTerm (f y).x.val (q' y) (V' y)) := by
  have hc := continuous_subtypeVal.comp (continuous_x.comp hf)
  refine continuous_finsetSum _ fun i _ => ?_
  have hi := (continuous_apply i).comp hv
  exact ((continuous_const.mul (hc.inner (𝕜 := ℝ) hi)).mul (hq.inner hi)).sub
    (((hc.inner hi).pow 2).mul (hq.inner hc))

end FrameSpace
end StrictSupport
end KneserPoulsen
