module

public import KneserPoulsen.DensityInvariant
public import KneserPoulsen.LinearHeights

/-!
§3.2–3. Uniform bounds for smooth heights

The scalar density descends through the compact quotient. Norm bounds
on the full space of frames apply to any pointwise selection.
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

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {F : Space (n+1) → ℝ} (hu : StrictSupport u)
include hu

theorem continuous_density (hf : SmoothOne F) :
    Continuous (fun a : FrameSpace u =>
      jetDensity a.D.frame (massConstant n * a.D.second.det) (a.D.jet F)) := by
  have hc : Continuous (fun y : Matrix (Fin n) (Fin n) ℝ × ℝ × HeightJet n =>
      jetDensity y.1 y.2.1 y.2.2) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (smooth_jetDensity contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd).continuousAt
  exact hc.comp ((continuous_frame hu).prodMk
    ((continuous_const.mul (continuous_second hu).matrix_det).prodMk (continuous_jet hu hf)))

theorem data_bound {G : Space (n+1) → ℝ} (hf : SmoothOne F) (hg : SmoothOne G)
    (s : C(Sphere n, ℝ)) :
    ∃ M : ℝ, ∀ a : FrameSpace u,
      ‖((a.D.frame, s a.x * (massConstant n * a.D.second.det), a.D.jet F, a.D.jet G) :
        Ray.Data n)‖ ≤ M := by
  let := compact hu
  let f : FrameSpace u → Ray.Data n := fun a => (a.D.frame, s a.x *
    (massConstant n * a.D.second.det), a.D.jet F, a.D.jet G)
  have hc : Continuous f :=
    (continuous_frame hu).prodMk (((s.continuous.comp continuous_x).mul
      (continuous_const.mul (continuous_second hu).matrix_det)).prodMk
        ((continuous_jet hu hf).prodMk (continuous_jet hu hg)))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M, fun a => hM a (mem_univ _)⟩

end FrameSpace

variable (hu : StrictSupport u)
include hu

theorem density_continuous {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) :
    Continuous (hu.density s) := by
  rw [(FrameSpace.quotient hu).continuous_iff]
  have he : hu.density s ∘ FrameSpace.x = fun a : FrameSpace u =>
      jetDensity a.D.frame (massConstant n * a.D.second.det) (a.D.jet (extension u s)) := by
    funext a
    exact a.D.density_eq (hu.basisAt a.x) hu (norm_eq_of_mem_sphere a.x) hs
  rw [he]
  exact FrameSpace.continuous_density hu hs

theorem length_continuous {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) :
    Continuous (fun x : Sphere n => jetLength ((hu.basisAt x).jet (extension u s)).1) := by
  rw [(FrameSpace.quotient hu).continuous_iff]
  let f := fun x : Sphere n => jetLength ((hu.basisAt x).jet (extension u s)).1
  have he : f ∘ FrameSpace.x = fun a : FrameSpace u => jetLength (a.D.first (extension u s)) := by
    funext a
    change jetLength ((hu.basisAt a.x).first (extension u s)) = _
    rw [jetLength, (hu.basisAt a.x).first_norm_eq a.D, jetLength]
  change Continuous (f ∘ FrameSpace.x)
  rw [he]
  exact (jetLength_continuous n).comp (FrameSpace.continuous_first hu hs)

end StrictSupport
end KneserPoulsen
