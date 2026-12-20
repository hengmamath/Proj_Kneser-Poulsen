module

public import KneserPoulsen.ModelReduction
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
§5. Smooth ambient tests are dense in the space of continuous heights.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}


variable (hu : StrictSupport u)
include hu

theorem smooth_restriction {s : C(Sphere n, ℝ)} {f : Space (n+1) → ℝ}
    (h : ∀ x : Sphere n, ContDiffAt ℝ ∞ f x.val) (he : ∀ x : Sphere n, s x = f x.val) :
    s ∈ heights u := by
  refine ⟨hu.extension_homogeneous s, fun x hx => ?_⟩
  have hf : ContDiffAt ℝ ∞ f (NormedSpace.normalize x) := by
    rw [← direction_val hx]
    exact h _
  have hd : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  refine ((hu.r_smooth hx).mul (hf.comp x hd)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [extension, he, direction_val hy]
  rfl

theorem smooth_test_mem {s : C(Sphere n, ℝ)} (h : SmoothTest s) : s ∈ heights u := by
  obtain ⟨_,f,hf,he⟩ := h
  exact hu.smooth_restriction (fun _ => hf.contDiffAt) he

theorem dense_heights : Dense (heights u) := by
  intro k
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨f,hf⟩ := k.exists_extension'
    (show IsClosed (Sphere n) from Metric.isClosed_sphere).isClosedEmbedding_subtypeVal
  obtain ⟨g,hg,hd,_⟩ := f.continuous.exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  let s : C(Sphere n, ℝ) := ⟨fun x => g x.val, hg.continuous.comp continuous_subtypeVal⟩
  refine ⟨s, hu.smooth_restriction (fun _ => hg.contDiffAt) (fun _ => rfl), ?_⟩
  rw [dist_comm, ContinuousMap.dist_lt_iff hδ]
  intro x
  rw [← show f x.val = k x from congrFun hf x]
  exact hd _
end StrictSupport
end KneserPoulsen
