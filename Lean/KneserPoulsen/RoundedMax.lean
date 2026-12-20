module

public import KneserPoulsen.SmoothRamp

/-!
A smooth local maximum which agrees exactly with the background wherever the test lies below.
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


open scoped Matrix.Norms.L2Operator
open Garding
open Metric

variable {q w k v : C(Sphere n,ℝ)} {ε t d δ c : ℝ} {x : Sphere n}

def roundedMax (δ : ℝ) (q s : C(Sphere n,ℝ)) :=
  s + scalarHeight (SmoothRamp.smooth δ) (q-s)

theorem roundedMax_eq (hδ : 0 < δ) (h : q x ≤ s x) : roundedMax δ q s x = s x := by
  change s x + SmoothRamp.ramp δ (q x - s x) = _
  rw [SmoothRamp.vanish hδ (sub_nonpos.mpr h),add_zero]

theorem roundedMax_close (hδ : 0 < δ) (q s : C(Sphere n,ℝ)) (x : Sphere n) :
    |roundedMax δ q s x - max (q x) (s x)| ≤ δ := by
  have he : max (q x) (s x) = s x + max (q x - s x) 0 := by
    rw [add_max,add_sub_cancel,add_zero]
  rw [he]
  change |s x + SmoothRamp.ramp δ (q x-s x) - _| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact SmoothRamp.approximation hδ _

theorem roundedMax_mem (δ : ℝ)
    (hs : s ∈ (hu.model hp hg hn).smooth) (hw : w ∈ (hu.model hp hg hn).smooth) :
    roundedMax δ s w ∈ (hu.model hp hg hn).smooth := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  exact M.add_smooth hl hw (hu.scalar_mem (SmoothRamp.smooth δ) (M.sub_smooth hl hs hw))

theorem roundedMax_jet (hδ : 0 < δ)
    (hs : s ∈ (hu.model hp hg hn).smooth) (hw : w ∈ (hu.model hp hg hn).smooth) (x : Sphere n) :
    let M := hu.model hp hg hn
    ∃ a ∈ Icc (0:ℝ) 1, ∃ c : ℝ, |c| ≤ δ ∧ ∃ V : symmetricMatrices n, V.val.PosSemidef ∧
      M.jet (roundedMax δ s w) x =
        a • M.jet s x + (1-a) • M.jet w x + c • M.jet 1 x + (0,V) := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hh := M.sub_smooth hl hs hw
  have hφ := SmoothRamp.smooth δ
  obtain ⟨V,hV,h⟩ := hu.scalar_jet hφ hh x (hu.basisAt x) (SmoothRamp.convex hδ _)
  let a := deriv (SmoothRamp.ramp δ) ((s-w) x)
  let c := SmoothRamp.ramp δ ((s-w) x) - (s-w) x*a
  refine ⟨a,SmoothRamp.slope δ _,c,SmoothRamp.error hδ _,V,hV,?_⟩
  change M.jet (w+scalarHeight hφ (s-w)) x = _
  change M.jet (scalarHeight hφ (s-w)) x = a • M.jet (s-w) x + c • M.jet 1 x + (0,V) at h
  have he : M.jet (s-w) x = M.jet s x - M.jet w x := by
    have hh' := hl.jet_line _ hs _ hw (-1) x
    rw [show s + (-1 : ℝ) • w = s-w by module] at hh'
    rw [hh']
    module
  rw [M.add_jet hl hw (hu.scalar_mem hφ hh),h,he]
  module

end StrictSupport
end KneserPoulsen
