module

public import KneserPoulsen.LocalMaxJet
public import KneserPoulsen.LiftTwoContinuity

/-!
Locality of the homogeneous extension, the geometric jet and the differential constraint.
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

theorem extension_local {θ : Space (n+1)} (hθ : θ ≠ 0)
    (he : s =ᶠ[𝓝 (direction θ)] q) :
    extension u s =ᶠ[𝓝 θ] extension u q := by
  filter_upwards [(direction_continuousAt hθ).eventually he] with z hz
  exact congrArg (fun a => r u z * a) hz

theorem heights_local (hu : StrictSupport u)
    (h : ∀ x : Sphere n, ∃ q ∈ heights u, s =ᶠ[𝓝 x] q) : s ∈ heights u := by
  refine ⟨hu.extension_homogeneous s,fun z hz => ?_⟩
  obtain ⟨q,hq,he⟩ := h (direction z)
  exact (SmoothOne.smooth hq z hz).congr_of_eventuallyEq (extension_local hz he)

theorem jets_local (hs : s ∈ heights u) (hq : q ∈ heights u) (he : s =ᶠ[𝓝 x] q) :
    (hu.model hp hg hn).jet s x = (hu.model hp hg hn).jet q x := by
  have hx := ne_zero_of_mem_unit_sphere x
  have hd : direction x.val = x := Subtype.ext
    ((direction_val hx).trans (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)))
  have he' : extension u s =ᶠ[𝓝 x.val] extension u q :=
    extension_local hx (by rwa [hd])
  have hg : gradient (extension u s) =ᶠ[𝓝 x.val] gradient (extension u q) := by
    filter_upwards [show fderiv ℝ (extension u s) =ᶠ[𝓝 x.val] fderiv ℝ (extension u q) from he'.fderiv] with z hz
    apply (toDual ℝ _).injective
    rw [toDual_gradient,toDual_gradient,hz]
  let D := hu.basisAt x
  have hf : D.first (extension u s) = D.first (extension u q) := by
    rw [Frame.first,Frame.first,hg.self_of_nhds]
  have hW : D.heightForm (extension u s) = D.heightForm (extension u q) := by
    ext i j
    rw [Frame.heightForm,Frame.heightForm,Matrix.of_apply,Matrix.of_apply,
      hu.W_formula hx hs,hu.W_formula hx hq,hg.fderiv_eq,liftTime,liftTime,hg.self_of_nhds]
  change D.jet (extension u s) = D.jet (extension u q)
  rw [Frame.jet,Frame.jet,hW,hf]

theorem relaxed_local (ε t : ℝ) (s : C(Sphere n,ℝ))
    (h : ∀ x : Sphere n, ∃ q ∈ heights u, s =ᶠ[𝓝 x] q ∧
      let M := hu.model hp hg hn
      relaxJet (M.jet q x) t ∈ admissibleJets (M.frame x) (M.γ x) ε) :
    s ∈ (hu.model hp hg hn).relaxedSmooth ε t := by
  have hs := heights_local hu (s := s) (fun x => by
    obtain ⟨q,hq,he,_⟩ := h x
    exact ⟨q,hq,he⟩)
  refine ⟨hs,fun x => ?_⟩
  obtain ⟨q,hq,he,hx⟩ := h x
  rw [hu.jets_local hp hg hn hs hq he]
  exact hx

end StrictSupport
end KneserPoulsen
