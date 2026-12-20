module

public import KneserPoulsen.TranslationKernel

/-!
§8.1. Adding the scaling term gives the negative homogeneity times the height.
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

open scoped Matrix.Norms.L2Operator
open Garding
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


theorem scaling_kernel (hs : s ∈ heights u) (x : Sphere n) :
    let M := hu.model hp hg hn
    M.linearization s (hu.translationKernel x + s x • s) x =
      -((n:ℝ)+1) * s x * M.raw s x := by
  intro M
  let D := hu.basisAt x
  have hx : M.jet (hu.translationKernel x + s x • s) x =
      M.jet (hu.translationKernel x) x + s x • M.jet s x :=
    hu.coordinate_line (hu.kernel_mem x) hs _ x
  apply jetLinearization_radial
  · rw [hx,map_add,map_smul,show jetMatrix (M.frame x) (M.jet (hu.translationKernel x) x) = 0 from
      hu.kernel_matrix x D,zero_add]
  · rw [hx,Prod.fst_add,Prod.smul_fst,show (M.jet (hu.translationKernel x) x).1 = _ from
      hu.kernel_first x D,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_right,jetLength_sq]
    have he : (M.jet s x).1 0 = s x := hu.jet_height hs x D
    simp only [RCLike.conj_to_real,one_mul,he]
    ring

theorem signed_pointwise (hs : s ∈ heights u)
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) (x : Sphere n) :
    let M := hu.model hp hg hn
    let w := fun i => hu.spatialHeight (timeAxis p) (e i)
    (-(M.z x * M.linearization s M.z x)) + (∑ i, w i x * M.linearization s (w i) x) +
      s x * M.linearization s s x = -((n:ℝ)+1)*s x*M.raw s x := by
  intro M w
  obtain ⟨F,hF⟩ := M.linearization_agree (hu.model_linear hp hg hn) s x
  have hw (i) : F (w i) = M.linearization s (w i) x := hF _ (hu.spatialHeight_mem _ _)
  have h₀ : F M.z = M.linearization s M.z x := hF _ M.z_smooth
  have h₁ : F s = M.linearization s s x := hF _ hs
  have h₂ := hF _ (heights_line (hu.kernel_mem x) hs (s x))
  have h₃ := h₂.trans (hu.scaling_kernel hp hg hn hs x)
  rw [hu.translation_kernel (timeAxis p) e x] at h₃
  change F ((-(M.z x)) • M.z + ∑ i, w i x • w i + s x • s) = _ at h₃
  simpa only [map_add,map_smul,map_sum,smul_eq_mul,neg_mul,hw,h₀,h₁] using h₃
end StrictSupport
end KneserPoulsen
