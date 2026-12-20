module

public import KneserPoulsen.AnnularSmoothing

/-!
Restricting the smooth average to a fixed annular radius gives a smooth spherical height.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {K η : ℝ} (hu : StrictSupport u) {s : C(Sphere n,ℝ)}

def kernelHeight (hu : StrictSupport u) (s : C(Sphere n,ℝ)) (ρ : ℝ)
    (φ : RadialKernel (Space (n+1)) η) : C(Sphere n,ℝ) :=
  hu.slice (scaleTwo ρ (LinearTest.smooth φ (liftTwo u s)))
    (fun _ => smooth_scaleTwo (LinearTest.smooth_contDiff φ (hu.continuous_liftTwo s)).contDiffAt)

theorem kernel_smooth (s : C(Sphere n,ℝ)) (ρ : ℝ) (φ : RadialKernel (Space (n+1)) η) :
    hu.kernelHeight s ρ φ ∈ heights u := hu.slice_smooth _

def sample (u : Space (n+1) → ℝ) (s : C(Sphere n,ℝ)) (ρ : ℝ)
    (y : Space (n+1)) (x : Sphere n) : ℝ :=
  (ρ^2)⁻¹ * liftTwo u s (ρ • x.val - y) / r u x.val

include hu in
theorem sample_zero (s : C(Sphere n,ℝ)) (hρ : 0 < ρ) (x : Sphere n) :
    sample u s ρ 0 x = s x := by
  rw [sample,sub_zero,hu.liftTwo_unit hρ,inv_mul_cancel_left₀ (pow_ne_zero _ hρ.ne'),
    mul_div_cancel_left₀ _ (hu.r_pos (ne_zero_of_mem_unit_sphere x)).ne']

include hu in
theorem continuous_sample (s : C(Sphere n,ℝ)) (ρ : ℝ) :
    Continuous (fun z : Space (n+1) × Sphere n => sample u s ρ z.1 z.2) :=
  by
    have hx : Continuous (fun z : Space (n+1) × Sphere n => ρ • z.2.val - z.1) :=
      by fun_prop
    have hr : Continuous (fun z : Space (n+1) × Sphere n => r u z.2.val) :=
      hu.radius_continuous.comp continuous_snd
    have h := ((continuous_const (y := (ρ^2)⁻¹)).mul ((hu.continuous_liftTwo s).comp hx)).div
      hr (fun z => (hu.r_pos (ne_zero_of_mem_unit_sphere z.2)).ne')
    simpa only [Function.comp_def,Pi.mul_def,Pi.div_def,sample] using! h

theorem kernel_eval (s : C(Sphere n,ℝ)) (ρ : ℝ) (φ : RadialKernel (Space (n+1)) η)
    (x : Sphere n) :
    hu.kernelHeight s ρ φ x = ∫ y, φ.density y * sample u s ρ y x := by
  change (ρ^2)⁻¹ * LinearTest.smooth φ (liftTwo u s) (ρ • x.val) / r u x.val = _
  rw [LinearTest.smooth_eq,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  simp only [sample]
  ring

theorem kernel_relaxed (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    (hε : 0 ≤ ε) (hs : AnnularControl u s ε t₀ K) (ht : t₀ < t) (hρ : ρ ∈ Ioo (1:ℝ) 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, η ≤ δ → ∀ φ : RadialKernel (Space (n+1)) η,
      hu.kernelHeight s ρ φ ∈ (hu.model hp hg hn).relaxedSmooth ε t := by
  obtain ⟨δ,hδ,hδ'⟩ := hu.annular_smoothing hn hε hs ht hρ
  refine ⟨δ,hδ,fun η hη φ => ⟨hu.kernel_smooth s ρ φ,fun x => ?_⟩⟩
  let H := LinearTest.smooth φ (liftTwo u s)
  let D := hu.basisAt x
  have he := Frame.slice_jet hu x D (zero_lt_one.trans hρ.1) (H := H)
    (fun _ => (LinearTest.smooth_contDiff φ (hu.continuous_liftTwo s)).contDiffAt)
    (s := hu.kernelHeight s ρ φ) (fun _ => rfl)
  change relaxJet (D.jet (extension u (hu.kernelHeight s ρ φ))) t ∈
    admissibleJets D.frame (massConstant n * D.second.det) ε
  rw [he,scaleTwo,← div_eq_inv_mul]
  exact hδ' η hη φ ⟨x,D⟩

end StrictSupport
end KneserPoulsen
