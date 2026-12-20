module

public import KneserPoulsen.GraphTest

/-!
The height of a quadratic test on the sphere of radius equal to the proximal foot radius.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

def testHeight (s : C(Sphere n,ℝ)) (y : Space (n+1))
    (B : Space (n+1) →L[ℝ] Space (n+1)) :=
  hu.slice (scaleTwo ‖G.P s y‖ (G.test s y B))
    (fun _ => smooth_scaleTwo (G.test_smooth s y B).contDiffAt)

theorem testHeight_smooth (s : C(Sphere n,ℝ)) (y : Space (n+1))
    (B : Space (n+1) →L[ℝ] Space (n+1)) : G.testHeight s y B ∈ heights u :=
  hu.slice_smooth _

theorem testHeight_scale (hs : s ∈ G.domain b) (hy : y ≠ 0)
    (B : Space (n+1) →L[ℝ] Space (n+1)) :
    scaleTwo ‖G.P s y‖ (G.test s y B) (G.point s y).val =
      r u (G.point s y).val * s (G.point s y) := by
  have hρ := norm_pos_iff.mpr (G.nonzero hs hy)
  have he := hu.liftTwo_unit hρ s (G.point s y)
  rw [G.radial] at he
  rw [scaleTwo,G.radial,G.test_at,he,inv_mul_cancel_left₀ (pow_ne_zero _ hρ.ne')]

theorem testHeight_at (hs : s ∈ G.domain b) (hy : y ≠ 0)
    (B : Space (n+1) →L[ℝ] Space (n+1)) :
    G.testHeight s y B (G.point s y) = s (G.point s y) := by
  change scaleTwo ‖G.P s y‖ (G.test s y B) (G.point s y).val / r u (G.point s y).val = _
  rw [G.testHeight_scale hs hy,mul_div_cancel_left₀ _
    (hu.r_pos (ne_zero_of_mem_unit_sphere _)).ne']

theorem testHeight_below (hs : s ∈ G.domain b) (hy : y ≠ 0) (ha : HasFDerivAt (G.P s) A y)
    {σ : ℝ} (hσ : 0 < σ) (hi : ∀ v, A (B v) + σ • B v = v) :
    ∀ᶠ z in 𝓝 (G.point s y), G.testHeight s y B z ≤ s z := by
  have hρ := norm_pos_iff.mpr (G.nonzero hs hy)
  have ht : Tendsto (fun z : Sphere n => ‖G.P s y‖ • z.val) (𝓝 (G.point s y)) (𝓝 (G.P s y)) := by
    have hc : Continuous (fun z : Sphere n => ‖G.P s y‖ • z.val) :=
      (continuous_const (y := ‖G.P s y‖)).smul continuous_subtypeVal
    simpa only [G.radial] using hc.tendsto (G.point s y)
  filter_upwards [ht.eventually (G.test_below hs ha hσ hi)] with z hz
  change (‖G.P s y‖^2)⁻¹ * G.test s y B (‖G.P s y‖ • z.val) / r u z.val ≤ s z
  rw [div_le_iff₀ (hu.r_pos (ne_zero_of_mem_unit_sphere z)),inv_mul_le_iff₀ (pow_pos hρ _),
    mul_comm (s z),← hu.liftTwo_unit hρ]
  exact hz

theorem testHeight_jet (hs : s ∈ G.domain b) (hy : y ≠ 0)
    (hB : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) :
    (hu.model hp hg hn).jet (G.testHeight s y B) (G.point s y) = G.testJet s y B := by
  have he := Frame.slice_jet hu (G.point s y) (hu.basisAt _)
    (norm_pos_iff.mpr (G.nonzero hs hy))
    (fun _ => (G.test_smooth s y B).contDiffAt) (s := G.testHeight s y B) (fun _ => rfl)
  rw [G.testHeight_scale hs hy,G.radial,G.test_gradient hB,G.test_hessian hB] at he
  exact he

end GraphFamily
end StrictSupport
end KneserPoulsen
