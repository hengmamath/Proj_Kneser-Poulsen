module

public import KneserPoulsen.GraphPath
public import KneserPoulsen.ProxScaling

/-!
The only other graph parameters over a regular direction lie on the same positive ray.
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

theorem homogeneous (hs : s ∈ G.domain b) : DegreeOne (G.P s) :=
  (G.proximal hs).homogeneous (fun _ hρ => hu.liftTwo_scale hρ s)

theorem ray (hs : s ∈ G.domain b) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : HasFDerivAt (G.P s) A y) (hd : A.det ≠ 0) (he : G.point s y = G.point s z) :
    ∃ ρ : ℝ, 0 < ρ ∧ z = ρ • y := by
  have h₁ := norm_pos_iff.mpr (G.nonzero hs hy)
  have h₂ := norm_pos_iff.mpr (G.nonzero hs hz)
  let ρ := ‖G.P s y‖ / ‖G.P s z‖
  have hρ : 0 < ρ := div_pos h₁ h₂
  have hp' : G.P s (ρ • z) = G.P s y := by
    rw [G.homogeneous hs ρ hρ]
    calc
      _ = ρ • (‖G.P s z‖ • (G.point s z).val) := by rw [G.radial]
      _ = _ := by rw [smul_smul,show ρ * ‖G.P s z‖ = ‖G.P s y‖ from
        div_mul_cancel₀ _ h₂.ne',← he,G.radial]
  have hsurj : Function.Surjective A := (A.toLinearMap.equivOfDetNeZero hd).surjective
  have hz' := (G.proximal hs).unique_of_surjective ha hsurj hp'
  exact ⟨ρ⁻¹,inv_pos.mpr hρ,by rw [← hz',inv_smul_smul₀ hρ.ne']⟩

theorem slope_ray (hs : s ∈ G.domain b) {ρ : ℝ} (hρ : 0 < ρ) (y : Space (n+1)) :
    G.slope s (ρ • y) = G.slope s y := by
  rw [slope,slope,G.homogeneous hs ρ hρ,norm_smul,Real.norm_of_nonneg hρ.le,
    ← smul_sub,smul_comm G.δ⁻¹ ρ,mul_inv_rev,mul_smul,inv_smul_smul₀ hρ.ne']

theorem fiber_sign (hs : s ∈ G.domain b) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : DifferentiableAt ℝ (G.P s) y) (hd : (fderiv ℝ (G.P s) y).det ≠ 0)
    (hz' : DifferentiableAt ℝ (G.P s) z) (hneg : G.density t s y < 0)
    (he : G.point s y = G.point s z) : G.density t s z ≤ 0 := by
  obtain ⟨ρ,hρ,rfl⟩ := G.ray hs hy hz ha.hasFDerivAt hd he
  have he' : G.value s (ρ • y) t (fderiv ℝ (G.P s) (ρ • y)) =
      G.value s y t (fderiv ℝ (G.P s) y) := by
    rw [value,value,← he,G.slope_ray hs hρ,(G.homogeneous hs).differential hρ ha hz']
  rw [density,integrand,he']
  rw [density,integrand] at hneg
  exact mul_nonpos_of_nonneg_of_nonpos (G.factor_nonneg _ _)
    (le_of_not_gt fun hv => hneg.not_ge (mul_nonneg (G.factor_nonneg _ _) hv.le))

end GraphFamily
end StrictSupport
end KneserPoulsen
