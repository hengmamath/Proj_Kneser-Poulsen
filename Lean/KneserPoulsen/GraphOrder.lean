module

public import KneserPoulsen.CommonRollback
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
The two comparisons on the graph pass to the closed class by testing every measurable set.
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

theorem ae_derivative (hs : s ∈ G.domain b) :
    ∀ᵐ y ∂base n, y ≠ 0 ∧ DifferentiableAt ℝ (G.P s) y := by
  have hd : ∀ᵐ y ∂(volume : Measure (Space (n+1))), DifferentiableAt ℝ (G.P s) y :=
    (G.lipschitz hs).ae_differentiableAt
  filter_upwards [ae_shell n,ae_restrict_of_ae hd] with y hy hy'
  exact ⟨Annulus.ne_zero hy,hy'⟩

theorem ae_smooth (hs : s ∈ G.smooth b) :
    let M := hu.model hp hg hn
    ∀ᵐ y ∂base n, ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ,
      G.density t s y = c * (jetDensity (M.frame (G.point s y)) (M.γ (G.point s y))
        (relaxJet (M.jet s (G.point s y)) t) - ε) := by
  dsimp only
  filter_upwards [G.ae_derivative (subset_closure hs)] with y hy
  have hd := hy.2.hasFDerivAt
  refine ⟨G.factor s y * (fderiv ℝ (G.P s) y).det,
    mul_nonneg (G.factor_nonneg _ _) ((G.two hs).jacobian_pos G.pos G.small hy.1 hd).le,?_⟩
  intro t
  rw [density,integrand,G.value_smooth hs hy.1 hd,mul_assoc]

theorem nonnegative (ht : t ≤ b) (hs : s ∈ G.domain t) :
    0 ≤ᵐ[base n] G.density t s := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (G.integrable_density (G.monotone ht hs) _)
    (fun U hU _ => ?_)
  refine le_on_closure (s := G.smooth t) ?_ (continuousOn_const (c := (0:ℝ)))
    ((G.continuous_set t hU).mono (G.monotone ht)) hs
  intro w hw
  apply integral_nonneg_of_ae
  apply ae_restrict_of_ae
  filter_upwards [G.ae_smooth (G.smooth_mono ht hw)] with y hy
  obtain ⟨c,hc,he⟩ := hy
  rw [he]
  exact mul_nonneg hc (sub_nonneg.mpr
    ((admissibleJets_iff ((hu.model hp hg hn).factor _)).mp (hw.1.2 _)).2)

theorem order {a : ℝ} (ht : t ≤ b) (hs : s ∈ G.domain t)
    (h : ∀ w ∈ (hu.model hp hg hn).relaxedSmooth ε t, ∀ x : Sphere n,
      let M := hu.model hp hg hn
      jetDensity (M.frame x) (M.γ x) (relaxJet (M.jet w x) a) ≤
        jetDensity (M.frame x) (M.γ x) (relaxJet (M.jet w x) d)) :
    G.density a s ≤ᵐ[base n] G.density d s := by
  have hb := G.monotone ht hs
  refine ae_le_of_forall_setIntegral_le (G.integrable_density hb _) (G.integrable_density hb _)
    (fun U hU _ => ?_)
  refine le_on_closure (s := G.smooth t) ?_ ((G.continuous_set a hU).mono (G.monotone ht))
    ((G.continuous_set d hU).mono (G.monotone ht)) hs
  intro w hw
  have hm := G.smooth_mono ht hw
  have hi (r) := (G.integrable_density (subset_closure hm) r).integrableOn (s := U)
  refine integral_mono_ae (hi a) (hi d) (ae_restrict_of_ae ?_)
  filter_upwards [G.ae_smooth hm] with y hy
  obtain ⟨c,hc,he⟩ := hy
  rw [he,he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h _ hw.1 _) le_rfl) hc

theorem dominates (hr : (hu.model hp hg hn).Rollback b)
    (ht : t ∈ Icc (0:ℝ) b) (hs : s ∈ G.domain t) :
    G.density 0 s ≤ᵐ[base n] G.density t s :=
  G.order ht.2 hs (fun _ hw x => (hu.model hp hg hn).density_comparison
    (hu.regular_frames hp hg hn) hr G.floor ht (hw.2 x))

theorem higher (ht : t ≤ b) (hs : s ∈ G.domain t) (hd : t ≤ d) :
    G.density t s ≤ᵐ[base n] G.density d s :=
  G.order ht hs (fun _ hw x => density_after_shift hn ((hu.regular_frames hp hg hn).unit x)
    ((hu.model hp hg hn).factor x) G.floor (hw.2 x) hd)

end GraphFamily
end StrictSupport
end KneserPoulsen
