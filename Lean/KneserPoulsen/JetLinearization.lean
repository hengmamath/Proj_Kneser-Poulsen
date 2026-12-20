module

public import KneserPoulsen.FrameVariation

/-!
# Linearization of the unweighted density

The matrix and multiplier are kept among the differentiable parameters.
A partial derivative in the jet variables then varies continuously
even as the frames and the multiplier change.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

def densityWithFrame (q : Matrix (Fin n) (Fin n) ℝ × ℝ × HeightJet n) : ℝ :=
  jetDensity q.1 q.2.1 q.2.2

theorem smooth_densityWithFrame : ContDiff ℝ ∞ (densityWithFrame (n := n)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    smooth_jetDensity contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

def jetLinearization (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (U V : HeightJet n) : ℝ :=
  fderiv ℝ densityWithFrame (B,γ,U) (0,0,V)

theorem continuous_jetLinearization {X : Type*} [TopologicalSpace X]
    {B : X → Matrix (Fin n) (Fin n) ℝ} {w : X → ℝ} {U V : X → HeightJet n}
    (hB : Continuous B) (hw : Continuous w) (hu : Continuous U) (hv : Continuous V) :
    Continuous (fun x => jetLinearization (B x) (w x) (U x) (V x)) :=
  ((smooth_densityWithFrame.continuous_fderiv (by simp)).comp
    (hB.prodMk (hw.prodMk hu))).clm_apply
      (continuous_const.prodMk (continuous_const.prodMk hv))

theorem jetLinearization_deriv (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (U V : HeightJet n) (r : ℝ) :
    HasDerivAt (fun t : ℝ => jetDensity B γ (U + t • V)) (jetLinearization B γ (U+r • V) V) r := by
  let x := (B,γ,U)
  let v := ((0 : Matrix (Fin n) (Fin n) ℝ), (0:ℝ), V)
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const v).const_add x)
  have hd := (smooth_densityWithFrame.differentiable (by simp) (x+r • v)).hasFDerivAt.comp_hasDerivAt r hv
  have he (t : ℝ) : x + t • v = (B,γ,U+t • V) := by
    ext1 <;> simp [x,v]
  simp only [Function.comp_def, he] at hd
  exact hd

namespace SmoothShifts

variable (P : SmoothShifts n) {s k : C(Sphere n, ℝ)}

def linearization (s k : C(Sphere n, ℝ)) (p : Sphere n) : ℝ :=
  jetLinearization (P.frame p) (P.γ p) (P.jet s p) (P.jet k p)

theorem density_deriv (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (p : Sphere n) (r : ℝ) :
    HasDerivAt (fun t : ℝ => jetDensity (P.frame p) (P.γ p) (P.jet (s + t • k) p))
      (P.linearization (s + r • k) k p) r := by
  simp only [linearization, h.jet_line _ hs _ hk]
  exact jetLinearization_deriv _ _ _ _ _

theorem linearization_measurable (m : Measure (Sphere n)) (h : P.LinearHeights)
    (hs : s ∈ P.smooth) (hk : k ∈ P.smooth) :
    AEStronglyMeasurable (P.linearization s k) m := by
  let F := fun t : ℝ => fun p => jetDensity (P.frame p) (P.γ p) (P.jet (s+t • k) p)
  have hc (t : ℝ) : Continuous (F t) := P.continuous_density _ (h.line _ hs _ hk t)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ))
    (f := fun t p => t⁻¹ • (F t p - F 0 p))
    (fun t => ((hc t).sub (hc 0) |>.const_smul t⁻¹).aestronglyMeasurable)
  refine Eventually.of_forall fun p => ?_
  simpa only [F, zero_add, zero_smul, add_zero] using
    (P.density_deriv h hs hk p 0).tendsto_slope_zero_right

end SmoothShifts
end KneserPoulsen
