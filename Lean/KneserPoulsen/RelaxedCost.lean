module

public import KneserPoulsen.GreatestRelaxed

/-!
The corrected functional on each relaxed class, and the two local measure statements needed for the reduction.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]


def ProjectionLaw (ε b : ℝ) : Prop :=
  ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ b → ∀ η : ℝ, 0 < η →
    ∀ k ∈ P.relaxedClass ε (a-η), ∀ v ∈ P.relaxedClass ε d, k ≤ v →
      ProjectionData (P.relaxedClass ε a)
        (correctedCost (P.B m) (heightIntegral m) ε) k v

def RecoveryLaw (ε b : ℝ) : Prop :=
  ∀ w ∈ P.relaxedClass ε b, ∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    (∀ ψ : C(Sphere n, ℝ), P.correctedVariation m ε w ψ =
      (∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) ∧
    ((∀ᵐ θ ∂m, (ν.rnDeriv m θ).toReal ≤ (μ.rnDeriv m θ).toReal) → w ∈ P.closedClass ε)

variable (hf : P.RegularFrames) (hl : P.LinearHeights) (h : P.LineVariation m)
    (hd : Dense P.smooth)

include hf hl h

theorem cost_relaxed (hε : 0 ≤ ε) (t : ℝ) :
    ContinuousOn (correctedCost (P.B m) (heightIntegral m) ε) (P.relaxedClass ε t) := by
  obtain ⟨r,_,hr⟩ := P.relaxed_translated hf hε t
  exact ((P.B_translated m hl h r).add
    (continuous_const.mul (heightIntegral m).continuous).continuousOn).mono hr

include hd

theorem variation_relaxed (hε : 0 ≤ ε) (t : ℝ) (k : C(Sphere n, ℝ)) :
    ContinuousOn (fun s => -P.correctedVariation m ε s k) (P.relaxedClass ε t) := by
  obtain ⟨r,_,hr⟩ := P.relaxed_translated hf hε t
  exact (((P.variation_translated m hl h hd r k).sub continuousOn_const).neg).mono hr

theorem derivative_relaxed (hε : 0 ≤ ε) (hs : s ∈ P.relaxedClass ε t) (hw : w ∈ P.smooth) :
    HasDerivAt (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s+a • w))
      (-P.correctedVariation m ε s w) 0 := by
  obtain ⟨_,_,hr⟩ := P.relaxed_translated hf hε t
  exact P.corrected_deriv_smooth m hl h hd (hr hs) hw ε

theorem derivative_lower (hε : 0 ≤ ε) (hs : s ∈ P.relaxedClass ε t) (hw : w ∈ P.smooth) :
    HasDerivAt (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s-a • w))
      (P.correctedVariation m ε s w) 0 := by
  obtain ⟨_,_,hr⟩ := P.relaxed_translated hf hε t
  have hn : -w ∈ P.smooth := by simpa using P.smul_smooth hl hw (-1)
  have he := P.derivative_relaxed m hf hl h hd hε hs hn
  have hneg : P.correctedVariation m ε s (-w) = -P.correctedVariation m ε s w :=
    map_neg (P.correctedLinear m hl h hd (hr hs) ε) w
  simpa only [smul_neg,← sub_eq_add_neg,hneg,neg_neg] using he

theorem line_relaxed (hε : 0 ≤ ε) (hs : s ∈ P.relaxedClass ε t)
    (hw : w ∈ P.relaxedClass ε t) :
    let F := fun a : ℝ => P.correctedVariation m ε ((1-a) • s+a • w) (w-s)
    ContinuousOn F (Icc 0 1) ∧
      correctedCost (P.B m) (heightIntegral m) ε w - correctedCost (P.B m) (heightIntegral m) ε s =
        -(∫ a in Icc (0:ℝ) 1, F a) := by
  obtain ⟨_,_,hr⟩ := P.relaxed_translated hf hε t
  have he := P.corrected_line m hl h hd (ε := ε) (hr hs) (hr hw)
  simpa only [show ∀ a : ℝ, s+a • (w-s) = (1-a) • s+a • w by intro a; module] using he

end SmoothShifts
end KneserPoulsen
