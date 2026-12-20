module

public import KneserPoulsen.WeightedMeasures

/-!
Representation of the mixed derivative as a signed measure with an explicit nonnegative remainder.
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

variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)
variable (hb : P.FirstBound) {u k : C(Sphere n, ℝ)}

variable {r : ℝ}

include hl h hd hb

theorem mixed_test_linear (hs : s ∈ P.translated r) (hw : w ∈ P.smooth) :
    ∃ L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ, ∀ k, L k = P.mixedVariation m s 0 w k := by
  obtain ⟨f,hf,ht⟩ := P.translated_approx hs
  have he (k : C(Sphere n, ℝ)) :
      Tendsto (fun i => P.mixed m (f i) w k) atTop (𝓝 (P.mixedVariation m s 0 w k)) := by
    simpa only [zero_smul,zero_add] using P.mixed_limit m hl h hd hb 0 hw
      ⟨r,hf⟩ ht (tendsto_const_nhds (x := k))
  have hi (i : ℕ) := P.mixed_test_integrable m hl (P.smooth_of_shift hl (hf i)) hw
  let L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := P.mixedVariation m s 0 w
      map_add' := fun k l => by
        refine tendsto_nhds_unique (he (k+l)) (((he k).add (he l)).congr'
          (Eventually.of_forall fun i => ?_))
        simp only [mixed,_root_.add_apply,add_mul,integral_add (hi i k) (hi i l)]
      map_smul' := fun a k => by
        refine tendsto_nhds_unique (he (a • k)) (((he k).const_mul a).congr'
          (Eventually.of_forall fun i => ?_))
        simp only [mixed,_root_.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul] }
  exact ⟨L,fun _ => rfl⟩

end SmoothShifts

open MeasureTheory

theorem measure_remainder {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ) (d : C(Sphere n, ℝ)) (a b : ℝ)
    (h : ∀ k : C(Sphere n, ℝ), (∀ x, 0 ≤ k x) →
      a * (∫ x, k x * d x ∂μ) - b * (∫ x, k x * d x ∂ν) ≤ L k) :
    ∃ τ : Measure (Sphere n), IsFiniteMeasure τ ∧ ∀ k : C(Sphere n, ℝ),
      L k = a * (∫ x, k x * d x ∂μ) - b * (∫ x, k x * d x ∂ν) + ∫ x, k x ∂τ := by
  let M := (heightIntegral μ).toLinearMap.comp (LinearMap.mulRight ℝ d)
  let N := (heightIntegral ν).toLinearMap.comp (LinearMap.mulRight ℝ d)
  let H := L - (a • M - b • N)
  have hh (k) : H k = L k - (a * (∫ x, k x * d x ∂μ) - b * (∫ x, k x * d x ∂ν)) := rfl
  obtain ⟨τ,hτ,ht⟩ := measure_of_positive_linear H
    (fun k hk => by rw [hh]; exact sub_nonneg.mpr (h k hk))
  exact ⟨τ,hτ,fun k => sub_eq_iff_eq_add'.mp ((hh k).symm.trans (ht k))⟩

end KneserPoulsen
