module

public import KneserPoulsen.SegmentVariation

/-!
§§5–6. The integral and pointwise forms of the corrected first variation.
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
variable {r : ℝ} {x y : ℕ → C(Sphere n, ℝ)}

def correctedVariation (ε : ℝ) (s k : C(Sphere n, ℝ)) := P.variation m s k - ε * heightIntegral m k

include hl h hd

theorem corrected_deriv (hs : s ∈ P.translated r) (hw : w ∈ P.translated r)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s+a • (w-s)))
      (-P.correctedVariation m ε (s+t • (w-s)) (w-s)) t := by
  have hJ := ((hasDerivAt_id' t).mul_const (heightIntegral m (w-s))).const_add
    (heightIntegral m s)
  have hJ' : HasDerivAt (fun a : ℝ => heightIntegral m (s + a • (w-s)))
      (heightIntegral m (w-s)) t := by
    simpa only [map_add, map_smul, smul_eq_mul,one_mul] using hJ
  rw [correctedVariation,neg_sub,sub_eq_neg_add (ε * _)]
  exact
    (P.segment_deriv m hl h hd hs hw ht).add (hJ'.const_mul ε)

omit hd in
theorem corrected_continuous (hs : s ∈ P.translated r) (hw : w ∈ P.translated r) :
    ContinuousOn (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s+a • (w-s)))
      (Icc 0 1) := by
  have hc : Continuous (fun a : ℝ => s+a • (w-s)) := by fun_prop
  exact ((P.B_translated m hl h r).add
    (continuous_const.mul (heightIntegral m).continuous).continuousOn).comp
      hc.continuousOn (fun _ => P.segment_translated hl hs hw)

theorem corrected_line (hs : s ∈ P.translated r) (hw : w ∈ P.translated r) :
    let F := fun a : ℝ => P.correctedVariation m ε (s+a • (w-s)) (w-s)
    ContinuousOn F (Icc 0 1) ∧
      correctedCost (P.B m) (heightIntegral m) ε w - correctedCost (P.B m) (heightIntegral m) ε s =
        -(∫ a in Icc (0:ℝ) 1, F a) := by
  intro F
  have hc : Continuous (fun a : ℝ => s+a • (w-s)) := by fun_prop
  have hF : ContinuousOn F (Icc 0 1) :=
    ((P.variation_translated m hl h hd r (w-s)).comp
      hc.continuousOn (fun _ => P.segment_translated hl hs hw)).sub continuousOn_const
  refine ⟨hF,?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (P.corrected_continuous m hl h (ε := ε) hs hw)
    (fun _ ht => P.corrected_deriv m hl h hd hs hw ht)
    (hF.neg.intervalIntegrable_of_Icc zero_le_one)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_neg]
  simpa only [one_smul,zero_smul,add_zero,add_sub_cancel] using he.symm

theorem corrected_strict (hs : s ∈ P.translated r) (hw : w ∈ P.translated r)
    (hpos : ∀ a ∈ Ioo (0:ℝ) 1, 0 < P.correctedVariation m ε (s+a • (w-s)) (w-s)) :
    correctedCost (P.B m) (heightIntegral m) ε w < correctedCost (P.B m) (heightIntegral m) ε s := by
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (P.corrected_continuous m hl h (ε := ε) hs hw)
    (fun _ ht => P.corrected_deriv m hl h hd hs hw ht)
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,sub_zero,div_one] at he
  exact sub_neg.mp (he.symm.trans_lt (neg_neg_of_pos (hpos a ha)))

end SmoothShifts
end KneserPoulsen
