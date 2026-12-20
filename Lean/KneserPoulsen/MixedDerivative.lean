module

public import KneserPoulsen.AffineShifts

/-!
Derivative of the extended first variation for perturbations including scaling of a nonsmooth height.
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

theorem variation_deriv (hs : s ∈ P.translated r) (a : ℝ) (hw : w ∈ P.smooth)
    (k : C(Sphere n, ℝ)) :
    HasDerivAt (fun t : ℝ => P.variation m (s + t • (a • s+w)) k)
      (P.mixedVariation m s a w k) 0 := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show s + r • P.z ∈ closure P.admissible from hs)
  obtain ⟨R,hR⟩ := ht.norm.bddAbove_range
  let x := fun i => f i + (-r) • P.z
  have hx : P.afterShift x := ⟨r,fun i => by simpa [x] using hf i⟩
  have htx : Tendsto x atTop (𝓝 s) := by
    simpa [x] using ht.add_const ((-r) • P.z)
  have hc := P.mixed_limit m hl h hd hb a hw hx htx (tendsto_const_nhds (x := k))
  have hv := P.variation_limit m hl h hd hx htx (tendsto_const_nhds (x := k))
  have hq := P.mixed_uniform_limit m hl h hb a R (P.smul_smooth hl P.z_smooth (-r)) hw k
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,← div_eq_inv_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < 1+t*a :=
    mem_nhdsWithin_of_mem_nhds ((show Continuous (fun t : ℝ => 1+t*a) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  filter_upwards [hp,Metric.tendstoUniformlyOn_iff.mp hq (ε/2) (by positivity)] with t ht he
  have hu := P.variation_limit m hl h hd (P.afterShift_line hl hx hw ht.le)
    (htx.add (((htx.const_smul a).add_const w).const_smul t)) (tendsto_const_nhds (x := k))
  rw [dist_comm]
  refine lt_of_le_of_lt (le_of_tendsto (hc.dist ((hu.sub hv).div_const t)) ?_) (half_lt_self hε)
  exact Eventually.of_forall fun i =>
    (he _ (P.ballClass_iff.mpr ⟨hf i,hR (mem_range_self i)⟩)).le

end SmoothShifts
end KneserPoulsen
