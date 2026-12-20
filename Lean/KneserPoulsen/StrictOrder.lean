module

public import KneserPoulsen.RigidMixture

/-!
§6.3. Strict order on every closed density level, including zero.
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
variable {f g : ℕ → C(Sphere n, ℝ)}

theorem corrected_integrand (hs : s ∈ P.smooth) (k : C(Sphere n, ℝ)) (ε : ℝ) :
    Integrable (fun x => k x * (P.raw s x - ε)) m ∧
      (∫ x, k x * (P.raw s x - ε) ∂m) = P.oneForm m s k - ε * heightIntegral m k := by
  have hi := P.test_integrable m hs k
  have hk : Integrable k m :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mul_sub]
  refine ⟨hi.sub (hk.mul_const ε), ?_⟩
  rw [integral_sub hi (hk.mul_const ε), integral_mul_const,mul_comm _ ε]
  rfl

include hl h hd

theorem corrected_limit (hε : 0 ≤ ε) (hf : ∀ i, f i ∈ P.smoothClass ε)
    (hs : Tendsto f atTop (𝓝 s)) (k : C(Sphere n, ℝ)) :
    Tendsto (fun i => ∫ x, k x * (P.raw (f i) x - ε) ∂m) atTop
      (𝓝 (P.correctedVariation m ε s k)) := by
  have ht := P.extend_tendsto hl (P.variation_regular_all m hl h hd k)
    (fun i => P.smoothClass_anti hε (hf i)) hs
  exact (ht.sub_const (ε * heightIntegral m k)).congr'
    (Eventually.of_forall fun i => (P.corrected_integrand m (hf i).1 k ε).2.symm)

theorem corrected_nonneg (hε : 0 ≤ ε) (hs : s ∈ P.closedClass ε)
    (k : C(Sphere n, ℝ)) (hk : ∀ x, 0 ≤ k x) :
    0 ≤ P.correctedVariation m ε s k := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  refine ge_of_tendsto (P.corrected_limit m hl h hd hε hf ht k) (Eventually.of_forall fun i =>
    integral_nonneg fun x => mul_nonneg (hk x) (sub_nonneg.mpr ?_))
  exact ((admissibleJets_iff (P.factor x)).mp ((hf i).2 x)).2

variable [m.IsOpenPosMeasure] (hb : P.FirstBound)
include hb

theorem corrected_pos (hε : 0 ≤ ε) (hs : s ∈ P.closedClass ε) (hw : w ∈ P.closedClass ε)
    (hle : s ≤ w) (hne : s ≠ w) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < P.correctedVariation m ε (s+t • (w-s)) (w-s) := by
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp hw
  have hj (i) : f i + t • (g i-f i) ∈ P.smoothClass ε := by
    rw [show f i + t • (g i-f i) = (1-t) • f i + t • g i by module]
    exact P.smoothClass_convex (P.affine_of_linear hl) hε (hf i) (hg i)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hu := P.corrected_limit m hl h hd hε hj (hf'.add ((hg'.sub hf').const_smul t)) (w-s)
  refine positive_limit_integral hne (fun i => (P.corrected_integrand m (hj i).1 (w-s) ε).1)
    (fun i x => mul_nonneg (sub_nonneg.mpr (hle x)) (sub_nonneg.mpr ?_)) hu ?_
  · exact ((admissibleJets_iff (P.factor x)).mp ((hj i).2 x)).2
  · intro x b hb' he
    exact P.rigid_mixture hl hb hε (fun i => hf (b i)) (fun i => hg (b i))
      (hf'.comp hb'.tendsto_atTop) (hg'.comp hb'.tendsto_atTop) ht x he

theorem strict_order (hε : 0 ≤ ε) (hs : s ∈ P.closedClass ε) (hw : w ∈ P.closedClass ε)
    (hle : s ≤ w) (hne : s ≠ w) :
    correctedCost (P.B m) (heightIntegral m) ε w < correctedCost (P.B m) (heightIntegral m) ε s := by
  refine P.corrected_strict m hl h hd (r := 0) ?_ ?_ (fun _ => P.corrected_pos m hl h hd hb
    hε hs hw hle hne)
  · rw [P.translated_zero]
    exact P.closedClass_anti hε hs
  · rw [P.translated_zero]
    exact P.closedClass_anti hε hw

end SmoothShifts
end KneserPoulsen
