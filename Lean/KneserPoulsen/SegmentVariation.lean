module

public import KneserPoulsen.ShiftClasses
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
§5. First variation on the whole segment in a fixed translated class.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


theorem uniform_of_moving_points {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {F : ℕ → X → Y} {f : X → Y}
    (hc : ContinuousOn f K)
    (h : ∀ (a : ℕ → ℕ), Tendsto a atTop atTop → ∀ (x : ℕ → X), (∀ j, x j ∈ K) →
      ∀ y ∈ K, Tendsto x atTop (𝓝 y) → Tendsto (fun j => F (a j) (x j)) atTop (𝓝 (f y))) :
    TendstoUniformlyOn F f atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro r hr
  by_contra hn
  rw [not_eventually,frequently_atTop] at hn
  push Not at hn
  choose a ha x hx hd using hn
  obtain ⟨y,hy,b,hb,ht⟩ := hK.tendsto_subseq hx
  have ha' : Tendsto (a ∘ b) atTop atTop :=
    tendsto_atTop_mono (fun i => ha (b i)) hb.tendsto_atTop
  have hf := h _ ha' _ (fun i => hx (b i)) _ hy ht
  have hg := (hc y hy).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun i => hx (b i))⟩)
  have he := ge_of_tendsto (hg.dist hf) (Eventually.of_forall fun i => hd (b i))
  exact hr.not_ge (by simpa using he)

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]
variable (hl : P.LinearHeights) (h : P.LineVariation m) (hd : Dense P.smooth)
variable {r : ℝ} {x y : ℕ → C(Sphere n, ℝ)}

include hl

theorem segment_shifted (hs : s + r • P.z ∈ P.admissible)
    (hw : w + r • P.z ∈ P.admissible) (ht : t ∈ Icc (0:ℝ) 1) :
    (s + t • (w-s)) + r • P.z ∈ P.admissible := by
  have h₁ := P.segment_admissible (P.affine_of_linear hl) hs hw ht
  rwa [show (s + t • (w-s)) + r • P.z =
    (s + r • P.z) + t • ((w + r • P.z) - (s + r • P.z)) by module]

theorem segment_translated (hs : s ∈ P.translated r) (hw : w ∈ P.translated r)
    (ht : t ∈ Icc (0:ℝ) 1) : s + t • (w-s) ∈ P.translated r := by
  rw [show s + t • (w-s) = (1-t) • s + t • w by module]
  exact P.translated_convex hl r hs hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

include h hd

theorem segment_deriv (hs : s ∈ P.translated r) (hw : w ∈ P.translated r)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun a : ℝ => P.B m (s + a • (w-s))) (-P.variation m (s+t • (w-s)) (w-s)) t := by
  obtain ⟨f,hf,hf'⟩ := P.translated_approx hs
  obtain ⟨g,hg,hg'⟩ := P.translated_approx hw
  let F := fun (i : ℕ) (a : ℝ) => P.smoothCost m (f i + a • (g i - f i))
  let dF := fun (i : ℕ) (a : ℝ) => -P.oneForm m (f i + a • (g i - f i)) (g i - f i)
  let d := fun (a : ℝ) => -P.variation m (s+a • (w-s)) (w-s)
  have hc : ContinuousOn d (Icc 0 1) := by
    have ht' : Continuous (fun a : ℝ => s + a • (w-s)) := by fun_prop
    exact ((P.variation_translated m hl h hd r (w-s)).comp ht'.continuousOn
      (fun _ => P.segment_translated hl hs hw)).neg
  have hdF : TendstoUniformlyOn dF d atTop (Icc 0 1) := by
    apply uniform_of_moving_points isCompact_Icc hc
    intro a ha u hu v _ hv
    have hf₁ := hf'.comp ha
    have hg₁ := hg'.comp ha
    exact (P.variation_limit m hl h hd
      ⟨r,fun i => P.segment_shifted hl (hf (a i)) (hg (a i)) (hu i)⟩
      (hf₁.add (hv.smul (hg₁.sub hf₁))) (hg₁.sub hf₁)).neg
  refine hasDerivAt_of_tendstoUniformlyOn (f := F) isOpen_Ioo
    (hdF.mono Ioo_subset_Icc_self) (Eventually.of_forall fun i a _ => ?_) (fun a ha => ?_) ht
  · have hs' := P.smooth_of_shift hl (hf i)
    exact h _ hs' _ (P.sub_smooth hl (P.smooth_of_shift hl (hg i)) hs') a
  · exact P.extend_limit hl (P.cost_regular m hl h) _ _
      ⟨r, fun i => P.segment_shifted hl (hf i) (hg i) (Ioo_subset_Icc_self ha)⟩
      (hf'.add ((tendsto_const_nhds (x := a)).smul (hg'.sub hf')))

end SmoothShifts
end KneserPoulsen
