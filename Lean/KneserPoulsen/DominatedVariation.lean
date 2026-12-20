module

public import KneserPoulsen.ProjectionReduction

/-!
The variation on an entire translated class is dominated on nonnegative tests by one positive forward variation.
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

variable {r : ℝ}

include hl

theorem forward_dominates (hw : w ∈ P.smooth) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ f ∈ P.admissible,
      ∀ k : C(Sphere n, ℝ), (∀ x, 0 ≤ k x) →
        P.oneForm m (f+w) k ≤ C * P.oneForm m (f+t • P.z) k := by
  obtain ⟨K,hK,hw'⟩ := P.jetBound_exists hl hw
  obtain ⟨t,C,ht,hC,h⟩ := jetDensity_domination P.dimension hK
    (show 0 ≤ P.lengthBound from norm_nonneg _)
  refine ⟨t,C,ht,hC,?_⟩
  intro f hf k hk
  change (∫ x, k x * P.raw (f+w) x ∂m) ≤ C * ∫ x, k x * P.raw (f+t • P.z) x ∂m
  rw [← integral_const_mul]
  refine integral_mono (P.test_integrable m (P.add_smooth hl hf.1 hw) k)
    ((P.test_integrable m (P.shift hf ht.le).1 k).const_mul _) (fun x => ?_)
  rw [mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hk x)
  rw [raw,raw,P.add_jet hl hf.1 hw,P.shift_jet _ hf.1 _ ht.le]
  exact (h _ _ _ _ _ _ 0 (P.factor x) (hf.2 x) (P.ambient x)
    (P.length_le x) (hw' x) (hw' x) (by simp)).1

include h hd

theorem variation_le_shift (r : ℝ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ s ∈ P.translated r,
      ∀ k : C(Sphere n, ℝ), (∀ x, 0 ≤ k x) →
        P.variation m s k ≤ C * P.variation m (s+r • P.z+t • P.z) k := by
  obtain ⟨t,C,ht,hC,he⟩ := P.forward_dominates m hl (P.smul_smooth hl P.z_smooth (-r))
  refine ⟨t,C,ht,hC,?_⟩
  intro s hs k hk
  obtain ⟨f,hf,hf'⟩ := P.translated_approx hs
  let g := fun i => f i + r • P.z + t • P.z
  have hg : P.afterShift g := ⟨0,fun i => by simpa [g] using P.shift (hf i) ht.le⟩
  have hg' : Tendsto g atTop (𝓝 (s+r • P.z+t • P.z)) :=
    (hf'.add_const _).add_const _
  refine le_of_tendsto_of_tendsto'
    (P.variation_limit m hl h hd ⟨r,hf⟩ hf' tendsto_const_nhds)
    ((P.variation_limit m hl h hd hg hg' tendsto_const_nhds).const_mul C) (fun i => ?_)
  simpa [g] using he _ (hf i) k hk

theorem dominating_linear (hε : 0 ≤ ε) (hs : s ∈ P.translated r) :
    ∃ L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ, ∀ k : C(Sphere n, ℝ), (∀ x, 0 ≤ k x) →
      0 ≤ L k ∧ P.correctedVariation m ε s k ≤ L k := by
  obtain ⟨t,C,ht,hC,he⟩ := P.variation_le_shift m hl h hd r
  have hs' := P.shift_closure (show s+r • P.z ∈ closure P.admissible from hs) ht.le
  have hr : s+r • P.z+t • P.z ∈ P.translated 0 := by rw [P.translated_zero]; exact hs'
  refine ⟨C • P.correctedLinear m hl h hd hr 0,fun k hk => ?_⟩
  change 0 ≤ C * P.correctedVariation m 0 _ k ∧ P.correctedVariation m ε s k ≤
    C * P.correctedVariation m 0 _ k
  refine ⟨mul_nonneg hC.le (P.corrected_nonneg m hl h hd le_rfl hs' _ hk),?_⟩
  rw [correctedVariation,correctedVariation,zero_mul,sub_zero]
  exact (sub_le_self _ (mul_nonneg hε (integral_nonneg hk))).trans (he _ hs k hk)

end SmoothShifts
end KneserPoulsen
