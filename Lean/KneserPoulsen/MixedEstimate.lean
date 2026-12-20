module

public import KneserPoulsen.AdmissibleScale

/-!
Bounds for the mixed pairing and for its approximation by integrated difference quotients.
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

include hl

theorem mixed_test_integrable (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    Integrable (fun x => k x * P.linearization s w x) m := by
  simpa only [zero_smul,add_zero] using (P.oneForm_deriv m hl hs hw k 0).1

theorem mixed_quotient {b M : ℝ} (hb : 0 < b) (hb' : ∀ x, b ≤ P.z x)
    (hs : s ∈ P.smooth) (hu : u ∈ P.smooth) (hw : w ∈ P.smooth)
    (he : ∀ x, |(P.raw (u+t • w) x - P.raw u x)/t - P.linearization u w x| ≤ M * P.raw s x)
    (k : C(Sphere n, ℝ)) :
    |(P.oneForm m (u+t • w) k - P.oneForm m u k)/t - P.mixed m u w k| ≤
      M / b * ‖k‖ * P.smoothMass m s := by
  have h := P.test_bound m hb hb' hs he k
  simp only [mul_sub,← mul_div_assoc] at h
  have ht := P.test_integrable m (hl.line _ hu _ hw t) k
  have hi := P.test_integrable m hu k
  rw [integral_sub (show Integrable (fun x => (k x * P.raw (u+t • w) x - k x * P.raw u x)/t) m
    from (ht.sub hi).div_const _) (P.mixed_test_integrable m hl hu hw k),
    integral_div,integral_sub ht hi] at h
  exact h

omit [IsFiniteMeasure m] in
theorem common_jet_bound (hu : u ∈ P.smooth) (hw : w ∈ P.smooth) :
    ∃ K : ℝ, 0 ≤ K ∧ P.jetBound u K ∧ P.jetBound w K := by
  obtain ⟨K,hK,hK'⟩ := P.jetBound_exists hl hu
  obtain ⟨L,_,hL'⟩ := P.jetBound_exists hl hw
  exact ⟨max K L,hK.trans (le_max_left _ _),fun x => (hK' x).trans (le_max_left _ _),
    fun x => (hL' x).trans (le_max_right _ _)⟩

include h hb

theorem mixed_bound (a R : ℝ) (hu : u ∈ P.smooth) (hw : w ∈ P.smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ P.admissible, ‖f‖ ≤ R → ∀ k : C(Sphere n, ℝ),
      |P.mixed m (f+u) (a • (f+u)+w) k| ≤ C * ‖k‖ := by
  obtain ⟨b,hb₀,hb'⟩ := P.z_floor
  obtain ⟨K,hK,h₁,h₂⟩ := P.common_jet_bound hl hu hw
  obtain ⟨M,hM,hM'⟩ := P.forward_mass_bound m h hl R
  obtain ⟨C,hC,hC'⟩ := DensitySamples.derivative_bound P.dimension R K P.lengthBound a
  refine ⟨C/b*M,by positivity,?_⟩
  intro f hf hf' k
  let r := DensitySamples.shift n R K P.lengthBound
  have hr : 0 < r := DensitySamples.shift_pos n ((norm_nonneg _).trans hf') hK (norm_nonneg _)
  have hs := P.add_smooth hl hf.1 hu
  have he (x) : |P.linearization (f+u) (a • (f+u)+w) x| ≤ C * P.raw (f+r • P.z) x := by
    unfold linearization raw
    rw [P.shift_jet _ hf.1 _ hr.le,P.add_jet hl (P.smul_smooth hl hs a) hw,P.smul_jet hl hs,
      P.add_jet hl hf.1 hu]
    exact hC' (P.factor x) (hf.2 x) ((hb.bound _ hf x).trans hf') (P.ambient x)
      (P.length_le x) (h₁ x) (h₂ x)
  refine (P.test_bound m hb₀ hb' (P.shift hf hr.le).1 he k).trans ?_
  exact (mul_le_mul_of_nonneg_left (hM' f hf hf' r hr.le) (by positivity)).trans_eq (by ring)

theorem mixed_uniform_limit (a R : ℝ) (hu : u ∈ P.smooth) (hw : w ∈ P.smooth)
    (k : C(Sphere n, ℝ)) :
    TendstoUniformlyOn (fun t : ℝ => fun f =>
      (P.oneForm m (f+u+t • (a • (f+u)+w)) k - P.oneForm m (f+u) k)/t)
      (fun f => P.mixed m (f+u) (a • (f+u)+w) k) (𝓝[≠] 0) (P.ballClass R) := by
  obtain ⟨b,hb₀,hb'⟩ := P.z_floor
  obtain ⟨K,hK,h₁,h₂⟩ := P.common_jet_bound hl hu hw
  obtain ⟨M,hM,hM'⟩ := P.forward_mass_bound m h hl R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  let ε := δ / (‖k‖ * M/b + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ' : ε / b * ‖k‖ * M < δ := by
    have he : ε * (‖k‖ * M/b + 1) = δ := div_mul_cancel₀ _ (by positivity)
    rw [show ε / b * ‖k‖ * M = ε * (‖k‖ * M/b + 1) - ε by ring,he]
    exact sub_lt_self _ hε
  filter_upwards [DensitySamples.slope_bound P.dimension R K P.lengthBound a hε] with t ht f hf
  obtain ⟨hf,hf'⟩ := P.ballClass_iff.mp hf
  let r := DensitySamples.shift n R K P.lengthBound
  have hr : 0 < r := DensitySamples.shift_pos n ((norm_nonneg _).trans hf') hK (norm_nonneg _)
  have hs := P.add_smooth hl hf.1 hu
  have hg := P.add_smooth hl (P.smul_smooth hl hs a) hw
  rw [Real.dist_eq,abs_sub_comm]
  refine (P.mixed_quotient m hl hb₀ hb' (P.shift hf hr.le).1 hs hg
    (M := ε) ?_ k).trans_lt ((mul_le_mul_of_nonneg_left
      (hM' f hf hf' r hr.le) (by positivity)).trans_lt hδ')
  intro x
  unfold linearization raw
  rw [P.shift_jet _ hf.1 _ hr.le,hl.jet_line _ hs _ hg,
    P.add_jet hl (P.smul_smooth hl hs a) hw,P.smul_jet hl hs,P.add_jet hl hf.1 hu]
  exact ht (P.factor x) (hf.2 x) ((hb.bound _ hf x).trans hf') (P.ambient x)
    (P.length_le x) (h₁ x) (h₂ x)

end SmoothShifts
end KneserPoulsen
