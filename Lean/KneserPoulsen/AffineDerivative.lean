module

public import KneserPoulsen.MixedLinearity

/-!
The corrected cost along a rescaling plus a fixed smooth displacement.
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
include hl

omit [IsFiniteMeasure m] in
theorem affine_endpoints (hs : s ∈ P.translated r) (a : ℝ) (hw : w ∈ P.smooth) :
    ∃ c t : ℝ, 0 < c ∧ s ∈ P.translated t ∧ s-c • (a • s+w) ∈ P.translated t ∧
      s+c • (a • s+w) ∈ P.translated t := by
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < 1+c*a :=
    mem_nhdsWithin_of_mem_nhds ((show Continuous (fun c : ℝ => 1+c*a) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < 1+(-c)*a :=
    mem_nhdsWithin_of_mem_nhds ((show Continuous (fun c : ℝ => 1+(-c)*a) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  obtain ⟨c,hc,hc',hc''⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and (hp.and hn)).exists
  obtain ⟨t,h₁⟩ := P.translated_line hl hs hw hc'.le
  obtain ⟨b,h₂⟩ := P.translated_line hl hs hw hc''.le
  rw [neg_smul,← sub_eq_add_neg] at h₂
  exact ⟨c,max r (max b t),hc,P.translated_mono (le_max_left _ _) hs,
    P.translated_mono ((le_max_left _ _).trans (le_max_right _ _)) h₂,
    P.translated_mono ((le_max_right _ _).trans (le_max_right _ _)) h₁⟩

omit [IsFiniteMeasure m] in
theorem affine_near (hs : s ∈ P.translated r) (a : ℝ) (hw : w ∈ P.smooth) :
    ∃ b : ℝ, ∀ᶠ t : ℝ in 𝓝 0, s+t • (a • s+w) ∈ P.translated b := by
  obtain ⟨c,b,hc,_,h₁,h₂⟩ := P.affine_endpoints hl hs a hw
  refine ⟨b,?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hc) hc] with t ht
  let d := (t+c)/(2*c)
  have hd : d ∈ Icc (0:ℝ) 1 := by
    unfold d
    exact ⟨div_nonneg (by linarith [ht.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
  have he := P.segment_translated hl h₁ h₂ hd
  rw [show s-c • (a • s+w)+d • (s+c • (a • s+w)-(s-c • (a • s+w))) =
    s+t • (a • s+w) from by
      have hq : d*(2*c) = t+c := div_mul_cancel₀ _ (by positivity)
      calc
        _ = s+(d*(2*c)-c) • (a • s+w) := by module
        _ = _ := by rw [hq,add_sub_cancel_right]] at he
  exact he

include h hd

theorem corrected_deriv_affine (hs : s ∈ P.translated r) (a : ℝ) (hw : w ∈ P.smooth) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => -correctedCost (P.B m) (heightIntegral m) ε (s+t • (a • s+w)))
      (P.correctedVariation m ε s (a • s+w)) 0 := by
  obtain ⟨c,b,hc,hs',h₁,h₂⟩ := P.affine_endpoints hl hs a hw
  have he := (P.corrected_deriv_center m hl h hd hs' h₁ h₂ ε).neg
  have ha : P.correctedVariation m ε s (c • (a • s+w)) =
      c * P.correctedVariation m ε s (a • s+w) :=
    map_smul (P.correctedLinear m hl h hd hs ε) c _
  rw [neg_neg,ha] at he
  have ht : HasDerivAt (fun t : ℝ => t/c) (1/c) 0 := (hasDerivAt_id' (0:ℝ)).div_const _
  have hd' : HasDerivAt (fun t : ℝ =>
      -correctedCost (P.B m) (heightIntegral m) ε (s+t • (c • (a • s+w))))
      (c * P.correctedVariation m ε s (a • s+w)) (0/c) := by rwa [zero_div]
  have hh := hd'.comp (h := fun t => t/c) 0 ht
  simp only [Function.comp_def,smul_smul,div_mul_cancel₀ _ hc.ne'] at hh
  rwa [show c * P.correctedVariation m ε s (a • s+w) * (1/c) =
    P.correctedVariation m ε s (a • s+w) by field_simp] at hh

end SmoothShifts
end KneserPoulsen
