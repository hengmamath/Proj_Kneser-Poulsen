module

public import KneserPoulsen.HeightResidual

/-!
§§5.3 and 8.3. Two-sided derivatives in smooth directions on translated classes.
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

variable {r : ℝ} {k : C(Sphere n, ℝ)}

include hl

theorem translated_smooth_add (hs : s ∈ P.translated r) (hk : k ∈ P.smooth) :
    ∃ t, s+k ∈ P.translated t := by
  obtain ⟨t,_,he⟩ := P.restore hl hk
  obtain ⟨f,hf,ht⟩ := P.translated_approx hs
  refine ⟨r+t, mem_closure_of_tendsto ((ht.add_const k).add_const ((r+t) • P.z))
    (Eventually.of_forall fun i => ?_)⟩
  rw [show f i + k + (r+t) • P.z = (f i + r • P.z) + k + t • P.z by module]
  exact P.strictClass_subset _ (he _ (hf i))

theorem translated_endpoints (hs : s ∈ P.translated r) (hk : k ∈ P.smooth) :
    ∃ t, s-k ∈ P.translated t ∧ s+k ∈ P.translated t := by
  have hn : -k ∈ P.smooth := by simpa using P.smul_smooth hl hk (-1)
  obtain ⟨a,ha⟩ := P.translated_smooth_add hl hs hn
  obtain ⟨b,hb⟩ := P.translated_smooth_add hl hs hk
  exact ⟨max a b,P.translated_mono (le_max_left _ _) (show s-k ∈ P.translated a from ha),
    P.translated_mono (le_max_right _ _) hb⟩

include h hd

theorem corrected_deriv_center (hs : s ∈ P.translated r)
    (h₁ : s-k ∈ P.translated r) (h₂ : s+k ∈ P.translated r) (ε : ℝ) :
    HasDerivAt (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s+a • k))
      (-P.correctedVariation m ε s k) 0 := by
  have ht : HasDerivAt (fun a : ℝ => (a+1)/2) (1/2) 0 :=
    ((hasDerivAt_id' (0:ℝ)).add_const 1).div_const 2
  have he := (P.corrected_deriv m hl h hd (ε := ε) h₁ h₂
    (t := ((0:ℝ)+1)/2) (by constructor <;> norm_num)).comp 0 ht
  have hE (a : ℝ) : (s-k) + ((a+1)/2) • ((s+k)-(s-k)) = s + a • k := by module
  have hS : P.correctedVariation m ε s (s+k-(s-k)) = 2 * P.correctedVariation m ε s k := by
    rw [show s+k-(s-k) = (2:ℝ) • k by module]
    exact map_smul (P.correctedLinear m hl h hd hs ε) (2:ℝ) k
  simp only [Function.comp_def,hE,zero_smul,add_zero,hS] at he
  rwa [show -(2 * P.correctedVariation m ε s k) * (1 / 2) =
    -P.correctedVariation m ε s k by ring] at he

theorem corrected_deriv_smooth (hs : s ∈ P.translated r) (hk : k ∈ P.smooth) (ε : ℝ) :
    HasDerivAt (fun a : ℝ => correctedCost (P.B m) (heightIntegral m) ε (s+a • k))
      (-P.correctedVariation m ε s k) 0 := by
  obtain ⟨t,h₁,h₂⟩ := P.translated_endpoints hl hs hk
  have he := P.translated_mono (le_max_left r t) hs
  exact P.corrected_deriv_center m hl h hd he (P.translated_mono (le_max_right r t) h₁)
    (P.translated_mono (le_max_right r t) h₂) ε

end SmoothShifts
end KneserPoulsen
