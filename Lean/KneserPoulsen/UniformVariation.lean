module

public import KneserPoulsen.WeightedVariation

/-!
§5. Uniform first and second difference bounds before taking the closure.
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

theorem uniform_oneForm (hl : P.LinearHeights) (h : P.LineVariation m) (R : ℝ)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ P.admissible, ‖s‖ ≤ R →
      ∀ u ∈ P.smooth, P.jetBound u K → ∀ w ∈ P.smooth, P.jetBound w K →
      ∀ t : ℝ, |t| ≤ 1 → ∀ k : C(Sphere n, ℝ),
        |P.oneForm m (s+u) k| ≤ C * ‖k‖ ∧
        |P.oneForm m (s+u+t • w) k - P.oneForm m (s+u) k| ≤ C * ‖k‖ * |t| := by
  obtain ⟨b,hb,hb'⟩ := P.z_floor
  obtain ⟨M,hM,hM'⟩ := P.forward_mass_bound m h hl R
  obtain ⟨r,C,hr,hC,hD⟩ := jetDensity_domination P.dimension hK
    (show 0 ≤ P.lengthBound from norm_nonneg _)
  refine ⟨C/b*M, by positivity, ?_⟩
  intro f hf hf' u hu hu' w hw hw' t ht k
  have hs := P.add_smooth hl hf.1 hu
  have he := P.shift hf hr.le
  have hm := hM' f hf hf' r hr.le
  have hd (x) : |P.raw (f+u) x| ≤ C * P.raw (f+r • P.z) x ∧
      |P.raw (f+u+t • w) x - P.raw (f+u) x| ≤ C * |t| * P.raw (f+r • P.z) x := by
    unfold raw
    rw [P.shift_jet _ hf.1 _ hr.le, hl.jet_line _ hs _ hw, P.add_jet hl hf.1 hu]
    exact hD _ _ _ _ _ _ _ (P.factor x) (hf.2 x) (P.ambient x)
      (P.length_le x) (hu' x) (hw' x) ht
  constructor
  · refine (P.oneForm_bound m hb hb' he.1 (fun x => (hd x).1) k).trans ?_
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  · refine (P.oneForm_difference m hb hb' he.1 (hl.line _ hs _ hw t) hs
      (fun x => (hd x).2) k).trans ?_
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

theorem perturbed_variation (hl : P.LinearHeights) (h : P.LineVariation m) (R : ℝ)
    {u v : C(Sphere n, ℝ)} (hu : u ∈ P.smooth) (hv : v ∈ P.smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ P.admissible, ‖s‖ ≤ R →
      ∀ t : ℝ, |t| ≤ 1 → ∀ k : C(Sphere n, ℝ),
        |P.oneForm m (s+u) k| ≤ C * ‖k‖ ∧
        |P.oneForm m (s+u+t • v) k - P.oneForm m (s+u) k| ≤ C * ‖k‖ * |t| := by
  obtain ⟨K,hK,hK'⟩ := P.jetBound_exists hl hu
  obtain ⟨L,_,hL'⟩ := P.jetBound_exists hl hv
  obtain ⟨C,hC,hD⟩ := P.uniform_oneForm m hl h R (hK.trans (le_max_left K L))
  exact ⟨C, hC, fun s hs hs' => hD _ hs hs' _ hu (fun x => (hK' x).trans (le_max_left _ _))
    _ hv (fun x => (hL' x).trans (le_max_right _ _))⟩

end SmoothShifts
end KneserPoulsen
