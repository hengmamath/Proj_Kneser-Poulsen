module

public import KneserPoulsen.Circulation

/-!
# Smooth height lines in bounded, possibly discontinuous frames

The one-form uses the actual jet density. The ratio k/z and the frame
data can be bounded separately without choosing global continuous frames.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

namespace Ray

def advance (q v : Data n) (r : ℝ) : Data n :=
  (q.1, q.2.1, q.2.2.1 + r • v.2.2.1, q.2.2.2)

theorem continuous_advance :
    Continuous (fun x : (Data n × Data n) × ℝ => advance x.1.1 x.1.2 x.2) := by
  unfold advance
  fun_prop

theorem continuous_at_zero : Continuous (fun q : Data n => integrand q 0) := by
  simp only [integrand, zero_smul, add_zero]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (smooth_jetDensity contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst).continuousAt

end Ray

namespace SmoothShifts

variable (P : SmoothShifts n) {s k : C(Sphere n, ℝ)}

structure LinearHeights : Prop where
  height : ∀ p, (P.jet P.z p).1 0 = P.z p
  bound : ∀ s ∈ P.smooth, P.bounded s
  line : ∀ s ∈ P.smooth, ∀ k ∈ P.smooth, ∀ r : ℝ, s + r • k ∈ P.smooth
  jet_line : ∀ s ∈ P.smooth, ∀ k ∈ P.smooth, ∀ r : ℝ, ∀ p,
    P.jet (s + r • k) p = P.jet s p + r • P.jet k p

theorem sub_smooth (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth) :
    s-k ∈ P.smooth := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.line _ hs _ hk (-1)

theorem affine_of_linear (h : P.LinearHeights) : P.AffineJets := by
  intro s hs w hw r _
  refine ⟨h.line _ hs _ (P.sub_smooth h hw hs) _, fun p => ?_⟩
  have he : P.jet (w-s) p = P.jet w p - P.jet s p := by
    have he := h.jet_line _ hw _ hs (-1) p
    rw [show w + (-1 : ℝ) • s = w-s by module] at he
    rw [he]
    module
  rw [h.jet_line _ hs _ (P.sub_smooth h hw hs), he]
  module

theorem data_line (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    (r : ℝ) (p : Sphere n) :
    P.data (s + r • k) p = Ray.advance (P.data s p) (P.data k p) r := by
  simp only [data, Ray.advance, h.jet_line _ hs _ hk]

theorem compact_line (h : P.LinearHeights) (hs : s ∈ P.smooth) (hk : k ∈ P.smooth)
    {I : Set ℝ} (hi : IsCompact I) :
    ∃ K : Set (Ray.Data n), IsCompact K ∧ (∀ q ∈ K, q.2.2.2.1 ≠ 0) ∧
      ∀ r ∈ I, ∀ p, P.data (s + r • k) p ∈ K := by
  obtain ⟨U, hu, hv, hm⟩ := P.compact_representation h.height (h.bound s hs)
  obtain ⟨V, hw, _, hn⟩ := P.compact_representation h.height (h.bound k hk)
  refine ⟨_, ((hu.prod hw).prod hi).image Ray.continuous_advance, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hv y.1.1 hy.1.1
  · intro r hr p
    exact ⟨((P.data s p, P.data k p), r), ⟨⟨hm p, hn p⟩, hr⟩,
      (P.data_line h hs hk r p).symm⟩

theorem ratio_bound (k : C(Sphere n, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖k p / P.z p‖ ≤ M := by
  obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn
    (k.continuous.div P.z.continuous (fun p => (P.positive p).ne')).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun p => (hm p (mem_univ p)).trans (le_max_left _ _)⟩

def oneForm (m : Measure (Sphere n)) (s k : C(Sphere n, ℝ)) : ℝ :=
  ∫ p, k p * jetDensity (P.frame p) (P.γ p) (P.jet s p) ∂m

theorem weighted_ray (h : P.LinearHeights) (hs : s ∈ P.smooth)
    (k : C(Sphere n, ℝ)) (p : Sphere n) (t : ℝ) :
    k p * jetDensity (P.frame p) (P.γ p) (P.jet (s + t • P.z) p) =
      k p / P.z p * Ray.integrand (P.data s p) t := by
  rw [h.jet_line _ hs _ P.z_smooth]
  change _ = _ * jetDensity (P.frame p) (P.z p * P.γ p) (P.jet s p + t • P.jet P.z p)
  rw [jetDensity, jetDensity, mul_div_assoc, mul_assoc, ← mul_assoc (k p / P.z p), div_mul_cancel₀ _ (P.positive p).ne']

end SmoothShifts
end KneserPoulsen
