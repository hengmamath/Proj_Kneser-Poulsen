module

public import KneserPoulsen.HeightApproximation

/-!
§5. Uniform control of variation by the value on the smooth class

Comparing the mass to its value at a nearby point on the forward
ray and applying the mean value theorem controls the mass by B.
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

def LineVariation : Prop :=
  ∀ s ∈ P.smooth, ∀ k ∈ P.smooth, ∀ t : ℝ,
    HasDerivAt (fun r : ℝ => P.smoothCost m (s + r • k)) (-P.oneForm m (s + t • k) k) t

omit [IsFiniteMeasure m] in
theorem LineVariation.first {P : SmoothShifts n} {m : Measure (Sphere n)}
    (h : P.LineVariation m) (hl : P.LinearHeights) : P.FirstVariation m :=
  fun _ hs _ hw _ _ => h _ hs _ (P.sub_smooth hl hw hs) _

omit [IsFiniteMeasure m] in
theorem shift_deriv (h : P.LineVariation m) (hs : s ∈ P.smooth) (t : ℝ) :
    HasDerivAt (fun r : ℝ => P.smoothCost m (s + r • P.z)) (-P.smoothMass m (s + t • P.z)) t :=
  h _ hs _ P.z_smooth t

def massFactor : ℝ := (1 + P.lengthBound) ^ (2*n+1)

theorem massFactor_pos : 0 < P.massFactor :=
  pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)) _

omit [IsFiniteMeasure m] in
theorem smoothMass_nonneg (hs : s ∈ P.admissible) : 0 ≤ P.smoothMass m s :=
  integral_nonneg (P.density_nonneg hs)

theorem short_shift_bound (hs : s ∈ P.admissible) (ht : t ∈ Icc (0:ℝ) 1) :
    P.smoothMass m s ≤ P.massFactor * P.smoothMass m (s + t • P.z) := by
  have hf := P.shift hs ht.1
  rw [smoothMass, smoothMass, ← integral_const_mul]
  apply integral_mono (P.integrable_density m hs.1) ((P.integrable_density m hf.1).const_mul _)
  intro x
  have hm := P.numerator_mono hs le_rfl ht.1 x
  have hd := P.shifted_length hs le_rfl ht.1 x
  simp only [zero_smul, add_zero, sub_zero] at hm hd
  dsimp only [massFactor]
  rw [P.density_eq, P.density_eq]
  apply ratio_le_shift (P.numerator_nonneg hs x) hm (jetLength_pos _) (jetLength_pos _)
  have hb := P.length_le x
  have he := (mul_le_of_le_one_left (jetLength_pos _).le ht.2).trans hb
  have hl : 0 ≤ P.lengthBound := norm_nonneg _
  linarith [mul_le_mul_of_nonneg_left (jetLength_one_le (P.jet s x).1) hl]

theorem mass_le_cost (h : P.LineVariation m) (hs : s ∈ P.admissible) :
    P.smoothMass m s ≤ P.massFactor * P.smoothCost m s := by
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => P.smoothCost m (s + t • P.z))
    (fun t => -P.smoothMass m (s + t • P.z)) zero_lt_one
    (fun t _ => (P.shift_deriv m h hs.1 t).continuousAt.continuousWithinAt)
    (fun t _ => P.shift_deriv m h hs.1 t)
  simp only [zero_smul, one_smul, add_zero, sub_zero, div_one] at he
  refine (P.short_shift_bound m hs (Ioo_subset_Icc_self hr)).trans
    (mul_le_mul_of_nonneg_left ?_ P.massFactor_pos.le)
  have hp := P.smoothCost_nonneg m (P.shift hs zero_le_one)
  rw [one_smul] at hp
  linarith

end SmoothShifts
end KneserPoulsen
