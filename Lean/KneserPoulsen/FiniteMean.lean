module

public import KneserPoulsen.Rotations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §9. Finite averages suffice for the spherical mean

We avoid constructing a partition of the orthogonal group. Every finite
average of rotations has the same mean and the same *bound* on its modulus
of continuity. If its lower bound stays below the mean by a fixed margin,
a finite net and transitivity improve this lower bound by a fixed amount.
Apply the argument to an average nearly maximizing its lower bound.
-/

public section
open Set Metric

namespace KneserPoulsen

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

private theorem average_continuity {f : Sphere n → ℝ} {δ ε : ℝ}
    (h : ∀ ⦃x y : Sphere n⦄, dist x y < δ → dist (f x) (f y) < ε)
    (R : ι → SpatialIsometry n) {x y : Sphere n} (hxy : dist x y < δ) :
    rotationAverage f R x - rotationAverage f R y ≤ ε := by
  unfold rotationAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ))]
  calc
    _ ≤ ∑ _i : ι, ε := by
      apply Finset.sum_le_sum
      intro i _
      have h' := h (x := onSphere (R i) x) (y := onSphere (R i) y)
        (by rwa [IsometryEquiv.dist_eq])
      rw [Real.dist_eq] at h'
      exact (le_abs_self _).trans h'.le
    _ = ε * Fintype.card ι := by simp [mul_comm]

omit [Nonempty ι] in
private theorem average_average {κ : Type} [Fintype κ] (f : Sphere n → ℝ)
    (R : ι → SpatialIsometry n) (S : κ → SpatialIsometry n) (x : Sphere n) :
    rotationAverage (rotationAverage f R) S x =
      rotationAverage f (fun j : κ × ι => (S j.1).trans (R j.2)) x := by
  unfold rotationAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div, mul_comm (Fintype.card ι : ℝ)]
  rfl

private theorem average_gain (g : Sphere n → ℝ) {b ε : ℝ} (hb : ∀ x, b ≤ g x)
    (R : ι → SpatialIsometry n) (x : Sphere n) (h : ∃ i, b + ε ≤ g (onSphere (R i) x)) :
    b + ε / Fintype.card ι ≤ rotationAverage g R x := by
  obtain ⟨j, hj⟩ := h
  have hs : ε ≤ ∑ i, (g (onSphere (R i) x) - b) := by
    refine le_trans (le_sub_iff_add_le'.mpr hj) ?_
    exact Finset.single_le_sum (f := fun i => g (onSphere (R i) x) - b)
      (fun i _ => sub_nonneg.mpr (hb _)) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold rotationAverage
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ)), add_mul,
    div_mul_cancel₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
  linarith

/-- If every finite average has a point at most c, so does the spherical mean.
All finite averages in this statement are unweighted, with repetitions allowed. -/
theorem sphereMean_le_of_finite_averages {f : Sphere n → ℝ} (hf : Continuous f)
    {c : ℝ} (h : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (R : ι → SpatialIsometry n),
      ∃ x, rotationAverage f R x ≤ c) : sphereMean f ≤ c := by
  classical
  have := sphere_inhabited n
  by_contra! hgap
  let ε := (sphereMean f - c) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ (X := Sphere n)).finite_cover_balls hδ
  have hnet (x : Sphere n) : ∃ y : s, dist x y.val < δ := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  let : Fintype s := hs.fintype
  let : Nonempty s := (hnet (Classical.choice (sphere_inhabited n))).nonempty
  let T : Set ℝ := {b | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (R : ι → SpatialIsometry n), ∀ x, b ≤ rotationAverage f R x}
  have hne : T.Nonempty := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    refine ⟨f x, Unit, inferInstance, inferInstance, fun _ => LinearIsometryEquiv.refl ℝ _, ?_⟩
    intro y
    simp only [rotationAverage, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, div_one]
    exact hx (mem_univ y)
  have hup : c ∈ upperBounds T := by
    rintro b ⟨ι, hi, hi', R, hR⟩
    obtain ⟨x, hx⟩ := h ι R
    exact (hR x).trans hx
  have hpos : 0 < ε / (Fintype.card s : ℝ) := by positivity
  obtain ⟨b, hb, hb'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hpos)
  have hbc : b ≤ c := hup hb
  obtain ⟨ι, hi, hi', R, hR⟩ := hb
  obtain ⟨z, hz⟩ := sphereMean_le_some (continuous_rotationAverage hf R)
  rw [sphereMean_rotationAverage hf] at hz
  choose S hS using fun y : s => onSphere_transitive y.val z
  have hbetter : b + ε / Fintype.card s ∈ T := by
    refine ⟨s × ι, inferInstance, inferInstance, fun j => (S j.1).trans (R j.2), fun x => ?_⟩
    rw [← average_average]
    apply average_gain _ hR
    obtain ⟨y, hy⟩ := hnet x
    refine ⟨y, ?_⟩
    have hdist : dist z (onSphere (S y) x) < δ := by
      rw [← hS y, IsometryEquiv.dist_eq, dist_comm]
      exact hy
    have hdiff := average_continuity hcont R hdist
    unfold ε at *
    linarith
  have hle := le_csSup (show BddAbove T from ⟨c, hup⟩) hbetter
  linarith

end KneserPoulsen
