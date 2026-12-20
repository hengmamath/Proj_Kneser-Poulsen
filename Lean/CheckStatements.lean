module

public import KneserPoulsen.Conclusion

/-!
Restate §1 without any project-specific predicates in the two conclusions.
Reindex an arbitrary finite nonempty type by a finite ordinal. Also check the
normalization and finiteness of the measures and the geometric conventions.
-/

public section

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

namespace CheckStatements

/-- Theorem A, with the ball predicates written using Euclidean norms. -/
theorem euclidean (n : ℕ) (hn : 2 ≤ n) (ι : Type*) [Finite ι] [Nonempty ι]
    (p q : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hpq : ∀ i j, ‖q i - q j‖ ≤ ‖p i - p j‖) :
    volume {x | ∃ i, ‖x - q i‖ ≤ r i} ≤ volume {x | ∃ i, ‖x - p i‖ ≤ r i} ∧
    volume {x | ∀ i, ‖x - q i‖ ≤ r i} ≥ volume {x | ∀ i, ‖x - p i‖ ≤ r i} := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : Nonempty (Fin m) := e.symm.nonempty
  have h := KneserPoulsen.theoremA n hn (Fin m) (fun i => p (e.symm i))
    (fun i => q (e.symm i)) (fun i => r (e.symm i)) (fun i => hr (e.symm i))
    (fun i j => by simpa only [dist_eq_norm] using hpq (e.symm i) (e.symm j))
  simpa only [Metric.closedBall, dist_eq_norm, Set.iUnion_ofPred, Set.iInter_ofPred,
    e.exists_congr_left, e.forall_congr_left] using h

/-- Theorem B, with both boundary conventions and all four inequalities. -/
theorem spherical (n : ℕ) (hn : 2 ≤ n) (ι : Type*) [Finite ι] [Nonempty ι]
    (p q : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (h : ι → ℝ)
    (hpq : ∀ i j, ⟪(q i).val, (q j).val⟫ ≥ ⟪(p i).val, (p j).val⟫) :
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∃ i, ⟪(q i).val, ω.val⟫ > h i} ≤
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∃ i, ⟪(p i).val, ω.val⟫ > h i} ∧
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ i, ⟪(q i).val, ω.val⟫ > h i} ≥
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ i, ⟪(p i).val, ω.val⟫ > h i} ∧
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∃ i, ⟪(q i).val, ω.val⟫ ≥ h i} ≤
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∃ i, ⟪(p i).val, ω.val⟫ ≥ h i} ∧
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ i, ⟪(q i).val, ω.val⟫ ≥ h i} ≥
    volume.toSphere {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ i, ⟪(p i).val, ω.val⟫ ≥ h i} := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let : Nonempty (Fin m) := e.symm.nonempty
  have hc := KneserPoulsen.theoremB n hn (Fin m) (fun i => p (e.symm i))
    (fun i => q (e.symm i)) (fun i => h (e.symm i)) (fun i j => hpq (e.symm i) (e.symm j))
  simpa only [KneserPoulsen.openCap, KneserPoulsen.closedCap, KneserPoulsen.area,
    Set.iUnion_ofPred, Set.iInter_ofPred, e.exists_congr_left, e.forall_congr_left] using hc

/-- Euclidean volume in coordinates is the product of real Lebesgue measures. -/
theorem volume_normalization (n : ℕ) :
    Measure.map (fun (x : EuclideanSpace ℝ (Fin n)) i => x i) volume =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
  (PiLp.volume_preserving_ofLp (Fin n)).map_eq

/-- Polar normalization of area on every measurable piece of the unit sphere. -/
theorem area_normalization (n : ℕ) {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hs : MeasurableSet s) :
    KneserPoulsen.area n s =
      (↑(n + 1) : ℝ≥0∞) * volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  rw [KneserPoulsen.area, Measure.toSphere_apply' _ hs, finrank_euclideanSpace_fin]

/-- Both Euclidean volumes compared above are finite, including for zero radii. -/
theorem finite_volumes (n : ℕ) (ι : Type*) [Finite ι] [Nonempty ι]
    (p : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) :
    volume {x | ∃ i, ‖x - p i‖ ≤ r i} < ∞ ∧ volume {x | ∀ i, ‖x - p i‖ ≤ r i} < ∞ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hu : volume (⋃ j, Metric.closedBall (p j) (r j)) < ∞ :=
    (isCompact_iUnion fun j => isCompact_closedBall (p j) (r j)).measure_lt_top
  have hi : volume (⋂ j, Metric.closedBall (p j) (r j)) < ∞ :=
    measure_lt_top_mono (Set.iInter_subset _ i) measure_closedBall_lt_top
  simpa only [Metric.closedBall, dist_eq_norm, Set.iUnion_ofPred, Set.iInter_ofPred] using
    And.intro hu hi

/-- The area of the whole sphere is finite and strictly positive. -/
theorem positive_finite_area (n : ℕ) :
    0 < KneserPoulsen.area n Set.univ ∧ KneserPoulsen.area n Set.univ < ∞ := by
  refine ⟨pos_iff_ne_zero.mpr ?_, measure_lt_top _ _⟩
  rw [Ne, Measure.measure_univ_eq_zero, KneserPoulsen.area]
  exact Measure.toSphere_ne_zero _

/-- The inner product, the squared distance, and the unit sphere in coordinates. -/
theorem coordinates (n : ℕ) (p q : EuclideanSpace ℝ (Fin n)) :
    ⟪p, q⟫ = ∑ i, p i * q i ∧
    ‖p - q‖ ^ 2 = ∑ i, (p i - q i) ^ 2 ∧
    (p ∈ Metric.sphere 0 1 ↔ ∑ i, p i ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, mul_comm]
  · simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  · rw [Metric.mem_sphere, dist_zero_right, ← EuclideanSpace.real_norm_sq_eq,
      ← sq_eq_sq₀ (norm_nonneg p) zero_le_one, one_pow]

/-- The inner-product comparison in Theorem B is exactly contraction of the central angles. -/
theorem spherical_distance (n : ℕ) (ι : Type*)
    (p q : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (∀ i j, Real.arccos ⟪(q i).val, (q j).val⟫ ≤ Real.arccos ⟪(p i).val, (p j).val⟫) ↔
    (∀ i j, ⟪(q i).val, (q j).val⟫ ≥ ⟪(p i).val, (p j).val⟫) := by
  have h (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      ⟪x.val, y.val⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    simpa only [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, one_mul] using
      abs_real_inner_le_norm x.val y.val
  exact forall_congr' fun i => forall_congr' fun j =>
    Real.strictAntiOn_arccos.le_iff_ge (h (q i) (q j)) (h (p i) (p j))

/-- Theorem A in real coordinates, with ordinary real-valued product volumes.
The statement has no metric, inner product, or project-specific predicates. -/
theorem euclidean_product (n : ℕ) (hn : 2 ≤ n) (ι : Type*) [Finite ι] [Nonempty ι]
    (p q : ι → Fin n → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpq : ∀ i j, ∑ a, (q i a - q j a) ^ 2 ≤ ∑ a, (p i a - p j a) ^ 2) :
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).real
      {x | ∃ i, ∑ a, (x a - q i a) ^ 2 ≤ r i ^ 2} ≤
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).real
      {x | ∃ i, ∑ a, (x a - p i a) ^ 2 ≤ r i ^ 2} ∧
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).real
      {x | ∀ i, ∑ a, (x a - q i a) ^ 2 ≤ r i ^ 2} ≥
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).real
      {x | ∀ i, ∑ a, (x a - p i a) ^ 2 ≤ r i ^ 2} := by
  let f := WithLp.toLp 2 (V := Fin n → ℝ)
  have hvol (s : Set (EuclideanSpace ℝ (Fin n))) :
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) (f ⁻¹' s) = volume s :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin n)).symm.measure_preimage_equiv s
  have hsq (x y : Fin n → ℝ) : ‖f x - f y‖ ^ 2 = ∑ a, (x a - y a) ^ 2 :=
    (coordinates n (f x) (f y)).2.1
  have hm (x y : Fin n → ℝ) (i : ι) :
      ‖f x - f y‖ ≤ r i ↔ ∑ a, (x a - y a) ^ 2 ≤ r i ^ 2 := by
    rw [← hsq, sq_le_sq₀ (norm_nonneg _) (hr i)]
  have h := euclidean n hn ι (f ∘ p) (f ∘ q) r hr fun i j => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa only [Function.comp_apply, hsq] using hpq i j
  have hu := ENNReal.toReal_mono (finite_volumes n ι (f ∘ p) r).1.ne h.1
  have hi := ENNReal.toReal_mono (finite_volumes n ι (f ∘ q) r).2.ne h.2
  rw [← hvol, ← hvol] at hu hi
  simpa only [Measure.real, Set.preimage_ofPred_eq, Function.comp_apply, hm]
    using And.intro hu hi

/-- The area of a measurable patch in coordinates, with the same real-valued
product volume. The radial parameter ranges over the open unit interval. -/
theorem area_product (n : ℕ)
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hs : MeasurableSet s) :
    volume.toSphere.real s =
      ((n : ℝ) + 1) * (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))).real
        {x | ∃ ω ∈ s, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, x i = t * ω.val i} := by
  let f := WithLp.toLp 2 (V := Fin (n+1) → ℝ)
  have hvol (A : Set (EuclideanSpace ℝ (Fin (n+1)))) :
      (Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))) (f ⁻¹' A) = volume A :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin (n+1))).symm.measure_preimage_equiv A
  have hset : f ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      {x | ∃ ω ∈ s, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, x i = t * ω.val i} := by
    ext x
    constructor
    · rintro ⟨t, ht, _, ⟨ω, hω, rfl⟩, he⟩
      exact ⟨ω, hω, t, ht.1, ht.2, fun i => congrArg (fun v => v i) he.symm⟩
    · rintro ⟨ω, hω, t, ht, ht', he⟩
      refine ⟨t, ⟨ht, ht'⟩, _, ⟨ω, hω, rfl⟩, ?_⟩
      exact PiLp.ext fun i => (he i).symm
  change (KneserPoulsen.area n s).toReal = _
  rw [area_normalization n hs, ← hvol, hset, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [Nat.cast_add, Nat.cast_one, Measure.real]

open KneserPoulsen

/-- Intrinsic normalization check. Every finite Borel measure on the unit
sphere preserved by all orthogonal maps is a constant multiple of polar area. -/
theorem invariant_area (n : ℕ) (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (hinv : ∀ R : SpatialIsometry n, MeasurePreserving (onSphere R) μ μ) :
    μ = ENNReal.ofReal (μ.real Set.univ / (area n).real Set.univ) • area n := by
  by_cases h : μ = 0
  · simp [h, Measure.real]
  let : NeZero μ := ⟨h⟩
  have hp : 0 < μ.real Set.univ := measureReal_univ_pos
  have hi (f : Sphere n → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hle (f : Sphere n → ℝ) (hf : Continuous f) :
      sphereMean f ≤ (∫ x, f x ∂μ) / μ.real Set.univ := by
    apply sphereMean_le_of_finite_averages hf
    intro ι _ _ R
    have hmean : (∫ x, rotationAverage f R x ∂μ) = ∫ x, f x ∂μ := by
      have hR (i : ι) : (∫ x, f (onSphere (R i) x) ∂μ) = ∫ x, f x ∂μ :=
        (hinv _).integral_comp (onSphere (R i)).toHomeomorph.measurableEmbedding f
      have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      unfold rotationAverage
      rw [integral_div, integral_finsetSum (f := fun i x => f (onSphere (R i) x)) _
        (fun i _ => hi _ (hf.comp (onSphere (R i)).continuous))]
      simp only [hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
    have := sphere_inhabited n
    have hc := continuous_rotationAverage hf R
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    refine ⟨x, (le_div_iff₀ hp).mpr ?_⟩
    have hb := integral_mono (integrable_const (rotationAverage f R x)) (hi _ hc)
      (fun y => hx (Set.mem_univ y))
    rwa [integral_const, smul_eq_mul, mul_comm, hmean] at hb
  have heq (f : C(Sphere n, ℝ)) : (∫ x, f x ∂μ) =
      ∫ x, f x ∂(ENNReal.ofReal (μ.real Set.univ / (area n).real Set.univ) • area n) := by
    have h₁ := hle f f.continuous
    have h₂ := hle (fun x => -f x) f.continuous.neg
    simp only [sphereMean, integral_neg, neg_div, neg_le_neg_iff] at h₂
    have he := (div_eq_iff hp.ne').mp (le_antisymm h₂ h₁)
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg hp.le (area_univ_pos n).le), he]
    ring
  let : IsFiniteMeasure (ENNReal.ofReal (μ.real Set.univ / (area n).real Set.univ) • area n) := by
    rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact le_antisymm (measure_le_of_smoothTests fun f _ => (heq f).le)
    (measure_le_of_smoothTests fun f _ => (heq f).ge)

/-- All four comparisons hold in real numbers for any finite orthogonally
invariant measure. The choice of normalization has no effect. -/
theorem spherical_invariant (n : ℕ) (hn : 2 ≤ n) (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (hinv : ∀ R : SpatialIsometry n, MeasurePreserving (onSphere R) μ μ)
    (ι : Type*) [Finite ι] [Nonempty ι] (p q : ι → Sphere n) (h : ι → ℝ)
    (hpq : ∀ i j, ⟪(q i).val, (q j).val⟫ ≥ ⟪(p i).val, (p j).val⟫) :
    μ.real {ω | ∃ i, ⟪(q i).val, ω.val⟫ > h i} ≤ μ.real {ω | ∃ i, ⟪(p i).val, ω.val⟫ > h i} ∧
    μ.real {ω | ∀ i, ⟪(q i).val, ω.val⟫ > h i} ≥ μ.real {ω | ∀ i, ⟪(p i).val, ω.val⟫ > h i} ∧
    μ.real {ω | ∃ i, ⟪(q i).val, ω.val⟫ ≥ h i} ≤ μ.real {ω | ∃ i, ⟪(p i).val, ω.val⟫ ≥ h i} ∧
    μ.real {ω | ∀ i, ⟪(q i).val, ω.val⟫ ≥ h i} ≥ μ.real {ω | ∀ i, ⟪(p i).val, ω.val⟫ ≥ h i} := by
  have hmono {s t : Set (Sphere n)} (hst : area n s ≤ area n t) : μ.real s ≤ μ.real t := by
    refine ENNReal.toReal_mono (measure_ne_top μ t) ?_
    rw [invariant_area n μ hinv, smul_apply, smul_apply]
    exact mul_le_mul_right hst _
  obtain ⟨a, b, c, d⟩ := spherical n hn ι p q h hpq
  exact ⟨hmono a, hmono b, hmono c, hmono d⟩

end CheckStatements

/-- info: 'CheckStatements.euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.euclidean

/-- info: 'CheckStatements.spherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.spherical

/-- info: 'CheckStatements.volume_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.volume_normalization

/-- info: 'CheckStatements.area_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.area_normalization

/-- info: 'CheckStatements.finite_volumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.finite_volumes

/-- info: 'CheckStatements.positive_finite_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.positive_finite_area

/-- info: 'CheckStatements.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.coordinates

/-- info: 'CheckStatements.spherical_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.spherical_distance

/-- info: 'CheckStatements.euclidean_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.euclidean_product

/-- info: 'CheckStatements.area_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.area_product

/-- info: 'CheckStatements.invariant_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.invariant_area

/-- info: 'CheckStatements.spherical_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckStatements.spherical_invariant
