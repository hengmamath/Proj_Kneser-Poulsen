module

public import KneserPoulsen.Conclusion
public import KneserPoulsen.AnnularExpansion

/-!
# Selected intermediate conclusions in the support geometry

State the obstacle, lowering and observer comparisons without the auxiliary
records of analytic inputs. Relate the uniform closures used by the proof
to almost-everywhere second-order expansions of the degree-two lift.
The numbering refers to the manuscript.
-/

public section
noncomputable section
set_option autoImplicit false

open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ}
open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

/-- The full corrected variation at zero relaxation is a finite positive
measure supported on the contact set, including any singular contribution. -/
theorem contact_measure {ε : ℝ} (hε : 0 ≤ ε)
    (hbar : ∃ r < 0, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    {s v : C(Sphere n, ℝ)}
    (hs : IsGreatest ((hu.model hp hg hn).relaxedClass ε 0 ∩ Iic v) s) :
    let := hu.volume_finite
    ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
      (∀ ψ : C(Sphere n, ℝ), (hu.model hp hg hn).correctedVariation (dVg u) ε s ψ =
        ∫ θ, ψ θ ∂μ) ∧ μ {θ | s θ < v θ} = 0 := by
  let := hu.volume_finite
  let G := hu.family hp hg hn hε 0 (‖s‖ + 1)
  have hm : s ∈ G.domain 0 := G.mem hs.1.1 (lt_add_one _)
  let ν := weightedDensity (Annulus.base n) (G.density 0 s)
  let : IsFiniteMeasure ν := weightedDensity.finite (G.integrable_density hm 0)
  have hd := (G.measurable_density hm 0).aemeasurable
  have hp' := G.measurable_point hm
  refine ⟨ν.map (G.point s), inferInstance, ?_, ?_⟩
  · intro ψ
    rw [G.action hm, integral_map hp'.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact (weightedDensity.pairing hd (G.nonnegative le_rfl hm) (fun y => ψ (G.point s y))).symm
  · rw [Measure.map_apply hp' (isOpen_lt s.continuous v.continuous).measurableSet]
    have heq : ∀ᵐ y ∂ν, s (G.point s y) = v (G.point s y) := by
      dsimp only [ν, weightedDensity]
      rw [ae_withDensity_iff' hd.ennreal_ofReal]
      filter_upwards [G.ae_contact hbar ⟨le_rfl, le_rfl⟩ hm hs] with y hy hne
      by_contra h
      exact hne (by simp [hy h])
    exact measure_mono_null (fun _ hlt => ne_of_lt hlt) (ae_iff.mp heq)

/-- Proposition 6.1 for the relaxed uniform closures. The obstacle can be
any continuous function. The cost comparison is between the two greatest
heights even when the obstacle itself is outside the upper class. -/
theorem proposition_6_1 :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 ≤ ε →
      ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ b → ∀ (η : ℝ) (hη : 0 < η),
      ∀ k ∈ M.relaxedClass ε (t₀ - η), ∀ v : C(Sphere n, ℝ), k ≤ v →
        ∃ h : ℝ → C(Sphere n, ℝ),
          (∀ t ∈ Icc t₀ t₁, IsGreatest (M.relaxedClass ε t ∩ Iic v) (h t)) ∧
          MonotoneOn h (Icc t₀ t₁) ∧
          LipschitzOnWith ⟨‖v-k‖/η, div_nonneg (norm_nonneg _) hη.le⟩ h (Icc t₀ t₁) ∧
          correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε (h t₀) ≤
            correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε (h t₁) ∧
          (v ∈ M.relaxedClass ε t₁ → h t₁ = v) ∧
          (t₀ = 0 → ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
            (∀ ψ : C(Sphere n, ℝ), M.correctedVariation (dVg u) ε (h 0) ψ =
              ∫ θ, ψ θ ∂μ) ∧ μ {θ | h 0 θ < v θ} = 0) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  obtain ⟨b, hb, hr⟩ := M.exists_rollback (hu.regular_frames hp hg hn)
  refine ⟨b, hb, ?_⟩
  intro ε hε t₀ t₁ h₀ ht h₁ η hη k hk v hkv
  let P := hu.obstaclePath hp hg hn hε ht hη hk hkv
  let G := hu.family hp hg hn hε b (‖k‖ + ‖v‖ + 1)
  have hc : G.Covers P := G.covers h₀ h₁ rfl (lt_add_one _)
  obtain ⟨V⟩ := G.variation hc rfl hr
  refine ⟨P.h, fun _ h => P.greatest h, P.path_mono, P.lipschitz, V.cost_le, P.endpoint, ?_⟩
  intro h
  have hleft : 0 ∈ Icc t₀ t₁ := by rw [← h]; exact left_mem_Icc.mpr ht
  exact hu.contact_measure hp hg hn hε
    ⟨t₀-η, (sub_lt_self _ hη).trans_le h.le, k, hk⟩ (P.greatest hleft)

/-- Proposition 6.1 in terms of almost-everywhere second-order expansions.
A strict barrier makes the expanded class coincide with the closed class at
every relaxation along the path. The obstacle need only be continuous. -/
theorem proposition_6_1_expansion :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 ≤ ε →
      ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ b → ∀ η : ℝ, 0 < η →
      ∀ k : C(Sphere n, ℝ), (∃ K, AnnularExpansion u k ε (t₀-η) K) →
      ∀ v : C(Sphere n, ℝ), k ≤ v →
        ∃ h : ℝ → C(Sphere n, ℝ),
          (∀ t ∈ Icc t₀ t₁, IsGreatest
            ({s | ∃ K, AnnularExpansion u s ε t K} ∩ Iic v) (h t)) ∧
          MonotoneOn h (Icc t₀ t₁) ∧
          correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε (h t₀) ≤
            correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε (h t₁) ∧
          ((∃ K, AnnularExpansion u v ε t₁ K) → h t₁ = v) ∧
          (t₀ = 0 → ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
            (∀ ψ : C(Sphere n, ℝ), M.correctedVariation (dVg u) ε (h 0) ψ =
              ∫ θ, ψ θ ∂μ) ∧ μ {θ | h 0 θ < v θ} = 0) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  obtain ⟨b, hb, hall⟩ := hu.proposition_6_1 hp hg hn
  refine ⟨b, hb, ?_⟩
  intro ε hε t₀ t₁ h₀ ht h₁ η hη k hk v hkv
  have hₖ : k ∈ M.relaxedClass ε (t₀-η/2) :=
    (hu.expansion_iff_right hp hg hn hε k).mp hk _ (by linarith)
  have heq (t : ℝ) (h : t₀ ≤ t) :
      {s | ∃ K, AnnularExpansion u s ε t K} = M.relaxedClass ε t :=
    Set.ext fun s => hu.expansion_iff_of_barrier hp hg hn hε
      ⟨t₀-η/2, by linarith, k, hₖ⟩ s
  obtain ⟨h, hh, hm, _, hc, hend, hμ⟩ := hall ε hε t₀ t₁ h₀ ht h₁ (η/2)
    (half_pos hη) k hₖ v hkv
  refine ⟨h, fun t h => ?_, hm, hc, fun hv => hend ?_, hμ⟩
  · rw [heq t h.1]
    exact hh t h
  rw [← heq t₁ ht]
  exact hv

/-- The compactness, stability under varying relaxations, and greatest-height
parts of Lemma 6.2. No strict barrier is needed here. -/
theorem compact_and_greatest {ε : ℝ} (hε : 0 ≤ ε) :
    let M := hu.model hp hg hn
    let A := fun t : ℝ => {s | ∃ K, AnnularExpansion u s ε t K}
    IsClosed {p : ℝ × C(Sphere n, ℝ) | p.2 ∈ A p.1} ∧
      (∀ t : ℝ, ∀ s ∈ A t, ∀ d > t, ∀ ρ : ℝ, 0 < ρ →
        ∃ w ∈ M.relaxedSmooth ε d, dist s w < ρ) ∧
      (∀ t R : ℝ, IsCompact (A t ∩ Metric.closedBall 0 R)) ∧
      (∀ t : ℝ, ∀ s ∈ A t, ∀ w ∈ A t, s ⊔ w ∈ A t) ∧
      ∀ t : ℝ, ∀ v : C(Sphere n, ℝ), (∃ k ∈ A t, k ≤ v) →
        ∃ s, IsGreatest (A t ∩ Iic v) s := by
  let M := hu.model hp hg hn
  let A := fun t : ℝ => {s | ∃ K, AnnularExpansion u s ε t K}
  have hA (t : ℝ) (s : C(Sphere n, ℝ)) :
      s ∈ A t ↔ ∀ d > t, s ∈ M.relaxedClass ε d := hu.expansion_iff_right hp hg hn hε s
  have hc : IsClosed {p : ℝ × C(Sphere n, ℝ) | p.2 ∈ A p.1} := by
    refine isClosed_of_closure_subset fun p hp' => ?_
    obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp hp'
    refine (hA _ _).mpr fun d hd => (M.relaxedClass_closed ε d).mem_of_tendsto hlim.snd_nhds ?_
    filter_upwards [hlim.fst_nhds.eventually_lt_const hd] with i hi
    exact (hA _ _).mp (hf i) d hi
  have hcomp (t R : ℝ) : IsCompact (A t ∩ Metric.closedBall 0 R) := by
    have hs : IsClosed (A t) := hc.preimage (continuous_const.prodMk continuous_id
      (f := fun _ : C(Sphere n, ℝ) => t))
    exact (hu.relaxed_compact hp hg hn hε (t+1) 0 R).of_isClosed_subset
      (hs.inter Metric.isClosed_closedBall)
      (fun _ h => ⟨(hA _ _).mp h.1 _ (lt_add_one _), h.2⟩)
  have hmax (t : ℝ) : ∀ s ∈ A t, ∀ w ∈ A t, s ⊔ w ∈ A t := by
    intro s hs w hw
    refine (hA _ _).mpr fun d hd => ?_
    obtain ⟨d', hd', hd''⟩ := exists_between hd
    exact hu.relaxed_maximum_of_barrier hp hg hn hε
      ⟨d', hd'', s, (hA _ _).mp hs d' hd'⟩ ((hA _ _).mp hs d hd) ((hA _ _).mp hw d hd)
  refine ⟨hc, fun t s hs d hd => Metric.mem_closure_iff.mp ((hA t s).mp hs d hd),
    hcomp, hmax, ?_⟩
  rintro t v ⟨k, hk, hkv⟩
  exact exists_greatest_below (fun R _ => hcomp t R) (hmax t) hk hkv

/-- The signs, first-variation convergence, and strict order of Lemma 6.3
for a height specified by the almost-everywhere expansion criterion. -/
theorem approximation_and_order {ε : ℝ} (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    {s : C(Sphere n, ℝ)} (hs : ∃ K, AnnularExpansion u s ε 0 K) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    (∃ f : ℕ → C(Sphere n, ℝ), (∀ i, f i ∈ M.strictClass ε) ∧ Tendsto f atTop (𝓝 s) ∧
      Tendsto (fun i => M.smoothCost (dVg u) (f i)) atTop (𝓝 (M.B (dVg u) s)) ∧
      ∀ ψ : C(Sphere n, ℝ), Tendsto (fun i => M.oneForm (dVg u) (f i) ψ) atTop
        (𝓝 (M.variation (dVg u) s ψ))) ∧
    0 ≤ M.B (dVg u) s ∧
    (∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (∀ ψ : C(Sphere n, ℝ), M.correctedVariation (dVg u) ε s ψ = ∫ x, ψ x ∂μ) ∧
      (∀ ψ : C(Sphere n, ℝ), hu.traceIntegral hp hg hn s ψ = ∫ x, ψ x ∂ν)) ∧
    ∀ w : C(Sphere n, ℝ), (∃ K, AnnularExpansion u w ε 0 K) → s ≤ w → s ≠ w →
      correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε w <
        correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have h := (hu.closed_iff_expansion hp hg hn hε he s).mpr hs
  obtain ⟨hb, μ, hμ, _, hm⟩ := hu.residual hp hg hn hε h
  obtain ⟨ν, hν, hv⟩ := hu.trace_measure hp hg hn (M.closedClass_anti hε h)
  refine ⟨hu.strict_approximation hp hg hn hε he h, hb, ⟨μ, ν, hμ, hν, ?_, hv⟩, ?_⟩
  · intro ψ
    rw [SmoothShifts.correctedVariation, hm ψ, heightIntegral_apply, add_sub_cancel_left]
  intro w hw hle hne
  exact hu.strict_order hp hg hn hε h ((hu.closed_iff_expansion hp hg hn hε he w).mpr hw) hle hne

/-- The concrete data used at the boundary and at moving obstacles. -/
theorem obstacle_inputs (n : ℕ) : AllObstacleInputs n :=
  obstacles_of_projections fun hdim _ hf _ hx hy =>
    hf.projection_of_recovery hx hy hdim (hf.density_recovery hx hy hdim)

/-- A single constant controls *all* positive density bounds. If no such
constant existed, a counterexample for each natural number would contradict
the uniform bound applied to that sequence of densities. -/
theorem norm_at_positive_density :
    let M := hu.model hp hg hn
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ s ∈ M.closedClass ε,
      ‖s‖ ≤ K * ε ^ ((-1 : ℝ) / ((n : ℝ) + 1)) := by
  let M := hu.model hp hg hn
  dsimp only
  by_contra! h
  choose ε hε s hs hbad using fun k : ℕ => h k
  obtain ⟨K, hK⟩ := norm_bound_of_maximum_test hε (hu.model_maximumTest hp hg hn hε)
    (fun i => M.closedClass_anti (hε i).le) (hu.controls_norm hp hg hn)
  obtain ⟨i, hi⟩ := exists_nat_gt K
  exact (hbad i).not_ge ((hK i (s i) (hs i)).trans
    (mul_le_mul_of_nonneg_right hi.le (Real.rpow_nonneg (hε i).le _)))

/-- Compactness and the interior criterion in Lemma 8.3, with attainment of the minimum. -/
theorem lemma_8_3 {ε : ℝ} (hε : 0 < ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    let C := M.closedClass ε
    let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
    IsCompact C ∧ C.Nonempty ∧ IsClosed (obstacles C) ∧
      (∀ v, v ∈ _root_.interior (obstacles C) ↔ ∃ w ∈ C, ∀ θ, w θ < v θ) ∧
      IsCompact (boundaryHeights C) ∧
      ∃ s ∈ boundaryHeights C, IsMinOn B (boundaryHeights C) s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  obtain ⟨_, hK⟩ := hu.norm_at_positive_density hp hg hn
  have hC := compact_of_bounded_heights
    (fun r _ => hu.closedClass_compact_ball hp hg hn hε.le r) (hK ε hε)
  have hz : (M.closedClass ε).Nonempty :=
    ⟨M.z, subset_closure (M.strictClass_subset ε (M.strictClass_of_lt M.z_strict hε.le he))⟩
  obtain ⟨θ⟩ := sphere_inhabited n
  have hc := M.cost_relaxed (dVg u) (hu.regular_frames hp hg hn) (hu.model_linear hp hg hn)
    (hu.lineVariation hp hg hn) hε.le 0
  rw [M.relaxedClass_zero] at hc
  exact ⟨hC, hz, isClosed_obstacles hC, fun _ => interior_obstacles_iff,
    isCompact_boundaryHeights hC, exists_boundary_minimum hC hz θ hc⟩

/-- The boundary comparison in Lemma 8.3. The allowable relaxation is
uniform over positive densities smaller than the minimum density of z. -/
theorem boundary_comparison :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε < M.minDensity M.z →
      ∀ t : ℝ, 0 ≤ t → t < b → ∀ v ∈ M.relaxedClass ε t,
        v ∈ frontier (obstacles (M.closedClass ε)) →
        ∃ s ∈ boundaryHeights (M.closedClass ε), s ≤ v ∧
          correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε s ≤
          correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε v := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hf := hu.regular_frames hp hg hn
  obtain ⟨b, hb, hr⟩ := M.exists_rollback hf
  refine ⟨b, hb, ?_⟩
  intro ε hε he t ht htb v hv hfront
  have hproj := hu.projection_law hp hg hn hr hε.le
  have hi := hu.boundary_of_projection hp hg hn hε.le he hproj ht htb hv
  have hC := (hu.lemma_8_3 hp hg hn hε he).1
  have hc := M.cost_relaxed (dVg u) hf (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn)
    hε.le 0
  rw [M.relaxedClass_zero] at hc
  obtain ⟨w, hw, hwv, hbw⟩ := hi.project hC hc hfront
  exact ⟨w, boundaryHeights_of_le hfront hw hwv, hwv, hbw⟩

/-- Lemma 8.4 for every allowed positive density. The identity holds against
every continuous test function, so it includes the singular part of the measure. -/
theorem lemma_8_4 {ε : ℝ} (hε : 0 < ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    {s : C(Sphere n, ℝ)}
    (hs : s ∈ boundaryHeights ((hu.model hp hg hn).closedClass ε))
    (hm : let := hu.volume_finite
      let M := hu.model hp hg hn
      IsMinOn (correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε)
        (boundaryHeights (M.closedClass ε)) s) :
    let M := hu.model hp hg hn
    let F := hu.parameterCost hp hg hn s ε
    (∀ ψ : C(Sphere n, ℝ), M.variation (dVg u) s ψ = ε * (∫ θ, ψ θ ∂dVg u)) ∧
    (∀ μ : Measure (Sphere n), IsFiniteMeasure μ →
      (∀ ψ : C(Sphere n, ℝ), M.variation (dVg u) s ψ = ∫ θ, ψ θ ∂μ) →
      μ = ENNReal.ofReal ε • dVg u) ∧
    ∀ v : Space (n+3), ¬PositivePlane (fderiv ℝ (fderiv ℝ F) 0)
      (EuclideanSpace.single 0 1) v := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  let T := hu.parameterMap (timeAxis p) s
  let G := fun x => s + T x
  let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
  let F := hu.parameterCost hp hg hn s ε
  have hf := hu.regular_frames hp hg hn
  obtain ⟨b, hb, hr⟩ := M.exists_rollback hf
  have hproj := hu.projection_law hp hg hn hr hε.le
  have hrec := M.recovery_of_density (dVg u) (hu.model_linear hp hg hn)
    (hu.lineVariation hp hg hn) hu.dense_heights hf hε.le
    (hu.density_recovery hp hg hn b hb hr ε hε he)
  obtain ⟨R, hμ, ht⟩ := hu.relaxation_at_density hp hg hn hb hε.le he hproj hrec hs.1
  have hc := (hu.lemma_8_3 hp hg hn hε he).1
  have hr := R.critical_mass hc hs hm M.positive
  have hmass (ψ : C(Sphere n, ℝ)) :
      M.variation (dVg u) s ψ = ε * heightIntegral (dVg u) ψ := by
    simpa only [hr, integral_zero_measure, add_zero] using hμ ψ
  refine ⟨fun ψ => ?_, ?_, fun v => ?_⟩
  · rw [hmass, heightIntegral_apply]
  · intro μ hfinite hrep
    let : IsFiniteMeasure (ENNReal.ofReal ε • dVg u) := by
      rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have heq (ψ : C(Sphere n, ℝ)) :
        (∫ θ, ψ θ ∂μ) = ∫ θ, ψ θ ∂(ENNReal.ofReal ε • dVg u) := by
      rw [← hrep, hmass, heightIntegral_apply, integral_smul_measure,
        ENNReal.toReal_ofReal hε.le, smul_eq_mul]
    exact le_antisymm (measure_le_of_smoothTests fun ψ _ => (heq ψ).le)
      (measure_le_of_smoothTests fun ψ _ => (heq ψ).ge)
  obtain ⟨hF, hd, _⟩ := hu.parameter_derivatives hp hg hn (M.closedClass_anti hε.le hs.1) ε
  have hzero : fderiv ℝ F 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hd v).trans (sub_eq_zero.mpr (hmass _))
  have hG : Continuous G := continuous_const.add T.continuous
  refine no_positivePlane_of_boundary (isClosed_obstacles hc) hG hF hzero ?_ ?_ v
  · filter_upwards [ht] with x hx
    intro hfront
    change -B (s + T x) ≤ -B (s + T 0)
    rw [map_zero, add_zero]
    exact neg_le_neg (boundary_minimum_le hm hfront (R.edge hc _ hx hfront))
  · filter_upwards [self_mem_nhdsWithin] with r hpos
    dsimp only [G, T]
    rw [smul_neg, map_neg, map_smul, hu.parameterMap_time, ← sub_eq_add_neg]
    exact opposite_shifts hs M.positive hpos

/-- Proposition 8.1 on the uniform closure of the smooth admissible heights.
The output is smooth and strictly admissible at every point. -/
theorem proposition_8_1 {s : C(Sphere n, ℝ)}
    (hs : s ∈ closure (hu.model hp hg hn).admissible)
    (hb : (hu.model hp hg hn).B (dVg u) s < 1) :
    ∃ k ∈ (hu.model hp hg hn).strictClass 0, ∀ θ, k θ < s θ := by
  obtain ⟨c, D, hc, h, _⟩ := model_of_obstacles (obstacle_inputs n) hn u hu p hp hg
  obtain ⟨w, hw, hws⟩ := (hu.heightTheory hp hg hn h).below hs hb
  obtain ⟨r, hr, hgap⟩ := HeightTheory.uniform_gap hws
  let M := hu.model hp hg hn
  have hmin := (M.strictClass_floor M.z_strict).1
  obtain ⟨f, hf, ht, _⟩ := hu.strict_approximation hp hg hn le_rfl hmin hw
  obtain ⟨i, hi⟩ := (ht.eventually (Metric.ball_mem_nhds w hr)).exists
  refine ⟨f i, hf i, fun θ => ?_⟩
  have hd := (ContinuousMap.dist_apply_le_dist (f := f i) (g := w) θ).trans_lt
    (Metric.mem_ball.mp hi)
  rw [Real.dist_eq] at hd
  linarith [hgap θ, (_root_.abs_lt.mp hd).2]

/-- The lowering conclusion of Proposition 8.1 from almost-everywhere
second-order data, without an approximation hypothesis. -/
theorem proposition_8_1_expansion {s : C(Sphere n, ℝ)}
    (hs : ∃ K, AnnularExpansion u s 0 0 K)
    (hb : (hu.model hp hg hn).B (dVg u) s < 1) :
    ∃ k ∈ (hu.model hp hg hn).strictClass 0, ∀ θ, k θ < s θ := by
  let M := hu.model hp hg hn
  exact hu.proposition_8_1 hp hg hn
    ((hu.closed_iff_expansion hp hg hn le_rfl (M.strictClass_floor M.z_strict).1 s).mpr hs) hb

/-- Proposition 9.1 with the geometric hypotheses, the largest root, and
the explicit error coefficient. All variation and projection inputs have been supplied. -/
theorem proposition_9_1 {α β δ ρ : ℝ}
    (hα : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α)
    (hab : α < β) (hβ : β < 1) (hδ : 0 ≤ δ)
    (a : C(Sphere n, ℝ)) (Q : C(Sphere n, Space (n+1)))
    (ho : hu.ObserverGeometry p a Q β δ)
    (hρ : 0 < ρ) (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ))
    {ι : Type} [Fintype ι] [Nonempty ι] (θ : ι → Sphere n) :
    (∫ ω : Sphere n, ⨆ i, capFraction n
      (Real.cosh ρ * a (θ i) - ⟪Real.sinh ρ • ω.val, Q (θ i)⟫) ∂area n) / (area n).real univ ≤
      (hu.model hp hg hn).smoothCost (dVg u) a +
        ((2 : ℝ) ^ (2 * n + 2) / (1 - α) * (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2)) *
          δ / ((n : ℝ) + 1) * (Real.cosh ρ - 1) := by
  obtain ⟨P, hA, hB, ht⟩ :=
    fixedGeometry_of_model (model_of_obstacles (obstacle_inputs n)) hn u hu p hp hg
  have ha : a ∈ (hu.model hp hg hn).admissible := by
    refine (hu.model hp hg hn).strictClass_subset 0 ⟨ho.smooth, fun x => ?_⟩
    exact RegularSupport.strict_of_form hu (hu.basisAt x) (norm_eq_of_mem_sphere x)
      ho.smooth hα hab (ho.second x) _
  rw [← hB a ha]
  have hκ (ω : Sphere n) : κ (Real.sinh ρ • ω.val) = Real.cosh ρ := by
    apply κ_boundary
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.sinh_pos_iff.mpr hρ)]
  have hsoft := soft_comparison (by omega) hρ hab hβ hδ hallow P.toHeights (hA ha) ho.norm
    (P.trial_conditions (ht α β δ hα hab hβ hδ a Q ho)) θ
  simp only [softAverage, obstacle, hκ, Lift.errorCoefficient] at hsoft
  refine hsoft.trans_eq (congrArg (fun z => P.B a + z) ?_)
  ring

end StrictSupport

/-- Lemma 10.1 directly from the comparison in the fixed geometry.
This derivation does not invoke the finite-contraction theorem. -/
theorem lemma_10_1 (hn : 2 ≤ n) (f : Sphere n → Sphere n)
    (hf : SmoothOnSphere f) (hl : LipschitzWith 1 f)
    (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Sphere n) (h : ι → ℝ)
    (hh : ∀ i, h i ∈ Ioo (-1 : ℝ) 1) :
    area n (⋃ i, openCap (f (p i)) (h i)) ≤ area n (⋃ i, openCap (p i) (h i)) := by
  have hn' : 0 < n := by omega
  have hfix := fixedGeometry_of_model (model_of_obstacles (StrictSupport.obstacle_inputs n))
  have hv := variationalInputs_of_analyticInputs (analyticInputs_of_fixedGeometry hn hfix)
  have hc := liftComparison_of_localComparison hn' (localComparison_of_variationalInputs hn' hv)
  exact smoothUnion_of_supportComparison (supportComparison_of_liftComparison hn' hc)
    f hf hl ι p h hh

end KneserPoulsen

/-- info: 'KneserPoulsen.StrictSupport.contact_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.contact_measure

/-- info: 'KneserPoulsen.StrictSupport.proposition_6_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.proposition_6_1

/-- info: 'KneserPoulsen.StrictSupport.obstacle_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.obstacle_inputs

/-- info: 'KneserPoulsen.StrictSupport.norm_at_positive_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.norm_at_positive_density

/-- info: 'KneserPoulsen.StrictSupport.lemma_8_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.lemma_8_3

/-- info: 'KneserPoulsen.StrictSupport.boundary_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.boundary_comparison

/-- info: 'KneserPoulsen.StrictSupport.lemma_8_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.lemma_8_4

/-- info: 'KneserPoulsen.StrictSupport.proposition_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.proposition_8_1

/-- info: 'KneserPoulsen.StrictSupport.proposition_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.proposition_9_1

/-- info: 'KneserPoulsen.lemma_10_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_10_1

/-- info: 'KneserPoulsen.StrictSupport.proposition_6_1_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.proposition_6_1_expansion

/-- info: 'KneserPoulsen.StrictSupport.compact_and_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.compact_and_greatest

/-- info: 'KneserPoulsen.StrictSupport.approximation_and_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.approximation_and_order

/-- info: 'KneserPoulsen.StrictSupport.proposition_8_1_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.proposition_8_1_expansion
