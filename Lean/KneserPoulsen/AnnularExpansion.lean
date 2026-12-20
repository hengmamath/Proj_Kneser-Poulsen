module

public import KneserPoulsen.ProxExpansion
public import KneserPoulsen.KernelLimit

/-!
§§5–6. Almost-everywhere second-order constraints for the degree-two lift.
We first allow every positive loss in the relaxation. With a strict lower
competitor, the loss can be removed at the original relaxation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

open Radial Flat

namespace StrictSupport

variable {n : ℕ}
variable {u : Space (n+1) → ℝ} {p : Space (n+1)}

open Asymptotics in
/-- A quadratic lower bound and a genuine almost-everywhere second-order
expansion on the annulus, with the second-order constraint at relaxation t in every
orthonormal frame. The remainder is two-sided and the same null set works
for all frames. -/
structure AnnularExpansion (u : Space (n+1) → ℝ) (s : C(Sphere n,ℝ)) (ε t K : ℝ) : Prop where
  lower : LowerBound (liftTwo u s) K
  almost : ∀ᵐ x ∂(volume : Measure (Space (n+1))), ‖x‖ ∈ Ioo (1:ℝ) 2 →
    ∃ (q : Space (n+1)) (Z : Space (n+1) →L[ℝ] Space (n+1)),
      ‖q‖ ≤ K * ‖x‖ ∧
      ((fun z => liftTwo u s z - quadraticTest x (liftTwo u s x) q Z z)
        =o[𝓝 x] (fun z => ‖z-x‖ ^ 2)) ∧
      Z x = q ∧ (∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) ∧
      ∀ D : Frame u (direction x).val,
        relaxJet (D.sliceJet (liftTwo u s x / ‖x‖^2) (‖x‖⁻¹ • q) Z) t ∈
          admissibleJets D.frame (massConstant n * D.second.det) ε

theorem AnnularExpansion.control {s : C(Sphere n, ℝ)} {ε t K : ℝ}
    (h : AnnularExpansion u s ε t K) : AnnularControl u s ε t K := by
  refine ⟨h.lower, ?_⟩
  filter_upwards [h.almost] with x hx hr
  obtain ⟨q, Z, hq, he, hz⟩ := hx hr
  exact ⟨q, Z, hq, lowerTests_of_expansion he, hz⟩

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

/-- Starting far enough inside the admissible branch, take finitely many
steps of the uniform rollback size. This works even at density floor zero. -/
theorem admissible_of_all_shifts {ε : ℝ} (hε : 0 ≤ ε) (x : Sphere n) (v : HeightJet n)
    (hd : let M := hu.model hp hg hn
      ∀ t : ℝ, 0 ≤ t → ε ≤ jetDensity (M.frame x) (M.γ x) (relaxJet v t)) :
    v ∈ admissibleJets ((hu.model hp hg hn).frame x) ((hu.model hp hg hn).γ x) ε := by
  let M := hu.model hp hg hn
  have hf := hu.regular_frames hp hg hn
  obtain ⟨b, hb, hr⟩ := M.exists_rollback hf
  obtain ⟨a, _, ha⟩ := large_shift hn (hf.unit x) (M.factor x) hε v 0
  obtain ⟨k, hk⟩ := exists_nat_gt (a / b)
  have h := relaxJet_mono hn (hf.unit x) (M.factor x) hε ha ((div_lt_iff₀ hb).mp hk).le
  clear hk
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (hr x ε hε _ b ⟨hb.le, le_rfl⟩ ?_ (hd _ (by positivity)))
    rw [Nat.cast_succ, add_mul, one_mul] at h
    simpa only [relaxJet, add_smul, add_assoc] using h

/-- Take all right limits using only a countable sequence of relaxations.
One null set then suffices for every larger shift. -/
theorem GraphFamily.sign_from_right {ε b t : ℝ} (G : GraphFamily hu hp hg hn ε b)
    (ht : t < b) {s : C(Sphere n, ℝ)} (hs : ∀ d > t, s ∈ G.domain d) :
    ∀ᵐ y ∂Annulus.base n, ∀ d ≥ t, 0 ≤ G.density d s y := by
  obtain ⟨f, _, hf, hl⟩ := exists_seq_strictAnti_tendsto' ht
  have h := ae_all_iff.mpr fun i => G.sign (hf i).2.le (hs _ (hf i).1)
  filter_upwards [h] with y hy d hd
  rcases hd.eq_or_lt with rfl | hd
  · exact ge_of_tendsto' (((G.continuous_shift s y).tendsto _).comp hl) (fun i => (hy i).1)
  obtain ⟨i, hi⟩ := (hl.eventually_lt_const hd).exists
  exact (hy i).1.trans ((hy i).2 _ hi.le)

/-- The expansion criterion at t is exactly approximation by smooth heights
at every larger relaxation. This includes the zero density floor. -/
theorem expansion_iff_right {ε t : ℝ} (hε : 0 ≤ ε) (s : C(Sphere n, ℝ)) :
    (∃ K, AnnularExpansion u s ε t K) ↔
      ∀ d > t, s ∈ (hu.model hp hg hn).relaxedClass ε d := by
  refine ⟨fun ⟨_, h⟩ _ hd => hu.annular_relaxed hp hg hn hε h.control hd, fun hs => ?_⟩
  let G := hu.family hp hg hn hε (t+1) (‖s‖ + 1)
  have hm' (d) (h : t < d) : s ∈ G.domain d := G.mem (hs _ h) (lt_add_one _)
  have hm := hm' _ (lt_add_one t)
  refine ⟨3 / G.δ, (G.proximal hm).lower_bound (G.surjective hm), ?_⟩
  filter_upwards [G.regular_image hm (G.sign_from_right hu hp hg hn (lt_add_one t) hm')] with x hx hr
  obtain ⟨y, rfl, hy, hdet, hsign⟩ := hx hr
  let A := fderiv ℝ (G.P s) y
  let e := A.toLinearMap.equivOfDetNeZero hdet
  let B := e.symm.toContinuousLinearMap
  have hi (v) : A (B v) = v := e.apply_symm_apply v
  have hi' (v) : B (A v) = v := e.symm_apply_apply v
  have ha : HasFDerivAt (G.P s) A y := hy.hasFDerivAt
  have hsym := (G.proximal hm).symmetric ha
  have hZ := G.inverse_hessian_symmetric (inverse_symm hsym hi)
  have hexp := (G.proximal hm).second_order (G.surjective hm) ha hi hi'
  rw [← G.test_eq hm] at hexp
  refine ⟨_, _, (G.proximal hm).slope_bound y, hexp, ?_, hZ, ?_⟩
  · have he' := (G.homogeneous hm).euler hy
    rw [ha.fderiv] at he'
    change G.δ⁻¹ • (B (G.P s y) - G.P s y) = _
    rw [show B (G.P s y) = y from (congrArg B he'.symm).trans (hi' y)]
    rfl
  have hd : 0 < A.det := lt_of_le_of_ne (det_nonnegative ((G.proximal hm).nonnegative ha))
    hdet.symm
  have hden (d : ℝ) (hd' : 0 ≤ d) : ε ≤ G.testDensity s y B (t+d) := by
    have h := hsign (t+d) (le_add_of_nonneg_right hd')
    rw [GraphFamily.density, ha.fderiv, G.integrand_inverse hsym hi] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right h (G.factor_pos.mpr hr)) hd)
  intro D
  have hρ := zero_lt_one.trans hr.1
  have hv := hu.liftTwo_unit hρ s (G.point s y)
  rw [G.radial] at hv
  rw [hv, mul_div_cancel_left₀ _ (pow_ne_zero _ hρ.ne')]
  apply Frame.slice_change hu (G.point s y) (hu.basisAt _) D hZ ((hu.model hp hg hn).factor _)
  apply hu.admissible_of_all_shifts hp hg hn hε (G.point s y) (relaxJet (G.testJet s y B) t)
  dsimp only
  intro d hd'
  simpa only [GraphFamily.testDensity, relaxJet, add_smul, add_assoc] using hden d hd'

/-- With a strict lower barrier there is no loss in the approximation. -/
theorem expansion_iff_of_barrier {ε t : ℝ} (hε : 0 ≤ ε)
    (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (s : C(Sphere n, ℝ)) :
    (∃ K, AnnularExpansion u s ε t K) ↔ s ∈ (hu.model hp hg hn).relaxedClass ε t := by
  rw [hu.expansion_iff_right hp hg hn hε]
  exact ⟨(hu.model hp hg hn).relaxed_right_of_barrier (hu.regular_frames hp hg hn)
    (hu.model_linear hp hg hn) hε hbar, fun hs _ hd =>
      (hu.model hp hg hn).relaxedClass_mono (hu.model_frame_unit hp hg hn) hε hd.le hs⟩

/-- The unrelaxed classes in §§7–9 can be characterized by almost-everywhere
second-order expansions throughout the allowed range of ε. -/
theorem closed_iff_expansion {ε : ℝ} (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (s : C(Sphere n, ℝ)) :
    s ∈ (hu.model hp hg hn).closedClass ε ↔ ∃ K, AnnularExpansion u s ε 0 K := by
  obtain ⟨η, hη, hz⟩ := hu.z_margin hp hg hn hε he
  rw [← SmoothShifts.relaxedClass_zero]
  exact (hu.expansion_iff_of_barrier hp hg hn hε
    ⟨-η, neg_neg_of_pos hη, _, subset_closure hz⟩ s).symm

/-- In particular the limiting lower tests used in the proof are sufficient
to recover the full expansion on a set of full measure. -/
theorem closed_iff_annular {ε : ℝ} (hε : 0 ≤ ε)
    (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (s : C(Sphere n, ℝ)) :
    s ∈ (hu.model hp hg hn).closedClass ε ↔ ∃ K, AnnularControl u s ε 0 K := by
  refine ⟨fun hs => ?_, fun ⟨_, h⟩ => hu.annular_closed hp hg hn hε he h⟩
  obtain ⟨K, hK⟩ := (hu.closed_iff_expansion hp hg hn hε he s).mp hs
  exact ⟨K, hK.control⟩

end StrictSupport
end KneserPoulsen
