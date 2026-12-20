module

public import KneserPoulsen.PositiveShift
public import KneserPoulsen.ShiftMass

/-!
# From the matrix estimates to the smooth data of Section 7.2

The jet map is used on smooth functions only. Its components are computed
in orthonormal frames which may vary discontinuously with position.
Only the scalar invariants are required to be continuous on the sphere.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

structure SmoothShifts (n : ℕ) where
  dimension : 2 ≤ n
  z : C(Sphere n, ℝ)
  positive : ∀ p, 0 < z p
  smooth : Set C(Sphere n, ℝ)
  z_smooth : z ∈ smooth
  translate : ∀ s ∈ smooth, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ smooth
  frame : Sphere n → Matrix (Fin n) (Fin n) ℝ
  γ : Sphere n → ℝ
  factor : ∀ p, 0 < γ p
  jet : C(Sphere n, ℝ) → Sphere n → HeightJet n
  shift_jet : ∀ s ∈ smooth, ∀ r : ℝ, 0 ≤ r → ∀ p, jet (s + r • z) p = jet s p + r • jet z p
  ambient : ∀ p, jetMatrix (frame p) (jet z p) = jetLength (jet z p).1 • (identityDirection n).1
  continuous_length : Continuous (fun p => jetLength (jet z p).1)
  continuous_density : ∀ s ∈ smooth, Continuous (fun p => jetDensity (frame p) (γ p) (jet s p))

namespace SmoothShifts

variable (P : SmoothShifts n) {s : C(Sphere n, ℝ)} {r : ℝ}

def admissible : Set C(Sphere n, ℝ) :=
  {s | s ∈ P.smooth ∧ ∀ p, P.jet s p ∈ admissibleJets (P.frame p) (P.γ p) 0}

theorem z_mem : P.z ∈ P.admissible :=
  ⟨P.z_smooth, fun p => strictJets_subset _ _ _
    (ambient_strict P.dimension _ (P.ambient p))⟩

theorem shift (hs : s ∈ P.admissible) (hr : 0 ≤ r) : s + r • P.z ∈ P.admissible := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa
  refine ⟨P.translate s hs.1 _ hr.le, fun p => ?_⟩
  rw [P.shift_jet s hs.1 r hr.le]
  exact strictJets_subset _ _ _ (strict_ambient_shift P.dimension (hs.2 p) (P.ambient p) hr)

theorem shift_closure (hs : s ∈ closure P.admissible) (hr : 0 ≤ r) :
    s + r • P.z ∈ closure P.admissible := by
  have hf : Continuous (fun u : C(Sphere n, ℝ) => u + r • P.z) := continuous_id.add continuous_const
  exact MapsTo.closure (fun _ h => P.shift h hr) hf hs

def density (s : C(Sphere n, ℝ)) (p : Sphere n) : ℝ :=
  P.z p * jetDensity (P.frame p) (P.γ p) (P.jet s p)

def numerator (s : C(Sphere n, ℝ)) (p : Sphere n) : ℝ :=
  (P.z p * P.γ p) * matrixForm n (jetPair (P.frame p) (P.jet s p))

theorem density_eq (s : C(Sphere n, ℝ)) (p : Sphere n) :
    P.density s p = P.numerator s p / (jetLength (P.jet s p).1) ^ (2*n+1) := by
  rw [density, jetDensity, numerator, div_mul_eq_mul_div, ← mul_div_assoc, mul_assoc]

theorem density_nonneg (hs : s ∈ P.admissible) (p : Sphere n) : 0 ≤ P.density s p :=
  mul_nonneg (P.positive p).le (jetDensity_bounds P.dimension (P.factor p) le_rfl (hs.2 p)).1

theorem shifted_length (hs : s ∈ P.admissible) (hr : 0 ≤ r) (hrt : r ≤ t) (p : Sphere n) :
    jetLength (P.jet (s + t • P.z) p).1 ≤
      jetLength (P.jet (s + r • P.z) p).1 + (t-r) * jetLength (P.jet P.z p).1 := by
  have he : s + t • P.z = (s + r • P.z) + (t-r) • P.z := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [he, P.shift_jet _ (P.shift hs hr).1 _ (sub_nonneg.mpr hrt), Prod.fst_add, Prod.smul_fst]
  have h := (abs_le.mp (jetLength_shift_le (P.jet (s + r • P.z) p).1
    (P.jet P.z p).1 (sub_nonneg.mpr hrt))).2
  linarith

theorem numerator_nonneg (hs : s ∈ P.admissible) (p : Sphere n) : 0 ≤ P.numerator s p :=
  mul_nonneg (mul_pos (P.positive p) (P.factor p)).le
    ((matrixForm_direction le_rfl).nonneg (zeroFloor_iff.mp (hs.2 p)))

theorem numerator_mono (hs : s ∈ P.admissible) (hr : 0 ≤ r) (hrt : r ≤ t) (p : Sphere n) :
    P.numerator (s + r • P.z) p ≤ P.numerator (s + t • P.z) p := by
  have he : s + t • P.z = (s + r • P.z) + (t-r) • P.z := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [he, numerator, numerator, P.shift_jet _ (P.shift hs hr).1 _ (sub_nonneg.mpr hrt)]
  exact mul_le_mul_of_nonneg_left (numerator_shift P.dimension
    ((P.shift hs hr).2 p) (P.ambient p) (sub_nonneg.mpr hrt)) (mul_pos (P.positive p) (P.factor p)).le

theorem shift_approximation {mass : C(Sphere n, ℝ) → ℝ}
    (hc : ContinuousOn mass (closure P.admissible)) (hs : s ∈ closure P.admissible) :
    ∃ u : ℕ → C(Sphere n, ℝ), (∀ k, u k ∈ P.admissible) ∧
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => mass (u k + t • P.z)) atTop (𝓝 (mass (s + t • P.z))) := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hs
  refine ⟨u, hu, fun t ht => ?_⟩
  have h : Tendsto (fun k => u k + t • P.z) atTop (𝓝[closure P.admissible] (s + t • P.z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.add tendsto_const_nhds,
      Eventually.of_forall fun k => subset_closure (P.shift (hu k) ht)⟩
  exact (hc _ (P.shift_closure hs ht)).tendsto.comp h

def lengthBound : ℝ :=
  ‖(⟨fun p => jetLength (P.jet P.z p).1, P.continuous_length⟩ : C(Sphere n, ℝ))‖

theorem length_le (p : Sphere n) : jetLength (P.jet P.z p).1 ≤ P.lengthBound :=
  (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm
    (⟨_, P.continuous_length⟩ : C(Sphere n, ℝ)) p)

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

theorem integrable_density (hs : s ∈ P.smooth) : Integrable (P.density s) m :=
  (P.z.continuous.mul (P.continuous_density _ hs)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure m] in
/-- This integral is nonnegative for every admissible smooth height.
Subsequent estimates establish convergence along the unbounded ray. -/
theorem B_nonneg (hs : s ∈ P.admissible) :
    0 ≤ ∫ t in Ioi (0 : ℝ), ∫ p, P.density (s + t • P.z) p ∂m := by
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun t ht => integral_nonneg (P.density_nonneg (P.shift hs (le_of_lt ht)))

def toShiftDensity (mass : C(Sphere n, ℝ) → ℝ)
    (hc : ContinuousOn mass (closure P.admissible))
    (hf : ∀ s ∈ P.admissible, mass s = ∫ p, P.density s p ∂m) :
    ShiftDensity (closure P.admissible) mass P.z where
  S := P.admissible
  m := m
  numerator := P.numerator
  d := fun s p => jetLength (P.jet s p).1
  L := P.lengthBound
  nonneg := norm_nonneg _
  d_ge := fun _ _ _ _ _ => jetLength_one_le _
  d_le := fun _ hs _ _ hr hrt p => (P.shifted_length hs hr hrt p).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (P.length_le p) (sub_nonneg.mpr hrt)) _)
  positive := fun _ hs _ hr => P.numerator_nonneg (P.shift hs hr)
  monotone := fun _ hs _ _ hr hrt => P.numerator_mono hs hr hrt
  formula := by
    intro s hs r hr
    dsimp only
    simp_rw [← P.density_eq]
    exact ⟨P.integrable_density m (P.shift hs hr).1, hf _ (P.shift hs hr)⟩
  approximate := fun _ hs => P.shift_approximation hc hs

end SmoothShifts
end KneserPoulsen
