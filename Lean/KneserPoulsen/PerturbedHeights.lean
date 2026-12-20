module

public import KneserPoulsen.DensityDifference

/-!
§5. A forward shift restores admissibility after an arbitrary smooth perturbation.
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

def jetBound (u : C(Sphere n, ℝ)) (K : ℝ) : Prop :=
  ∀ p, jetSize (P.frame p) (P.jet u p) ≤ K

theorem jetBound_exists (hl : P.LinearHeights) (hs : s ∈ P.smooth) :
    ∃ K : ℝ, 0 ≤ K ∧ P.jetBound s K := by
  obtain ⟨S, hc, _, he⟩ := P.compact_representation hl.height (hl.bound _ hs)
  have ht : Continuous (fun x : Ray.Data n => jetSize x.1 x.2.2.1) :=
    ((jetPair_continuous continuous_fst continuous_snd.snd.fst).fst.norm).max
      continuous_snd.snd.fst.fst.norm
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  exact ⟨|K|, abs_nonneg _, fun p =>
    (Real.le_norm_self _).trans ((hK _ (he p)).trans (le_abs_self _))⟩

theorem z_bound : P.jetBound P.z P.lengthBound :=
  fun p => (jetSize_ambient P.dimension (P.ambient p)).trans_le (P.length_le p)

theorem smul_bound (hl : P.LinearHeights) {K : ℝ} (hs : s ∈ P.smooth)
    (hb : P.jetBound s K) (t : ℝ) : P.jetBound (t • s) (|t| * K) := by
  intro p
  have he : P.jet (t • s) p = t • P.jet s p := by
    have hu := hl.jet_line _ hs _ hs (t-1) p
    rw [show s + (t-1) • s = t • s by module,
      show P.jet s p + (t-1) • P.jet s p = t • P.jet s p by module] at hu
    exact hu
  rw [he, jetSize_smul]
  exact mul_le_mul_of_nonneg_left (hb p) (abs_nonneg _)

theorem smul_smooth (hl : P.LinearHeights) (hs : s ∈ P.smooth) (t : ℝ) :
    t • s ∈ P.smooth := by
  rw [← show s + (t-1) • s = t • s by module]
  exact hl.line _ hs _ hs _

theorem add_jet (hl : P.LinearHeights) (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) (p : Sphere n) :
    P.jet (s+w) p = P.jet s p + P.jet w p := by
  simpa only [one_smul] using hl.jet_line _ hs _ hw 1 p

theorem add_smooth (hl : P.LinearHeights) (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) :
    s+w ∈ P.smooth := by
  simpa only [one_smul] using hl.line _ hs _ hw 1

theorem add_identity_after_change {K : ℝ} {x y : symmetricMatrices n × ℝ}
    (hn : 2 ≤ n) (hx : x ∈ Γ n n) (hb : ‖y-x‖ ≤ K) :
    y + (2*K) • identityDirection n ∈ Γ n n := by
  rw [Prod.norm_def] at hb
  have hm : ‖(y-x).1.val‖ + |(y-x).2| ≤ 2*K := by
    rw [two_mul]
    exact add_le_add ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb)
  have h : (2*K) • identityDirection n + (y-x) ∈ Γ n n := bounded_direction_add hn hm
  rw [show y + (2*K) • identityDirection n = x + ((2*K) • identityDirection n + (y-x)) by abel]
  exact (matrixForm_direction le_rfl).add hx h

theorem restore (hl : P.LinearHeights) (hw : w ∈ P.smooth) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ s ∈ P.admissible, s + w + t • P.z ∈ P.strictClass 0 := by
  obtain ⟨K, hK, he⟩ := P.jetBound_exists hl hw
  have hL : 0 ≤ P.lengthBound := norm_nonneg _
  let r := 2 * P.lengthBound * (2*K) + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr.le, ?_⟩
  intro f hf
  have hd := P.add_smooth hl hf.1 hw
  refine ⟨P.translate _ hd _ hr.le, fun p => ?_⟩
  rw [strict_zero_iff, P.shift_jet _ hd _ hr.le, P.add_jet hl hf.1 hw]
  let x := jetPair (P.frame p) (P.jet f p)
  let y := jetPair (P.frame p) (P.jet f p + P.jet w p)
  have hb : ‖y-x‖ ≤ K := (jetPair_change _ _ _).trans (he p)
  have hg := add_identity_after_change P.dimension (zeroFloor_iff.mp (hf.2 p)) hb
  have h := add_mem_interior_Γ le_rfl hg (forward_cone P.dimension (P.jet f p + P.jet w p)
    (P.ambient p) (P.length_le p) (by positivity : 0 ≤ 2*K)
    (show 2 * P.lengthBound * (2*K) < r from lt_add_one _))
  dsimp only [y] at h
  rwa [add_sub_cancel] at h

theorem smooth_eventually_admissible (hl : P.LinearHeights) (hs : s ∈ P.smooth) :
    ∃ t : ℝ, 0 ≤ t ∧ s + t • P.z ∈ P.admissible := by
  obtain ⟨t, ht, he⟩ := P.restore hl hs
  refine ⟨1+t, by positivity, ?_⟩
  rw [show s + (1+t) • P.z = P.z + s + t • P.z by module]
  exact P.strictClass_subset _ (he _ P.z_mem)

end SmoothShifts
end KneserPoulsen
