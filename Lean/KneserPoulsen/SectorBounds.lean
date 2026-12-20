module

public import KneserPoulsen.ConeVolume
public import KneserPoulsen.SmallCaps
import Mathlib.Tactic.Linarith

/-! # §11.2. Pointwise membership and a uniform bound for the pulled sectors -/

public section
open Filter Metric Set NormedSpace WithLp
open scoped Topology

namespace KneserPoulsen.Flat

variable {n : ℕ} {ε t : ℝ} {x : Space n}

theorem lift_pos_smul (ht : 0 < t) (ε : ℝ) (x : Space n) :
    lift ε t x = t • lift ε 1 (t⁻¹ • x) := by
  unfold lift
  rw [← map_smul, ← toLp_smul]
  congr 2
  exact Prod.ext (by simp) (by simp [smul_comm t ε, smul_inv_smul₀ ht.ne'])

theorem mem_pulledSector_pos (ht : 0 < t) (s : Set (Sphere n)) :
    (t, x) ∈ pulledSector ε s ↔ ‖lift ε t x‖ < 1 ∧ chart ε (t⁻¹ • x) ∈ s := by
  have hp := lt_of_lt_of_le (abs_pos.mpr ht.ne') (lift_norm_bound ε t x)
  change lift ε t x ∈ sector s ↔ _
  rw [mem_sector, mem_Ioo, and_iff_right hp]
  have heq : NormedSpace.normalize (lift ε t x) = (chart ε (t⁻¹ • x)).val := by
    rw [lift_pos_smul ht, normalize_smul_of_pos ht]
    rfl
  rw [heq]
  exact and_congr_right' (Subtype.val_injective.mem_set_image)

private theorem pole_coord (ε : ℝ) :
    (frame n).symm (chart ε (0 : Space n)).val = toLp 2 (1, 0) := by
  have h : ‖lift ε 1 (0 : Space n)‖ = 1 := by
    rw [lift, smul_zero, (frame n).norm_map, norm_toLp_fst, norm_one]
  simp only [chart, normalize_eq_self_of_norm_eq_one h]
  simp [lift]

/-- Uniform boundedness uses the entire union. It therefore also works for
the intersection of a nonempty family and does not require a positive radius. -/
theorem pulledSector_bound {R : ℝ} (hε : 0 < ε) (hR : ε * R < 1)
    {s : Set (Sphere n)} (hnear : ∀ y ∈ s, dist y (chart ε 0) ≤ ε * R)
    (h : (t, x) ∈ pulledSector ε s) : t ∈ Ioo (0 : ℝ) 1 ∧ ‖x‖ ≤ R := by
  have ht' := (lift_norm_bound ε t x).trans_lt (mem_sector.mp
    (show lift ε t x ∈ sector s from h)).1.2
  change lift ε t x ∈ sector s at h
  obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, heq⟩ := h
  change a • y.val = lift ε t x at heq
  have hc : a • (frame n).symm y.val = toLp 2 (t, ε • x) := by
    rw [← map_smul, heq, lift, LinearIsometryEquiv.symm_apply_apply]
  have hd : dist ((frame n).symm y.val) (toLp 2 (1, 0)) ≤ ε * R := by
    rw [← pole_coord ε, (frame n).symm.isometry.dist_eq]
    exact hnear y hy
  have hf := (dist_fst_le _ _).trans_lt (hd.trans_lt hR)
  have hs := (dist_snd_le _ _).trans hd
  change dist ((frame n).symm y.val).fst (1 : ℝ) < 1 at hf
  change dist ((frame n).symm y.val).snd 0 ≤ ε * R at hs
  rw [Real.dist_eq, abs_lt] at hf
  rw [dist_zero_right] at hs
  have he := congrArg WithLp.fst hc
  change a * ((frame n).symm y.val).fst = t at he
  have he' := congrArg WithLp.snd hc
  change a • ((frame n).symm y.val).snd = ε • x at he'
  refine ⟨⟨he ▸ mul_pos ha.1 (by linarith [hf.1]), (le_abs_self _).trans_lt ht'⟩, ?_⟩
  apply (mul_le_mul_iff_right₀ hε).mp
  calc
    ε * ‖x‖ = ‖ε • x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    _ = a * ‖((frame n).symm y.val).snd‖ := by
      rw [← he', norm_smul, Real.norm_eq_abs, abs_of_pos ha.1]
    _ ≤ ‖((frame n).symm y.val).snd‖ := mul_le_of_le_one_left (norm_nonneg _) ha.2.le
    _ ≤ ε * R := hs

theorem smallCaps_near {ι : Type} {p : ι → Space n} {r : ι → ℝ}
    {R : ℝ} (hR : ∀ i, r i + ‖p i‖ ≤ R) (hε : 0 < ε) :
    ∀ y ∈ ⋃ i, smallCaps p r ε i, dist y (chart ε 0) ≤ ε * R := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  calc
    dist y (chart ε 0) ≤ dist y (chart ε (p i)) + dist (chart ε (p i)) (chart ε 0) :=
      dist_triangle _ _ _
    _ ≤ ε * r i + ε * dist (p i) 0 := add_le_add (mem_closedBall.mp hi) (chart_dist_le hε _ _)
    _ ≤ ε * R := by
      rw [dist_zero_right, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hR i) hε.le

end KneserPoulsen.Flat
