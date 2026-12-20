module

public import KneserPoulsen.FiniteContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §11.2. Shrinking spherical chart

Use the unit direction of (1, εx). Its chord distances are at most ε times
Euclidean distances, and after division by ε they converge to the latter.
This choice allows a calculation by sectors instead of a chart Jacobian.
-/

@[expose] public section
noncomputable section
open Filter Metric NormedSpace WithLp
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.Flat

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Split off a distinguished real coordinate by an orthonormal identification. -/
def frame (n : ℕ) : WithLp 2 (ℝ × Space n) ≃ₗᵢ[ℝ] Space (n+1) :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Space n))).reindex (finCongr (by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Space n)).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin, add_comm]))).repr

def lift (ε t : ℝ) (x : Space n) : Space (n+1) := frame n (toLp 2 (t, ε • x))

theorem lift_continuous (ε : ℝ) :
    Continuous (fun z : ℝ × Space n => lift ε z.1 z.2) :=
  (frame n).continuous.comp ((prod_continuous_toLp 2 ℝ (Space n)).comp
    (continuous_fst.prodMk (continuous_snd.const_smul ε)))

theorem lift_norm_bound (ε t : ℝ) (x : Space n) : |t| ≤ ‖lift ε t x‖ := by
  rw [lift, (frame n).norm_map, ← Real.norm_eq_abs]
  exact norm_fst_le ℝ (toLp 2 (t, ε • x))

theorem one_le_norm_lift (ε : ℝ) (x : Space n) : 1 ≤ ‖lift ε 1 x‖ := by
  simpa only [abs_one] using lift_norm_bound ε 1 x

theorem lift_ne_zero (ε : ℝ) (x : Space n) : lift ε 1 x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_lift ε x))

theorem lift_norm_tendsto (t : ℝ) (x : Space n) :
    Tendsto (fun ε => ‖lift ε t x‖) (𝓝[>] (0 : ℝ)) (𝓝 |t|) := by
  have hc : Continuous (fun ε : ℝ => lift ε t x) :=
    (frame n).continuous.comp ((prod_continuous_toLp 2 ℝ (Space n)).comp
      (continuous_const.prodMk (continuous_id.smul continuous_const)))
  have h : ‖lift 0 t x‖ = |t| := by
    rw [lift, zero_smul, (frame n).norm_map, norm_toLp_fst, Real.norm_eq_abs]
  exact h ▸ hc.norm.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)

def chart (ε : ℝ) (x : Space n) : Sphere n :=
  ⟨normalize (lift ε 1 x), mem_sphere_zero_iff_norm.mpr (norm_normalize (lift_ne_zero ε x))⟩

theorem lift_dist {ε : ℝ} (hε : 0 < ε) (x y : Space n) :
    dist (lift ε 1 x) (lift ε 1 y) = ε * dist x y := by
  rw [lift, lift, (frame n).isometry.dist_eq, prod_dist_eq_of_L2]
  simp only [toLp_fst, toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq dist_nonneg]
  rw [dist_eq_norm_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε, dist_eq_norm_sub]

theorem chart_dist_le {ε : ℝ} (hε : 0 < ε) (x y : Space n) :
    dist (chart ε x) (chart ε y) ≤ ε * dist x y :=
  (normalize_dist_le _ _ (one_le_norm_lift ε x) (one_le_norm_lift ε y)).trans_eq
    (lift_dist hε x y)

theorem chart_snd (ε : ℝ) (x : Space n) :
    ((frame n).symm (chart ε x).val).snd = ε • (‖lift ε 1 x‖⁻¹ • x) := by
  simp only [chart, NormedSpace.normalize, map_smul, lift, LinearIsometryEquiv.symm_apply_apply,
    smul_snd, toLp_snd]
  exact smul_comm _ _ _

theorem chart_dist_lower {ε : ℝ} (hε : 0 < ε) (x y : Space n) :
    dist (‖lift ε 1 x‖⁻¹ • x) (‖lift ε 1 y‖⁻¹ • y) ≤
      dist (chart ε x) (chart ε y) / ε := by
  have h := dist_snd_le ((frame n).symm (chart ε x).val) ((frame n).symm (chart ε y).val)
  rw [chart_snd, chart_snd, (frame n).symm.isometry.dist_eq, dist_eq_norm_sub,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε, ← dist_eq_norm_sub] at h
  rw [le_div_iff₀ hε, mul_comm, Subtype.dist_eq]
  exact h

theorem chart_dist_tendsto (x y : Space n) :
    Tendsto (fun ε => dist (chart ε x) (chart ε y) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (dist x y)) := by
  have ht (v : Space n) :
      Tendsto (fun ε => ‖lift ε 1 v‖⁻¹ • v) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa only [abs_one, inv_one, one_smul] using
      ((lift_norm_tendsto 1 v).inv₀ (by simp)).smul (tendsto_const_nhds (x := v))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((ht x).dist (ht y)) tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using chart_dist_lower hε x y
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (div_le_iff₀ hε).mpr ((chart_dist_le hε x y).trans_eq (mul_comm _ _))

end KneserPoulsen.Flat
