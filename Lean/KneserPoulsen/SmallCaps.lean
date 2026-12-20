module

public import KneserPoulsen.Chart
import Mathlib.Tactic.Linarith

/-! # §11.2. Strictly contract the target and compare small closed caps -/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.Flat

variable {n : ℕ}

/-- A closed cap described by its chordal radius. -/
theorem chord_ball_eq (p : Sphere n) {r : ℝ} (hr : 0 ≤ r) :
    closedBall p r = closedCap p (1 - r ^ 2 / 2) := by
  ext x
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_comm, Subtype.dist_eq,
    dist_eq_norm_sub, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  change 1 ^ 2 - 2 * ⟪p.val, x.val⟫ + 1 ^ 2 ≤ r ^ 2 ↔ 1 - r ^ 2 / 2 ≤ ⟪p.val, x.val⟫
  constructor <;> intro h <;> linarith

theorem eventually_mem_chart_ball (x p : Space n) (r : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), chart ε x ∈ closedBall (chart ε p) (ε * r) ↔
      x ∈ closedBall p r := by
  simp only [mem_closedBall]
  by_cases hr : dist x p ≤ r
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact iff_of_true ((chart_dist_le hε x p).trans (mul_le_mul_of_nonneg_left hr
      (le_of_lt hε))) hr
  · filter_upwards [self_mem_nhdsWithin,
      (chart_dist_tendsto x p).eventually_const_lt (lt_of_not_ge hr)] with ε hε hd
    exact iff_of_false (not_le.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hε).mp hd)) hr

variable {ι : Type} [Fintype ι]

/-- Strictness for unequal inputs and exact equality for repeated inputs. -/
theorem eventually_chart_contraction (p q : ι → Space n)
    (hpq : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, dist (chart ε (c • q i)) (chart ε (c • q j)) ≤
      dist (chart ε (p i)) (chart ε (p j)) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : p i = p j
  · have heq : q i = q j := dist_le_zero.mp (by simpa only [hij, dist_self] using hpq i j)
    exact Eventually.of_forall fun _ => by simp [hij, heq]
  · have hstrict : dist (c • q i) (c • q j) < dist (p i) (p j) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc.1]
      exact (mul_le_mul_of_nonneg_left (hpq i j) hc.1.le).trans_lt
        (mul_lt_of_lt_one_left (dist_pos.mpr hij) hc.2)
    filter_upwards [self_mem_nhdsWithin,
      (chart_dist_tendsto (p i) (p j)).eventually_const_lt hstrict] with ε hε hd
    exact (chart_dist_le hε _ _).trans ((mul_comm _ _).trans_le ((lt_div_iff₀ hε).mp hd).le)

/-- Transplant each closed ball to the sphere. -/
def smallCaps (p : ι → Space n) (r : ι → ℝ) (ε : ℝ) (i : ι) : Set (Sphere n) :=
  closedBall (chart ε (p i)) (ε * r i)

theorem eventually_smallCaps [Nonempty ι] (hb : TheoremB) (hn : 2 ≤ n)
    (p q : ι → Space n) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpq : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      area n (⋃ i, smallCaps (fun j => c • q j) r ε i) ≤ area n (⋃ i, smallCaps p r ε i) ∧
      area n (⋂ i, smallCaps p r ε i) ≤ area n (⋂ i, smallCaps (fun j => c • q j) r ε i) := by
  filter_upwards [self_mem_nhdsWithin, eventually_chart_contraction p q hpq hc] with ε hε hd
  have hm (i : ι) := mul_nonneg (show 0 ≤ ε from le_of_lt hε) (hr i)
  simp only [smallCaps, chord_ball_eq _ (hm _)]
  exact (hb n hn ι (fun i => chart ε (p i)) (fun i => chart ε (c • q i))
    (fun i => 1 - (ε * r i) ^ 2 / 2) (fun i j =>
      (gram_iff_dist _ _ _ _).mpr (hd i j))).2.2

end KneserPoulsen.Flat
