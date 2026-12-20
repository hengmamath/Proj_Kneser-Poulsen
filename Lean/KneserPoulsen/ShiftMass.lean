module

public import KneserPoulsen.ShiftDensity
public import KneserPoulsen.StrictMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §7.2. A common positive shift

Choose a tail on the ray through z independently of s. A mean value
argument finds a possibly different intermediate point for every s.
The comparison of the densities moves the bound to the common endpoint.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace KneserPoulsen

variable {n : ℕ}

theorem capFraction_pos (hn : 0 < n) (x : ℝ) : 0 < capFraction n x := by
  refine div_pos ?_ (capDensity_mass_pos hn)
  rw [integral_pos_iff_support_of_nonneg (fun t => (capDensity_pos n t).le)
    (capDensity_integrable hn).integrableOn,
    show Function.support (capDensity n) = univ from
      eq_univ_of_forall (fun t => (capDensity_pos n t).ne'),
    Measure.restrict_apply_univ, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

structure ShiftMass (A : Set C(Sphere n, ℝ)) (B mass : C(Sphere n, ℝ) → ℝ)
    (z : C(Sphere n, ℝ)) extends ShiftDensity A mass z where
  shift : ∀ s ∈ A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ A
  order : ∀ s ∈ A, ∀ w ∈ A, (∀ θ, s θ ≤ w θ) → B w ≤ B s
  derivative : ∀ s ∈ A, HasDerivAt (fun r : ℝ => B (s + r • z)) (-(mass s)) 0
  tail : ∀ u : ℝ, 0 ≤ u → B (z + u • z) = ∫ r in Ioi u, mass (z + r • z)

namespace ShiftMass

variable {A : Set C(Sphere n, ℝ)} {B mass : C(Sphere n, ℝ) → ℝ}
  {z s : C(Sphere n, ℝ)} (P : ShiftMass A B mass z)

theorem drop_bound (hs : s ∈ A) {t : ℝ} (ht : 0 < t) :
    B s - B (s + t • z) ≤ t * (1 + t * P.L) ^ (2 * n + 1) * mass (s + t • z) := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun u : ℝ => B (s + u • z)) (-mass (s + r • z)) r :=
    hasDerivAt_shift (P.derivative _ (P.shift _ hs _ hr))
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => B (s + r • z))
    (fun r => -mass (s + r • z)) ht
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => hd _ hr.1.le)
  simp only [zero_smul, add_zero, sub_zero] at he
  rw [eq_div_iff ht.ne'] at he
  rw [mul_assoc]
  exact (show B s - B (s + t • z) = t * mass (s + r • z) by linarith).trans_le
    (mul_le_mul_of_nonneg_left (P.bound hs hr.1.le hr.2.le) ht.le)

include P in
theorem small_tail (c : ℝ) (hc : 0 < c) :
    ∃ u : ℝ, 0 < u ∧ B (z + u • z) < c := by
  have h : Tendsto (fun u : ℝ => ∫ r in Ioi u, mass (z + r • z)) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨u, hu, hu'⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hc))).exists
  exact ⟨u, hu, (P.tail u hu.le).trans_lt hu'⟩

include P in
theorem shallow (hn : 0 < n) (hz : ∀ θ, 0 < z θ) (hzA : z ∈ A)
    (hcap : ∀ s ∈ A, ∀ θ, capFraction n (s θ) ≤ B s) (M : ℝ) :
    ∃ t m : ℝ, 0 < t ∧ 0 < m ∧ ∀ s ∈ A, (∀ θ, M ≤ s θ) →
      (∃ θ, s θ ≤ z θ) → m ≤ mass (s + t • z) := by
  have : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨θ₀, _, h₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty z.continuous.continuousOn
  let K := (|M| + 1) / z θ₀
  have hK : 0 < K := div_pos (by positivity) (hz _)
  have hlow (θ) : -M ≤ K * z θ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h₀ (mem_univ θ)) hK.le)
    rw [show K * z θ₀ = |M| + 1 from div_mul_cancel₀ _ (hz θ₀).ne']
    linarith [neg_le_abs M]
  let c := capFraction n ‖z‖
  have hc : 0 < c := capFraction_pos hn _
  obtain ⟨u, hu, hub⟩ := P.small_tail _ (half_pos hc)
  let t := 1 + u + K
  have ht : 0 < t := by unfold t; positivity
  have hL := P.nonneg
  have hp : 0 < t * (1 + t * P.L) ^ (2 * n + 1) := by positivity
  refine ⟨t, (c / 2) / (t * (1 + t * P.L) ^ (2 * n + 1)), ht,
    div_pos (half_pos hc) hp, ?_⟩
  rintro s hs hM ⟨θ, hθ⟩
  have hle : B (s + t • z) ≤ B (z + u • z) := by
    refine P.order _ (P.shift _ hzA _ hu.le) _ (P.shift _ hs _ ht.le) fun x => ?_
    change z x + u * z x ≤ s x + (1 + u + K) * z x
    linarith [hlow x, hM x]
  have hc' : c ≤ B s := by
    have hnz := z.norm_coe_le_norm θ
    rw [Real.norm_eq_abs] at hnz
    exact (capFraction_antitone hn (hθ.trans ((le_abs_self _).trans hnz))).trans (hcap s hs θ)
  rw [div_le_iff₀ hp, mul_comm (mass _)]
  exact (show c / 2 ≤ B s - B (s + t • z) by linarith).trans (P.drop_bound hs ht)

end ShiftMass
end KneserPoulsen
