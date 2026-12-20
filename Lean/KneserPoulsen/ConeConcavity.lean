module

public import KneserPoulsen.ChangeDirection
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Gårding's inequality and concavity on the closed cone

Apply the arithmetic-geometric mean inequality to the two complementary
fractions of every linear factor. This gives superadditivity directly
without differentiating a root at zero.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Garding

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {m : ℕ} {P : E → ℝ} {e v x y : E}

omit [TopologicalSpace E] in
theorem product_complements (hm : 0 < m) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, u i + v i = 1) :
    (∏ i, u i) ^ (m : ℝ)⁻¹ + (∏ i, v i) ^ (m : ℝ)⁻¹ ≤ 1 := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn]
  have ha (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ (m : ℝ)⁻¹ ≤ ∑ i, (m : ℝ)⁻¹ * f i := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun _ _ => by positivity)
      hw (fun i _ => hf i)
  refine (add_le_add (ha u hu) (ha v hv)).trans_eq ?_
  simp_rw [← Finset.sum_add_distrib, ← mul_add, hs, mul_one, hw]

theorem product_bound (hm : 0 < m) {r : Fin m → ℝ} (hr : ∀ i, r i ≤ 0) :
    (∏ i, (0 - r i)) ^ (m : ℝ)⁻¹ + 1 ≤ (∏ i, (1 - r i)) ^ (m : ℝ)⁻¹ := by
  have hx (i : Fin m) := sub_nonneg.mpr (hr i)
  have hy (i : Fin m) := sub_pos.mpr ((hr i).trans_lt one_pos)
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => hy i)
  have ht := product_complements hm (fun i => (0 - r i) / (1 - r i))
    (fun i => 1 / (1 - r i)) (fun i => div_nonneg (hx i) (hy i).le)
    (fun i => div_nonneg one_pos.le (hy i).le)
    (fun i => by rw [← add_div, sub_add_eq_add_sub, zero_add, div_self (hy i).ne'])
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
    Real.div_rpow (Finset.prod_nonneg fun i _ => hx i) hp.le,
    Real.div_rpow one_pos.le hp.le, Real.one_rpow, ← add_div,
    div_le_iff₀ (Real.rpow_pos_of_pos hp _), one_mul] at ht
  exact ht

theorem Direction.root_homogeneous (h : Direction m P e) (hm : 0 < m)
    (hx : x ∈ cone P e) {a : ℝ} (ha : 0 ≤ a) :
    P (a • x) ^ (m : ℝ)⁻¹ = a * P x ^ (m : ℝ)⁻¹ := by
  rw [h.homogeneous, Real.mul_rpow (pow_nonneg ha _) (h.nonneg hx),
    Real.pow_rpow_inv_natCast ha hm.ne']

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem Direction.superadditive_strict (h : Direction m P e) (hm : 0 < m)
    (hx : x ∈ cone P e) (hy : y ∈ strict P e) :
    P x ^ (m : ℝ)⁻¹ + P y ^ (m : ℝ)⁻¹ ≤ P (x + y) ^ (m : ℝ)⁻¹ := by
  have h' := h.change hy
  obtain ⟨p, hp, hd, hs, he⟩ := h'.roots x
  obtain ⟨r, _, rfl⟩ := RealRoots.tuple_exists hp hd hs
  simp_rw [RealRoots.product_eval] at he
  rw [h.same_cone hy] at hx
  have hr := (h'.mem_cone_iff he).mp hx
  have hu := he 0
  have hv := he 1
  rw [zero_smul, add_zero] at hu
  rw [one_smul] at hv
  rw [hu, hv, Real.mul_rpow h'.positive.le
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hr i)),
    Real.mul_rpow h'.positive.le
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((hr i).trans zero_le_one))]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left (product_bound hm hr)
    (Real.rpow_nonneg h'.positive.le (m : ℝ)⁻¹)

theorem Direction.superadditive (h : Direction m P e) (hm : 0 < m)
    (hx : x ∈ cone P e) (hy : y ∈ cone P e) :
    P x ^ (m : ℝ)⁻¹ + P y ^ (m : ℝ)⁻¹ ≤ P (x + y) ^ (m : ℝ)⁻¹ := by
  have hc : Continuous fun z => P z ^ (m : ℝ)⁻¹ :=
    h.continuous.rpow_const fun _ => Or.inr (by positivity)
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add ((hc.tendsto y).comp (shift_tendsto y e)))
    ((hc.tendsto (x + y)).comp (tendsto_const_nhds.add (shift_tendsto y e)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.superadditive_strict hm hx (shift_strict hy ht)

theorem Direction.concave (h : Direction m P e) (hm : 0 < m) :
    ConcaveOn ℝ (cone P e) (fun x => P x ^ (m : ℝ)⁻¹) := by
  refine ⟨h.convex, ?_⟩
  intro x hx y hy a b ha hb _
  simpa only [h.root_homogeneous hm hx ha, h.root_homogeneous hm hy hb, smul_eq_mul] using
    h.superadditive hm (h.scale hx ha) (h.scale hy hb)

end KneserPoulsen.Garding
