module

public import KneserPoulsen.RootExchange
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp

/-!
# Homogeneous polynomials and the two root conditions in §2.2

The polynomial hypothesis only uses restrictions to affine lines.
The leading coefficient may vanish in a non-hyperbolic direction.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Garding

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {m : ℕ} {P : E → ℝ} {e v x y : E}

structure Form (m : ℕ) (P : E → ℝ) : Prop where
  continuous : Continuous P
  homogeneous : ∀ (a : ℝ) (x : E), P (a • x) = a ^ m * P x
  line : ∀ x v : E, ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.coeff m = P v ∧
    ∀ t : ℝ, p.eval t = P (x + t • v)

structure Direction (m : ℕ) (P : E → ℝ) (e : E) : Prop extends Form m P where
  positive : 0 < P e
  roots : ∀ x : E, ∃ p : ℝ[X], p.Monic ∧ p.natDegree = m ∧ p.Splits ∧
    ∀ t : ℝ, P (x + t • e) = P e * p.eval t

def cone (P : E → ℝ) (e : E) : Set E := {x | ∀ t : ℝ, 0 < t → 0 < P (x + t • e)}

def strict (P : E → ℝ) (e : E) : Set E := {x | ∀ t : ℝ, 0 ≤ t → 0 < P (x + t • e)}

theorem Form.normalized (h : Form m P) (x : E) (hv : 0 < P v) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = m ∧ ∀ t : ℝ, P (x + t • v) = P v * p.eval t := by
  obtain ⟨p, hd, hc, hp⟩ := h.line x v
  have hd' := (natDegree_C_mul_le (P v)⁻¹ p).trans hd
  have hc' : (C (P v)⁻¹ * p).coeff m = 1 := by
    rw [coeff_C_mul, hc, inv_mul_cancel₀ hv.ne']
  refine ⟨_, monic_of_natDegree_le_of_coeff_eq_one _ hd' hc',
    natDegree_eq_of_le_of_coeff_ne_zero hd' (hc'.trans_ne one_ne_zero), ?_⟩
  intro t
  rw [eval_mul, eval_C, hp, mul_inv_cancel_left₀ hv.ne']

omit [TopologicalSpace E] in
theorem strict_subset : strict P e ⊆ cone P e := fun _ h t ht => h t ht.le

omit [TopologicalSpace E] in
theorem positive (hx : x ∈ strict P e) : 0 < P x := by
  simpa using hx 0 le_rfl

omit [TopologicalSpace E] in
theorem shift_strict (hx : x ∈ cone P e) {a : ℝ} (ha : 0 < a) :
    x + a • e ∈ strict P e := by
  intro t ht
  rw [add_assoc, ← add_smul]
  exact hx _ (add_pos_of_pos_of_nonneg ha ht)

theorem Direction.self_mem (h : Direction m P e) : e ∈ strict P e := by
  intro t ht
  rw [← one_smul ℝ e, smul_smul, mul_one, ← add_smul, h.homogeneous]
  exact mul_pos (pow_pos (add_pos_of_pos_of_nonneg one_pos ht) _) h.positive

theorem Direction.zero_mem (h : Direction m P e) : (0 : E) ∈ cone P e := by
  intro t ht
  rw [zero_add, h.homogeneous]
  exact mul_pos (pow_pos ht _) h.positive

theorem Form.scale_strict (h : Form m P) (hx : x ∈ strict P e) {a : ℝ} (ha : 0 < a) :
    a • x ∈ strict P e := by
  intro t ht
  have he : a • x + t • e = a • (x + (t / a) • e) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
  rw [he, h.homogeneous]
  exact mul_pos (pow_pos ha _) (hx _ (div_nonneg ht ha.le))

theorem Direction.scale (h : Direction m P e) (hx : x ∈ cone P e) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ cone P e := by
  rcases ha.eq_or_lt with he | ha
  · rw [← he, zero_smul]
    exact h.zero_mem
  intro t ht
  have he : a • x + t • e = a • (x + (t / a) • e) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
  rw [he, h.homogeneous]
  exact mul_pos (pow_pos ha _) (hx _ (div_pos ht ha))

theorem Direction.permute (h : Direction m P e) (hv : v ∈ strict P e) :
    e ∈ strict P v := by
  intro t ht
  rcases ht.eq_or_lt with he | ht
  · simpa only [← he, zero_smul, add_zero] using h.positive
  have he : e + t • v = t • (v + t⁻¹ • e) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_comm]
  rw [he, h.homogeneous]
  exact mul_pos (pow_pos ht _) (hv _ (inv_pos.mpr ht).le)

theorem Direction.segment (h : Direction m P e) (hx : x ∈ strict P e) :
    segment ℝ x e ⊆ strict P e := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rcases ha.eq_or_lt with he | ha
  · rw [← he, zero_add] at hab
    rw [← he, zero_smul, zero_add, hab, one_smul]
    exact h.self_mem
  have hax := h.toForm.scale_strict hx ha
  intro t ht
  rw [add_assoc, ← add_smul]
  exact hax _ (add_nonneg hb ht)

end KneserPoulsen.Garding
