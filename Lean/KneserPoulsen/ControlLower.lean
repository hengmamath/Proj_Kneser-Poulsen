module

public import KneserPoulsen.ControlUpper

/-!
# Joint lower semicontinuity, including rank loss and a zero floor

A fixed factor β greater than one but close to one suffices for each
strict lower test. This avoids choosing a sequence of scale factors.
The limit with zero density floor only needs nonnegative nearby floors.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}
variable {ι : Type*} {l : Filter ι} {B' C' : ι → Matrix (Fin n) (Fin n) ℝ}
  {γ' ε' : ι → ℝ} {x' : ι → FirstJet n} {u' : ι → HeightJet n} {b β : ℝ}

theorem tendsto_transformedControl (hB : IsUnit B) (hB' : Tendsto B' l (𝓝 B))
    (hC' : Tendsto C' l (𝓝 C)) :
    Tendsto (fun i => transformedControl (B' i) (C' i)) l (𝓝 (transformedControl B C)) := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hB).ne_zero
  have hc : ContinuousAt Ring.inverse B.det := by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  have h := (continuousAt_matrix_inv B hc).tendsto.comp hB'
  have ht : Tendsto (fun i => ((B' i)⁻¹)ᴴ) l (𝓝 (B⁻¹)ᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto B⁻¹).comp h
  exact (h.mul hC').mul ht

theorem eventually_scaled_ge {a : ℝ} {f : ι → ℝ} (ha : 0 ≤ a)
    (hf : Tendsto f l (𝓝 a)) (hn : ∀ᶠ i in l, 0 ≤ f i) (hβ : 1 < β) :
    ∀ᶠ i in l, a ≤ β * f i := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hn.mono fun i hi => mul_nonneg (zero_le_one.trans hβ.le) hi
  · exact ((tendsto_const_nhds.mul hf).eventually_const_lt
      (lt_mul_of_one_lt_left ha hβ)).mono fun _ h => h.le

theorem exists_scale_of_lt {a b c : ℝ} (h : b < a) :
    ∃ β : ℝ, 1 < β ∧ β * (b + c) < β⁻¹ * (a + c) := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he := (ht.mul (tendsto_const_nhds (x := b + c))).eventually_lt
    ((ht.inv₀ one_ne_zero).mul (tendsto_const_nhds (x := a + c))) (by simpa)
  obtain ⟨β, hb, he'⟩ := (he.and (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
  exact ⟨β, he', hb⟩

theorem φ_lower_eventually (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hC : C ∈ controls n) (hB' : Tendsto B' l (𝓝 B)) (hγ' : Tendsto γ' l (𝓝 γ))
    (hε' : Tendsto ε' l (𝓝 ε)) (hx' : Tendsto x' l (𝓝 x)) (hC' : Tendsto C' l (𝓝 C))
    (hi : ∀ᶠ i in l, IsUnit (B' i)) (hc : ∀ᶠ i in l, C' i ∈ controls n)
    (he : ∀ᶠ i in l, 0 ≤ ε' i) (hb : b < φ B γ ε x C) :
    ∀ᶠ i in l, b < φ (B' i) (γ' i) (ε' i) (x' i) (C' i) := by
  obtain ⟨β, hβ, hgap⟩ := exists_scale_of_lt (c := x 0) hb
  have hp := zero_lt_one.trans hβ
  have hd := ((jetLength_continuous n).tendsto x).comp hx'
  have h₁ := eventually_scaled_ge (jetLength_pos x).le hd
    (Eventually.of_forall fun i => (jetLength_pos (x' i)).le) hβ
  have hv := (hε'.div hγ' hγ.ne').mul (hd.pow (2*n+1))
  have h₀ : ∀ᶠ i in l, 0 ≤ ε' i / γ' i * jetLength (x' i) ^ (2*n+1) := by
    filter_upwards [he, hγ'.eventually_const_lt hγ] with i hie hig
    exact mul_nonneg (div_nonneg hie hig.le) (pow_nonneg (jetLength_pos _).le _)
  have h₂ := eventually_scaled_ge
    (mul_nonneg (div_nonneg hε hγ.le) (pow_nonneg (jetLength_pos x).le _))
    hv h₀ (one_lt_pow₀ hβ (by omega : n ≠ 0))
  have h₃ := (tendsto_transformedControl hB hB' hC').eventually
    (nearby_trace_comparison (transformedControl_nonneg B hC) (inv_lt_one_of_one_lt₀ hβ))
  have hx : Tendsto (fun i => x' i 0) l (𝓝 (x 0)) :=
    ((PiLp.continuous_apply _ _ _).tendsto x).comp hx'
  have h₄ := (tendsto_const_nhds.mul (tendsto_const_nhds.add hx)).eventually_lt_const hgap
  filter_upwards [hi, hc, h₁, h₂, h₃, h₄] with i hi' hc' h₁ h₂ h₃ h₄
  obtain ⟨D, hD, hD', hs⟩ := h₃ (transformedControl_nonneg _ hc')
  have h := φ_transfer hn hB hi' hC hc' hp (inv_pos.mpr hp).le h₁ h₂ hD hD' hs
  exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left (h₄.trans_le h) hp.le)

theorem tendsto_φ (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hC : C ∈ controls n) (hB' : Tendsto B' l (𝓝 B)) (hγ' : Tendsto γ' l (𝓝 γ))
    (hε' : Tendsto ε' l (𝓝 ε)) (hx' : Tendsto x' l (𝓝 x)) (hC' : Tendsto C' l (𝓝 C))
    (hi : ∀ᶠ i in l, IsUnit (B' i)) (hc : ∀ᶠ i in l, C' i ∈ controls n)
    (he : ∀ᶠ i in l, 0 ≤ ε' i) :
    Tendsto (fun i => φ (B' i) (γ' i) (ε' i) (x' i) (C' i)) l (𝓝 (φ B γ ε x C)) :=
  tendsto_order.mpr
    ⟨fun _ => φ_lower_eventually hn hB hγ hε hC hB' hγ' hε' hx' hC' hi hc he,
      fun _ => φ_upper hn hB hγ hε hC hB' hγ' hε' hx' hC' hi hc⟩

end KneserPoulsen
