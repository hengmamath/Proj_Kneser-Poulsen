module

public import KneserPoulsen.Plateau
public import KneserPoulsen.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.4. From local estimates to the total cost

Densities in this file are relative to normalized round measure. The old
one corresponds to Z, the new one to the lifted height a. Their difference
vanishes off the modified region. We dominate that difference directly.
The geometric identities and bounds are explicit hypotheses.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.Lift

variable {n : ℕ}

/-- Local information required from §3.2–3 and §10.3–4. All estimates may
start at a late index. We do not require uniform convergence of the Jacobian. -/
structure LocalCost (v : Sphere n → ℝ) (old new : ℕ → Sphere n → ℝ) : Prop where
  integrable : ∀ᶠ k in atTop, Integrable (old k) (area n) ∧ Integrable (new k) (area n)
  mass : ∀ᶠ k in atTop, (∫ θ, old k θ ∂area n) = (area n).real univ
  equal : ∀ᶠ k in atTop, ∀ θ, Z k (v θ) < L k → old k θ = new k θ
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ θ, L k ≤ Z k (v θ) →
    |old k θ| ≤ C / (r k (v θ) * Z k (v θ)) ^ n ∧
    |new k θ| ≤ C / (r k (v θ) * a k (v θ)) ^ n
  jacobian : ∀ θ, v θ = 1 → ∃ b c : ℝ, b < 1 ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
    ∀ᶠ k in atTop, 0 ≤ ρ k ∧ Real.cosh (ρ k) = (1 - u k 1 * b) / (r k 1 * c) ∧
      old k θ = plateauJacobian n k b c (ρ k)

def cost {n : ℕ} (new : ℕ → Sphere n → ℝ) (k : ℕ) : ℝ :=
  (∫ θ, new k θ ∂area n) / (area n).real univ

namespace LocalCost

variable {v : Sphere n → ℝ} {old new : ℕ → Sphere n → ℝ}

theorem dominated (H : LocalCost v old new) (hv : ∀ θ, |v θ| ≤ 1) :
    ∃ K : ℝ, ∀ᶠ k in atTop, ∀ θ, ‖old k θ - new k θ‖ ≤ K := by
  obtain ⟨C, hC, hb⟩ := H.decay
  refine ⟨C / (1 / 2) ^ n + C / (1 / 2) ^ n, ?_⟩
  filter_upwards [hb, H.equal] with k hk heq
  intro θ
  rcases lt_or_ge (Z k (v θ)) (L k) with hlt | hge
  · rw [heq θ hlt, sub_self, norm_zero]
    positivity
  obtain ⟨ho, hn⟩ := hk θ hge
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add (ho.trans ?_) (hn.trans
    (decay_bound n hC (hv θ) hge)))
  rw [r_mul_Z k (hv θ)]
  exact div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_left₀ (by norm_num) (half_le_u_of_large (hv θ) hge) n)

theorem pointwise (H : LocalCost v old new) (hn : 0 < n) (hv : ∀ θ, -1 < v θ)
    (hu : ∀ θ, v θ ≤ 1) (θ : Sphere n) :
    Tendsto (fun k => old k θ - new k θ) atTop
      (𝓝 (({ω | v ω < 1}ᶜ : Set (Sphere n)).indicator (fun _ => (1 : ℝ)) θ)) := by
  rcases (hu θ).lt_or_eq with hlt | heq
  · rw [indicator_of_notMem (show θ ∉ ({ω | v ω < 1}ᶜ : Set (Sphere n)) from
      not_not.mpr hlt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [H.equal, eventually_Z_lt (abs_lt.mpr ⟨hv θ, hlt⟩)] with k hk hk'
    rw [hk θ hk', sub_self]
  rw [indicator_of_mem (show θ ∈ ({ω | v ω < 1}ᶜ : Set (Sphere n)) from not_lt.mpr heq.ge)]
  obtain ⟨b, c, hb, hc, ρ, hρ⟩ := H.jacobian θ heq
  have ho : Tendsto (fun k => old k θ) atTop (𝓝 1) :=
    (plateauJacobian_tendsto n hb hc (hρ.mono fun _ h => h.1)
      (hρ.mono fun _ h => h.2.1)).congr' (hρ.mono fun _ h => h.2.2.symm)
  obtain ⟨C, _, hC⟩ := H.decay
  have hnew : Tendsto (fun k => new k θ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ (tendsto_decay hn C)
    filter_upwards [hC, eventually_quadratic] with k hk hquad
    have hlarge : L k ≤ Z k (v θ) := by rw [heq]; linarith [L_pos k]
    have h := (hk θ hlarge).2
    rw [heq] at h
    simpa only [Real.norm_eq_abs] using h
  simpa only [sub_zero] using ho.sub hnew

theorem tendsto_cost (H : LocalCost v old new) (hn : 0 < n) (hv : ∀ θ, -1 < v θ)
    (hu : ∀ θ, v θ ≤ 1) (hm : MeasurableSet {θ | v θ < 1}) :
    Tendsto (cost new) atTop (𝓝 ((area n).real {θ | v θ < 1} / (area n).real univ)) := by
  obtain ⟨K, hK⟩ := H.dominated fun θ => abs_le.mpr ⟨(hv θ).le, hu θ⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := area n) (F := fun k θ => old k θ - new k θ)
    (f := ({θ | v θ < 1}ᶜ : Set (Sphere n)).indicator (fun _ => (1 : ℝ))) (fun _ => K)
    (H.integrable.mono fun _ h => (h.1.sub h.2).aestronglyMeasurable)
    (hK.mono fun _ h => Eventually.of_forall h) (integrable_const K)
    (Eventually.of_forall (H.pointwise hn hv hu))
  rw [integral_indicator_const _ hm.compl, smul_eq_mul, mul_one, measureReal_compl hm] at hlim
  have hsub := (hlim.const_sub ((area n).real univ)).div_const ((area n).real univ)
  rw [sub_sub_cancel] at hsub
  refine hsub.congr' ?_
  filter_upwards [H.integrable, H.mass] with k hi hmass
  rw [integral_sub hi.1 hi.2, hmass, sub_sub_cancel]
  rfl

end LocalCost

end KneserPoulsen.Lift

namespace KneserPoulsen

/-- The local density bounds and the observer estimate on the lifted data.
They are combined in `localComparison_of_variationalInputs`. -/
def LocalComparison (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → LipschitzWith 1 f →
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), RegularSupport u → SupportGap n u →
    ∃ old new : ℕ → Sphere n → ℝ, Lift.LocalCost (fun θ => u θ.val) old new ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Sphere n), (∀ i, u (p i).val < 1) →
        Lift.SoftEstimate (fun i => f (p i)) (fun i => u (p i).val) (Lift.cost new)

theorem liftComparison_of_localComparison {n : ℕ} (hn : 0 < n) (hs : LocalComparison n) :
    LiftComparison n := by
  intro f hf hl u hu hg
  obtain ⟨old, new, hcost, hsoft⟩ := hs f hf hl u hu hg
  refine ⟨Lift.cost new, hcost.tendsto_cost hn hg.lower ?_ ?_, hsoft⟩
  · intro θ
    exact (abs_le.mp (hu.abs_le θ.val)).2.trans_eq (norm_eq_of_mem_sphere θ)
  · exact (isOpen_lt (hu.lipschitz.continuous.comp continuous_subtypeVal)
      continuous_const).measurableSet

theorem both_of_localComparison (hs : ∀ n : ℕ, 2 ≤ n → LocalComparison n) :
    TheoremA ∧ TheoremB :=
  both_of_liftComparison fun n hn => liftComparison_of_localComparison (by omega) (hs n hn)

end KneserPoulsen
