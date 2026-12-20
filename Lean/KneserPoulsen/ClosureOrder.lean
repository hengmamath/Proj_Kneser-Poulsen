module

public import KneserPoulsen.RayClosure

/-!
# Extending the cost comparison to the uniform closure

Strict pointwise gaps on a compact space persist under uniform
perturbations. An arbitrarily small upward shift then treats equality.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {A : Set C(X, ℝ)} {B : C(X, ℝ) → ℝ} {s v z : C(X, ℝ)}

theorem eventually_strict_order (h : ∀ p, s p < v p) :
    ∀ᶠ w : C(X, ℝ) × C(X, ℝ) in 𝓝 (s,v), ∀ p, w.1 p < w.2 p := by
  apply eventually_forall_of_compactSpace
  intro p
  have ha : Continuous (fun w : (C(X, ℝ) × C(X, ℝ)) × X => w.1.1 w.2) :=
    continuous_fst.fst.eval continuous_snd
  have hb : Continuous (fun w : (C(X, ℝ) × C(X, ℝ)) × X => w.1.2 w.2) :=
    continuous_fst.snd.eval continuous_snd
  exact (ha.tendsto ((s,v),p)).eventually_lt (hb.tendsto _) (h p)

theorem strict_order_of_closure (hc : ContinuousOn B (closure A))
    (ho : ∀ s ∈ A, ∀ v ∈ A, (∀ p, s p ≤ v p) → B v ≤ B s)
    (hs : s ∈ closure A) (hv : v ∈ closure A) (h : ∀ p, s p < v p) : B v ≤ B s := by
  obtain ⟨u, hu, h₁⟩ := mem_closure_iff_seq_limit.mp hs
  obtain ⟨w, hw, h₂⟩ := mem_closure_iff_seq_limit.mp hv
  have hs' := (hc s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₁, Eventually.of_forall fun i => subset_closure (hu i)⟩)
  have hv' := (hc v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₂, Eventually.of_forall fun i => subset_closure (hw i)⟩)
  apply le_of_tendsto_of_tendsto hv' hs'
  filter_upwards [(h₁.prodMk_nhds h₂).eventually (eventually_strict_order h)] with i hi
  exact ho _ (hu i) _ (hw i) (fun p => (hi p).le)

theorem order_of_closure (hc : ContinuousOn B (closure A))
    (ho : ∀ s ∈ A, ∀ v ∈ A, (∀ p, s p ≤ v p) → B v ≤ B s)
    (hz : ∀ p, 0 < z p)
    (hshift : ∀ s ∈ closure A, ∀ r : ℝ, 0 ≤ r → s + r • z ∈ closure A)
    (hs : s ∈ closure A) (hv : v ∈ closure A) (h : ∀ p, s p ≤ v p) : B v ≤ B s := by
  have ht : Tendsto (fun r : ℝ => v + r • z) (𝓝[>] 0) (𝓝[closure A] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hf : Continuous (fun r : ℝ => v + r • z) := by fun_prop
      simpa only [zero_smul, add_zero] using
        (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · exact eventually_mem_nhdsWithin.mono fun r hr => hshift _ hv r (le_of_lt hr)
  apply le_of_tendsto ((hc v hv).tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine strict_order_of_closure hc ho hs (hshift _ hv r (le_of_lt hr)) ?_
  intro p
  exact lt_add_of_le_of_pos (h p) (mul_pos hr (hz p))

end KneserPoulsen
