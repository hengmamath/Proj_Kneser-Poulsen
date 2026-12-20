module

public import KneserPoulsen.Nuij

/-!
# Counting intersections by the intermediate value theorem

If all simple ordered roots move from the positive to the negative
half-line, each crosses zero. Simplicity separates the crossing
parameters, exhausting the degree bound in the other variable.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.RealRoots

variable {m : ℕ} {a b c : ℝ} {p : ℝ[X]}

theorem product_isRoot (r : Fin m → ℝ) (i : Fin m) : (product r).IsRoot (r i) := by
  rw [IsRoot, product_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem product_isRoot_iff {r : Fin m → ℝ} {t : ℝ} :
    (product r).IsRoot t ↔ ∃ i, t = r i := by
  simp [IsRoot, product_eval, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem splits_of_injective (hp : p.Monic) (hd : p.natDegree = m)
    {r : Fin m → ℝ} (hi : Function.Injective r) (hr : ∀ i, p.IsRoot (r i)) : p.Splits := by
  have h : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr (hr i))
  have hc := (Finset.card_le_card h).trans p.roots.toFinset_card_le
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at hc
  exact splits_iff_card_roots.mpr (le_antisymm p.card_roots' (hd.trans_le hc))

theorem crossing {u : ℝ → Fin m → ℝ} (hab : a ≤ b) (hp : p.Monic) (hd : p.natDegree = m)
    (hu : Continuous u) (hinj : ∀ s, Function.Injective (u s))
    (ha : ∀ i, 0 < u a i) (hb : ∀ i, u b i < 0)
    (h : ∀ s i, u s i = 0 → p.IsRoot s) : p.Splits := by
  have hex (i : Fin m) : ∃ s : ℝ, u s i = 0 := by
    have hc : Continuous (fun s => u s i) := (continuous_apply i).comp hu
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hab hc.continuousOn
      (show (0 : ℝ) ∈ Icc (u b i) (u a i) from ⟨(hb i).le, (ha i).le⟩)
    exact ⟨s, hs⟩
  choose r hr using hex
  refine splits_of_injective hp hd (r := r) ?_ (fun i => h _ _ (hr i))
  intro i j he
  apply hinj (r i)
  rw [hr i, he, hr j]

theorem continuous_roots {α : Type*} [TopologicalSpace α] {P : α → ℝ[X]}
    (hm : ∀ x, (P x).Monic) (hd : ∀ x, (P x).natDegree = m)
    (hs : ∀ x, (P x).Splits) (hc : ∀ t : ℝ, Continuous fun x => (P x).eval t) :
    ∃ u : α → Fin m → ℝ, Continuous u ∧ ∀ x, P x = product (u x) := by
  choose u hu he using fun x => tuple_exists (hm x) (hd x) (hs x)
  refine ⟨u, tuple_continuous hu ?_, he⟩
  intro t
  simp_rw [← he]
  exact hc t

theorem splits_limit {α : Type*} {l : Filter α} [l.NeBot] {q : α → ℝ[X]}
    (hp : p.natDegree ≤ m) (h : ∀ t : ℝ, Tendsto (fun x => (q x).eval t) l (𝓝 (p.eval t)))
    (hs : ∀ᶠ x in l, (q x).Monic ∧ (q x).natDegree = m ∧ (q x).Splits) : p.Splits := by
  classical
  let u (x : α) : Fin m → ℝ := if h : ∃ r : Fin m → ℝ, q x = product r then h.choose else 0
  have hu : ∀ᶠ x in l, q x = product (u x) := by
    filter_upwards [hs] with x hx
    obtain ⟨r, _, he⟩ := tuple_exists hx.1 hx.2.1 hx.2.2
    have hex : ∃ r : Fin m → ℝ, q x = product r := ⟨r, he⟩
    simp only [u, dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨r, rfl⟩ := product_limit (u := u) hp (fun t =>
    (h t).congr' (hu.mono fun x hx => congrArg (eval t) hx))
  exact product_splits r

end KneserPoulsen.RealRoots
