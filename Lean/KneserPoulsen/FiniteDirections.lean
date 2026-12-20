module

public import KneserPoulsen.AffineDerivative

/-!
A single member of a nested convex family contains a neighborhood in every finite-dimensional slice.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}


variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V]

theorem finite_directions {C : ℝ → Set V} {s : V} {r : ℝ} (hm : Monotone C)
    (hc : ∀ a, Convex ℝ (C a)) (hs : s ∈ C r) (L : E →ₗ[ℝ] V)
    (h : ∀ v, ∃ b : ℝ, ∀ᶠ t : ℝ in 𝓝 0, s+t • L v ∈ C b) :
    ∃ b, ∀ᶠ x : E in 𝓝 0, s + L x ∈ C b := by
  classical
  let e := Module.finBasis ℝ E
  have he (I : Finset (Fin (Module.finrank ℝ E))) (c : ℝ) :
      ∃ b, ∀ᶠ x : E in 𝓝 0, s + c • (∑ i ∈ I, e.repr x i • L (e i)) ∈ C b := by
    induction I using Finset.induction_on generalizing c with
    | empty => exact ⟨r,by simpa using (Eventually.of_forall
        (f := 𝓝 (0:E)) (fun _ => hs))⟩
    | @insert i I hi ih =>
      obtain ⟨b,hb⟩ := ih (2*c)
      obtain ⟨a,ha⟩ := h (e i)
      have ht : Tendsto (fun x : E => 2*c * e.repr x i) (𝓝 0) (𝓝 0) := by
        have hf : Continuous (fun x : E => e.repr x i) := (e.coord i).continuous_of_finiteDimensional
        simpa using (hf.continuousAt (x := 0)).tendsto.const_mul (2*c)
      refine ⟨max a b,?_⟩
      filter_upwards [ht.eventually ha,hb] with x hx hy
      have hg := hc (max a b) (hm (le_max_left _ _) hx) (hm (le_max_right _ _) hy)
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      rw [Finset.sum_insert hi]
      convert hg using 1
      module
  obtain ⟨b,hb⟩ := he Finset.univ 1
  refine ⟨b,?_⟩
  filter_upwards [hb] with x hx
  have hL := congrArg L (e.sum_repr x)
  simp only [map_sum,map_smul] at hL
  rwa [one_smul,hL] at hx

end KneserPoulsen
