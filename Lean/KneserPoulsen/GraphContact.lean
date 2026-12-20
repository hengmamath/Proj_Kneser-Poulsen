module

public import KneserPoulsen.InteriorPatch
public import KneserPoulsen.GraphTestHeight

/-!
§6.2. Positive shifted density forces contact, including singular differentials.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

variable {v : C(Sphere n,ℝ)}

theorem contact (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (ht : t ∈ Icc 0 b) (hs : s ∈ G.domain t)
    (hm : IsGreatest ((hu.model hp hg hn).relaxedClass ε t ∩ Iic v) s)
    (hy : y ≠ 0) (ha : HasFDerivAt (G.P s) A y) (hpos : 0 < G.density t s y)
    (hh : ∀ d, t ≤ d → G.density t s y ≤ G.density d s y) :
    s (G.point s y) = v (G.point s y) := by
  have hs' := G.monotone ht.2 hs
  obtain ⟨σ,hσ,h⟩ := ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    (G.strict_perturbation hs' ha hpos hh)).exists
  obtain ⟨B,hB⟩ := positive_shift_inverse ((G.proximal hs').nonnegative ha) hσ
  let T := A + σ • ContinuousLinearMap.id ℝ _
  have hT (v w) : ⟪T v,w⟫ = ⟪T w,v⟫ := by
    change ⟪A v + σ • v,w⟫ = ⟪A w + σ • w,v⟫
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      (G.proximal hs').symmetric ha v w,real_inner_comm w v]
  have hsym := inverse_symm hT (B := B) (fun v => hB v)
  refine contact_of_lower_test hm (G.testHeight_at hs' hy B)
    (Eventually.of_forall fun z => (G.testHeight s y B).continuous.continuousAt)
    (G.testHeight_below hs' hy ha hσ hB)
    (hu.allows_patch hp hg hn G.floor hbar hm.1.1 (G.testHeight_smooth s y B) ?_)
  dsimp only
  rw [G.testHeight_jet hs' hy hsym]
  exact h B hB

theorem ae_contact (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (ht : t ∈ Icc 0 b) (hs : s ∈ G.domain t)
    (hm : IsGreatest ((hu.model hp hg hn).relaxedClass ε t ∩ Iic v) s) :
    ∀ᵐ y ∂base n, s (G.point s y) ≠ v (G.point s y) → G.density t s y = 0 := by
  filter_upwards [G.ae_derivative (G.monotone ht.2 hs),G.sign ht.2 hs] with y hy hd hne
  exact le_antisymm (le_of_not_gt (fun hpos =>
    hne (G.contact hbar ht hs hm hy.1 hy.2.hasFDerivAt hpos hd.2))) hd.1

end GraphFamily
end StrictSupport
end KneserPoulsen
