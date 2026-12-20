module

public import KneserPoulsen.PlateauCost

/-!
§10.4. Reduction of the limit to a uniform bound on the modified region

The geometry, identities and integrability for LocalCost are constructed
from the two actual heights.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : RegularSupport u) (hp : ‖p‖ < 1)
    (hg : ∀ᶠ k in atTop, Separated (shrunk u k) p) (hn : 2 ≤ n)

def densityDecay (hu : RegularSupport u) (p : Space (n+1)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x : Sphere n, Lift.L k ≤ Lift.Z k (u x.val) →
    |hu.oldDensity p k x| ≤ C / (Lift.r k (u x.val) * Lift.Z k (u x.val)) ^ n ∧
    |hu.raisedDensity p k x| ≤ C / (Lift.r k (u x.val) * Lift.a k (u x.val)) ^ n

include hp hg hn

theorem localCost_of_decay (hd : hu.densityDecay p) :
    Lift.LocalCost (fun x : Sphere n => u x.val) (hu.oldDensity p) (hu.raisedDensity p) := by
  refine ⟨?_,?_,?_,hd,?_⟩
  · filter_upwards [hg] with k hk
    exact ⟨(hu.strict_shrunk k).roundCost_integrable hp hk hn ((hu.strict_shrunk k).ambient_mem _),
      (hu.strict_shrunk k).roundCost_integrable hp hk hn ((hu.strict_shrunk k).raised_mem _)⟩
  · filter_upwards [hg] with k hk
    exact (hu.strict_shrunk k).roundCost_mass hp hk hn
  · exact Eventually.of_forall fun k x hx => (hu.strict_shrunk k).roundCost_unchanged k x
      (by rwa [shrunk_Z _ k (norm_eq_of_mem_sphere x)])
  · intro x hx
    have hy := norm_eq_of_mem_sphere x
    have hb : ⟪p,x.val⟫ < 1 := (real_inner_le_norm p x.val).trans_lt (by rwa [hy,mul_one])
    have hc : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    refine ⟨_,_,hb, Real.sqrt_pos.mpr hc, fun k => polarRadius (shrunk u k) p x.val, ?_⟩
    filter_upwards [hg] with k hk
    exact ⟨(hu.plateau_polar k hp hk hy hx).1, (hu.plateau_polar k hp hk hy hx).2,
      hu.plateau_cost hn k hp hk x hx⟩

omit hg in
theorem raised_cost_eq (k : ℕ) (hk : Separated (shrunk u k) p) :
    Lift.cost (hu.raisedDensity p) k =
      ((hu.strict_shrunk k).model hp hk hn).smoothCost (dVg (shrunk u k))
        ((hu.strict_shrunk k).raised k) :=
  (hu.strict_shrunk k).roundCost_eq hp hk hn ((hu.strict_shrunk k).raised_mem k)

end RegularSupport
end KneserPoulsen
