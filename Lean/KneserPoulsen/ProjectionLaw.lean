module

public import KneserPoulsen.PathVariation
public import KneserPoulsen.ProjectionReduction

/-!
§6.3. Obstacle projection never increases the corrected cost at a sufficiently small relaxation.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


variable {ε b : ℝ}

theorem projection_law (hr : (hu.model hp hg hn).Rollback b)
    (hε : 0 ≤ ε) :
    hu.projectionLaw hp hg hn ε b := by
  intro a d ha had hdb η hη k hk v hv hkv
  let P := hu.obstaclePath hp hg hn hε had hη hk hkv
  let G := hu.family hp hg hn hε b (‖k‖ + ‖v‖ + 1)
  have hc : G.Covers P := G.covers ha hdb rfl (lt_add_one _)
  exact ⟨P,rfl,hv,Space (n+1),inferInstance,G.variation hc rfl hr⟩

theorem projection_comparison (hr : (hu.model hp hg hn).Rollback b)
    (hε : 0 ≤ ε)
    {a d η : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) (hη : 0 < η)
    {k v : C(Sphere n,ℝ)} (hk : k ∈ (hu.model hp hg hn).relaxedClass ε (a-η))
    (hv : v ∈ (hu.model hp hg hn).relaxedClass ε d) (hkv : k ≤ v) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
    ∃ w, IsGreatest (M.relaxedClass ε a ∩ Iic v) w ∧ k ≤ w ∧ B w ≤ B v := by
  let P := hu.obstaclePath hp hg hn hε had hη hk hkv
  let G := hu.family hp hg hn hε b (‖k‖ + ‖v‖ + 1)
  have hc : G.Covers P := G.covers ha hdb rfl (lt_add_one _)
  obtain ⟨Q⟩ := G.variation hc rfl hr
  have ht := left_mem_Icc.mpr P.range
  have h := Q.cost_le
  rw [P.endpoint hv] at h
  exact ⟨P.h P.a,P.greatest ht,P.lower ht,h⟩

end StrictSupport
end KneserPoulsen
