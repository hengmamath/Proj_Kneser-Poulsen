module

public import KneserPoulsen.GraphPath
public import KneserPoulsen.GraphAction
public import KneserPoulsen.GreatestRelaxed

/-!
§6.3. The concrete graph realizes the full variation data along the projected path.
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

variable {v : C(Sphere n,ℝ)} {P : RelaxedPath k v}

variable (hc : G.Covers P) (hA : P.A = (hu.model hp hg hn).relaxedClass ε)
  (hr : (hu.model hp hg hn).Rollback b)

include hA in
theorem points : (G.pathDensity hc).PointData := by
  intro t ht
  have hq := hc _ (P.mem_domain ht)
  have hm : IsGreatest ((hu.model hp hg hn).relaxedClass ε t ∩ Iic v) (P.h t) := by
    rw [← hA]
    exact P.greatest ht
  have hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty := by
    refine ⟨P.a-P.η, (sub_lt_self _ P.pos).trans_le ht.1, k, ?_⟩
    rw [← hA]
    exact P.barrier
  filter_upwards [G.ae_contact hbar hq.1 hq.2 hm] with y hy _
  exact hy

include hc hr in
theorem dominates_path (q) (hq : q ∈ P.domain) (ψ : C(Sphere n,ℝ)) (hψ : ∀ x, 0 ≤ ψ x) :
    let := hu.volume_finite
    (hu.model hp hg hn).correctedVariation (dVg u) ε q.2 ψ ≤
      ∫ y, ψ (G.point q.2 y) ∂G.graph q := by
  have h := hc q hq
  refine (G.action_le hr h.1 h.2 ψ hψ).trans_eq ?_
  exact (weightedDensity.pairing (G.measurable_density (G.covers_top hc hq) _).aemeasurable
    (G.nonnegative h.1.2 h.2) (fun y => ψ (G.point q.2 y))).symm

include hc hA hr in
theorem variation :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    Nonempty (GraphVariation P (correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε)
      (Space (n+1))) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hdense : Dense M.smooth := hu.dense_heights
  have hf := hu.regular_frames hp hg hn
  exact ⟨{
    toContactMap := G.contacts hc
    graph := G.graph
    finite := G.graph_finite hc
    density := G.pathDensity hc
    local_data := G.points hc hA
    action := M.correctedVariation (dVg u) ε
    dominates := G.dominates_path hc hr
    continuous := (M.cost_relaxed (dVg u) hf hl hv G.floor P.b).mono
      (fun _ h => hA ▸ h.1)
    line := fun t ht d hd _ =>
      M.line_relaxed (dVg u) hf hl hv hdense G.floor
        (t := P.b) (s := P.h t) (w := P.h d)
        (by rw [← hA]; exact P.monotone ht.2 (P.greatest ht).1.1)
        (by rw [← hA]; exact P.monotone hd.2 (P.greatest hd).1.1)
  }⟩

end GraphFamily
end StrictSupport
end KneserPoulsen
