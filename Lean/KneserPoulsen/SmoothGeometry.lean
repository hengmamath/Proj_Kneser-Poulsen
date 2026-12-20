module

public import KneserPoulsen.GeometryBounds

/-!
§3.1–4. Construction of the smooth height model

The abstract data used for the ray estimates and positive shifts are
now specified by the support function and the interior point.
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

open Garding

theorem coordinate_line (hu : StrictSupport u) {s k : C(Sphere n, ℝ)}
    (hs : s ∈ heights u) (hk : k ∈ heights u) (t : ℝ) (x : Sphere n) :
    (hu.basisAt x).jet (extension u (s + t • k)) =
      (hu.basisAt x).jet (extension u s) + t • (hu.basisAt x).jet (extension u k) := by
  rw [extension_line]
  exact (hu.basisAt x).jet_line hs hk (ne_zero_of_mem_unit_sphere x) hu t

theorem coordinate_ambient (hu : StrictSupport u) (w : Space (n+1)) (x : Sphere n) :
    jetMatrix (hu.basisAt x).frame ((hu.basisAt x).jet (extension u (hu.ambientHeight w))) =
      jetLength ((hu.basisAt x).jet (extension u (hu.ambientHeight w))).1 • (identityDirection n).1 := by
  rw [hu.extension_ambient]
  exact (hu.basisAt x).jet_ambient hu (norm_eq_of_mem_sphere x) w

def model (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n) :
    SmoothShifts n where
  dimension := hn
  z := hu.ambientHeight (timeAxis p)
  positive := fun x => hu.z_pos hp hg (norm_eq_of_mem_sphere x)
  smooth := heights u
  z_smooth := hu.ambient_mem _
  translate := fun _ hs t _ => heights_line hs (hu.ambient_mem _) t
  frame := fun x => (hu.basisAt x).frame
  γ := fun x => massConstant n * (hu.basisAt x).second.det
  factor := fun x => mul_pos (massConstant_pos (by omega))
    ((hu.basisAt x).second_pos hu (norm_eq_of_mem_sphere x)).det_pos
  jet := fun s x => (hu.basisAt x).jet (extension u s)
  shift_jet := fun _ hs t _ => hu.coordinate_line hs (hu.ambient_mem _) t
  ambient := hu.coordinate_ambient _
  continuous_length := hu.length_continuous (hu.ambient_mem _)
  continuous_density := fun _ hs => hu.density_continuous hs

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem model_linear : (hu.model hp hg hn).LinearHeights := by
  refine ⟨fun x => hu.jet_height (hu.ambient_mem _) x (hu.basisAt x), ?_,
    fun _ hs _ hk t => heights_line hs hk t, fun _ hs _ hk => hu.coordinate_line hs hk⟩
  intro s hs
  obtain ⟨M,hM⟩ := FrameSpace.data_bound hu (F := extension u s)
    (G := extension u (hu.ambientHeight (timeAxis p))) hs (hu.ambient_mem _) (hu.ambientHeight (timeAxis p))
  exact ⟨M, fun x => hM ⟨x, hu.basisAt x⟩⟩

theorem model_ambient (w : Space (n+1)) :
    hu.ambientHeight w ∈ (hu.model hp hg hn).admissible := by
  refine ⟨hu.ambient_mem w, fun x => strictJets_subset _ _ _ ?_⟩
  exact ambient_strict hn _ (hu.coordinate_ambient w x)

theorem model_jet_height {s : C(Sphere n, ℝ)} (hs : s ∈ (hu.model hp hg hn).smooth)
    (x : Sphere n) : ((hu.model hp hg hn).jet s x).1 0 = s x :=
  hu.jet_height hs x (hu.basisAt x)

theorem model_cost_integrable {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) :
    IntegrableOn (fun t : ℝ => (hu.model hp hg hn).smoothMass (dVg u)
      (s + t • hu.ambientHeight (timeAxis p))) (Ioi 0) volume ∧
    Integrable (hu.primitive p s) (dVg u) ∧
    (hu.model hp hg hn).smoothCost (dVg u) s = ∫ x, hu.primitive p s x ∂dVg u := by
  let := hu.volume_finite
  have h := hu.model_linear hp hg hn
  exact (hu.model hp hg hn).cost_integrable (dVg u) h.height hs (h.bound s hs)

end StrictSupport
end KneserPoulsen
