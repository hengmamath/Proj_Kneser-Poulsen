module

public import KneserPoulsen.ComparisonMetric

/-!
§9 and §10.3. The geometric hypotheses for averaging the observed caps

The metric comparison is an inequality for all round tangent directions.
The matrix inequality is in the induced orthonormal frame at each point.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

structure ObserverGeometry (hu : StrictSupport u) (p : Space (n+1)) (a : C(Sphere n, ℝ))
    (Q : C(Sphere n, Space (n+1))) (β δ : ℝ) : Prop where
  smooth : a ∈ heights u
  norm : ∀ x, ‖Q x‖ ^ 2 = 1 + a x ^ 2
  second : ∀ x : Sphere n,
    let D := hu.basisAt x
    (D.heightForm (extension u a) - (β * jetLength (D.first (extension u a))) • D.second).PosSemidef
  center : ∃ G : Space (n+1) → Space (n+1), ∀ x : Sphere n,
    ContDiffAt ℝ ∞ G x.val ∧ G x.val = Q x ∧
    ∀ v : Space (n+1), ⟪x.val,v⟫ = 0 →
      ‖fderiv ℝ G x.val v‖ ^ 2 - (fderiv ℝ (quotient u a) x.val v) ^ 2 ≤
        g u x.val v v + δ * (z u (timeAxis p) x.val / L u (timeAxis p) x.val) *
          (1 + a x ^ 2) * II u x.val v v

end StrictSupport

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)} {f : Sphere n → Sphere n}
    {β : ℝ} (hu : RegularSupport u)

theorem height_eq (k : ℕ) : Lift.height hu k = (hu.strict_shrunk k).raised k := by
  ext x
  change Lift.φ k (Lift.Z k (u x.val)) = Lift.φ k (z (shrunk u k) 0 x.val)
  rw [z_origin, shrunk_Z _ _ (norm_eq_of_mem_sphere x)]

theorem observer_geometry (hn : 2 ≤ n) (hp : ‖p‖ < 1) (hb : β < 1)
    (hf : SmoothOnSphere f) (hl : LipschitzWith 1 f) :
    ∀ᶠ k in atTop, Separated (shrunk u k) p →
      (hu.strict_shrunk k).ObserverGeometry p (Lift.height hu k)
        (Lift.center hl.continuous (Lift.height hu k)) β (Lift.δ k) := by
  obtain ⟨F,hF⟩ := hf
  filter_upwards [hu.raised_gap hn hb, hu.metric_error (timeAxis p)] with k hk hm
  intro hg
  rw [hu.height_eq]
  let H := hu.strict_shrunk k
  refine ⟨H.raised_mem k, Lift.center_norm_sq _ _, fun x => (hk x).posSemidef,
    Lift.centerExtension F (quotient (shrunk u k) (H.raised k)), fun x =>
      ⟨Lift.center_smooth (hF x).1 (H.quotient_smooth (H.raised_mem k)
        (ne_zero_of_mem_unit_sphere x)), ?_, ?_⟩⟩
  · rw [Lift.centerExtension, (hF x).2, H.quotient_unit]
    rfl
  intro v hv
  rcases lt_or_ge (Lift.Z k (u x.val)) (Lift.L k) with hlt | hge
  · have hx := norm_eq_of_mem_sphere x
    have hl' := H.L_pos (timeAxis p) (ne_zero_of_mem_unit_sphere x)
    have hz := H.z_pos hp hg hx
    have hi := (H.tangent_nonneg hx hv).2
    have hd := Lift.δ_pos k
    exact (H.small_metric hF hl x hv k (by rwa [shrunk_Z u k hx])).trans
      (le_add_of_nonneg_right (by positivity))
  · exact H.large_metric hF hl x hv (H.raised_mem k) (hm x hge v hv)

end RegularSupport
end KneserPoulsen
