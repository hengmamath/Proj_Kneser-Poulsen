module

public import KneserPoulsen.HeightEnergy

/-!
§§5 and 8. The maximum height bounds both the height and its metric gradient.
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

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}

theorem Frame.energy_eq (D : Frame u θ) (F : Space (n+1) → ℝ) :
    ‖(D.jet F).1‖ ^ 2 = energy u F θ := by
  change ‖D.first F‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, D.first_inner, real_inner_self_eq_norm_sq, energy, ← sq]

theorem Frame.exists_nonzero (D : Frame u θ) (hθ : ‖θ‖ = 1) (hn : 2 ≤ n) (hu : StrictSupport u) :
    ∃ v, ⟪θ,v⟫ = 0 ∧ v ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨D.v i, D.tangent hθ i, fun h => ?_⟩
  have hne : θ ≠ 0 := norm_pos_iff.mp (hθ.trans_gt one_pos)
  have ha := D.orthonormal hu hne i i
  simp [h,g] at ha

theorem maximum_energy (hs : s ∈ (hu.model hp hg hn).admissible) :
    ∃ x : Sphere n, 0 ≤ s x ∧ ∀ y : Space (n+1), y ≠ 0 →
      energy u (extension u s) y ≤ s x ^ 2 := by
  let F := extension u s
  have hf : SmoothOne F := hs.1
  have h : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hc : Continuous (fun x : Sphere n => energy u F x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hu.energy_continuous hf (ne_zero_of_mem_unit_sphere x)).comp continuous_subtypeVal.continuousAt
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hne := ne_zero_of_mem_unit_sphere x
  have hh := norm_eq_of_mem_sphere x
  have hy (y) (hnz : y ≠ 0) : energy u F y ≤ energy u F x.val := by
    have h₀ : energy u F (direction y).val ≤ energy u F x.val := hx (mem_univ (direction y))
    rw [direction_val hnz, NormedSpace.normalize, hu.energy_zero hf _ (inv_pos.mpr
      (norm_pos_iff.mpr hnz))] at h₀
    exact h₀
  have hm : IsLocalMax (energy u F) x.val :=
    (eventually_ne_nhds hne).mono hy
  have he := hu.energy_maximum hf hne hh hm (fun _ => hu.model_W_pos hp hg hn hs x)
    ((hu.basisAt x).exists_nonzero hh hn hu)
  have hz : F x.val / r u x.val = s x := by
    unfold F
    rw [extension_unit, mul_div_cancel_left₀ _ (hu.r_pos hne).ne']
  rw [hz] at he
  exact ⟨x, he.1, fun y h => (hy y h).trans_eq he.2⟩

theorem first_bound (hs : s ∈ (hu.model hp hg hn).admissible)
    {M : ℝ} (hM : ∀ θ, s θ ≤ M) (x : Sphere n) (D : Frame u x.val) :
    ‖(D.jet (extension u s)).1‖ ≤ M := by
  obtain ⟨y, hy, he⟩ := hu.maximum_energy hp hg hn hs
  refine (le_of_sq_le_sq ?_ hy).trans (hM y)
  rw [D.energy_eq]
  exact he _ (ne_zero_of_mem_unit_sphere x)

theorem model_norm_bound (hs : s ∈ (hu.model hp hg hn).admissible)
    {M : ℝ} (hM : ∀ θ, s θ ≤ M) : ‖s‖ ≤ M := by
  obtain ⟨y, hy, _⟩ := hu.maximum_energy hp hg hn hs
  refine (s.norm_le (hy.trans (hM _))).mpr fun x => ?_
  let D := hu.basisAt x
  rw [← hu.jet_height hs.1 x D]
  exact (PiLp.norm_apply_le _ _).trans (hu.first_bound hp hg hn hs hM x D)

theorem extension_gradient_bound (hs : s ∈ (hu.model hp hg hn).admissible)
    {M : ℝ} (hM : ∀ θ, s θ ≤ M) (hθ : θ ≠ 0) : ‖gradient (extension u s) θ‖ ≤ M := by
  obtain ⟨y, hy, he⟩ := hu.maximum_energy hp hg hn hs
  refine (le_of_sq_le_sq ?_ hy).trans (hM y)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (he _ hθ)

end StrictSupport
end KneserPoulsen
