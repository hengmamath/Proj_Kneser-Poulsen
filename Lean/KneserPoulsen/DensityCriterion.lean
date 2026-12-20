module

public import KneserPoulsen.ProjectionLaw

/-!
Both global inequalities follow from the density recovery statement for the concrete family.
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


def DensityCriterion : Prop :=
  let := hu.volume_finite
  let M := hu.model hp hg hn
  ∀ b : ℝ, 0 < b → M.Rollback b → ∀ ε : ℝ, 0 < ε → ε < M.minDensity M.z →
    M.DensityRecovery (dVg u) ε b

theorem projection_of_recovery (h : hu.DensityCriterion hp hg hn) :
    hu.ProjectionInputs hp hg hn := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hf := hu.regular_frames hp hg hn
  obtain ⟨b,hb,hr⟩ := M.exists_rollback hf
  refine ⟨b,hb,hu.projection_law hp hg hn hr le_rfl,fun k => ?_⟩
  exact ⟨hu.projection_law hp hg hn hr (M.level_pos k).le,
    M.recovery_of_density (dVg u) hl hv hd hf (M.level_pos k).le
      (h b hb hr _ (M.level_pos k) (M.level_lt k))⟩

end StrictSupport

open StrictSupport

def AllDensityCriteria (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (u : Space (n+1) → ℝ) (hu : StrictSupport u)
    (p : Space (n+1)) (hp : ‖p‖ < 1) (hg : Separated u p), hu.DensityCriterion hp hg hn

theorem both_of_recovery (h : ∀ n : ℕ, 2 ≤ n → AllDensityCriteria n) : TheoremA ∧ TheoremB :=
  both_of_projection fun n hn hdim u hu p hp hg =>
    hu.projection_of_recovery hp hg hdim (h n hn hdim u hu p hp hg)

end KneserPoulsen
