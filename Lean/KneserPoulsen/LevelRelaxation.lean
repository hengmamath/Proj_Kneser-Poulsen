module

public import KneserPoulsen.RecoveryData

/-!
Constructing all the relaxation data at a positive density level from projection and measure recovery.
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



/-- Construct the relaxations for an arbitrary nonnegative density floor.
The sequence used in the main comparison is a specialization. -/
theorem relaxation_at_density {b ε : ℝ} (hb₀ : 0 < b)
    (hε : 0 ≤ ε) (he : ε < (hu.model hp hg hn).minDensity (hu.model hp hg hn).z)
    (hproj : hu.projectionLaw hp hg hn ε b) (hrec : hu.recoveryLaw hp hg hn ε b)
    (hs : s ∈ (hu.model hp hg hn).closedClass ε) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
    ∃ Q : Relaxations (M.closedClass ε) B s M.z ε,
      (∀ w : C(Sphere n, ℝ), M.variation (dVg u) s w =
        ε * heightIntegral (dVg u) w + ∫ x, w x ∂Q.residual) ∧
      ∀ᶠ x in 𝓝 0, s + hu.parameterMap (timeAxis p) s x ∈ Q.T := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hf := hu.regular_frames hp hg hn
  let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
  have hs₀ : s ∈ M.relaxedClass ε 0 := by rw [M.relaxedClass_zero]; exact hs
  have hmono := M.relaxedClass_mono hf.unit hε
  obtain ⟨_,μ,hμ,_,hpair⟩ := hu.residual hp hg hn hε hs
  obtain ⟨f,hf₁,hf₂⟩ := hu.recovery_data hp hg hn hε (show b/8 ≤ b by linarith) hrec
  have hA : M.closedClass ε ⊆ M.relaxedClass ε (b/4) := by
    rw [← M.relaxedClass_zero]
    exact hmono (by positivity)
  have hD : -M.correctedVariation (dVg u) ε s M.z = -(∫ θ, M.z θ ∂μ) := by
    rw [SmoothShifts.correctedVariation,hpair M.z,heightIntegral_apply,add_sub_cancel_left]
  let Q : Relaxations (M.closedClass ε) B s M.z ε := {
    L := M.relaxedClass ε (b/8)
    R := M.relaxedClass ε (b/4)
    T := M.relaxedClass ε (b/2)
    margin := M.relaxedClass ε (b/16)
    original := hA
    compact := fun r _ => hu.relaxed_compact hp hg hn hε _ _ r
    continuous := M.cost_relaxed (dVg u) hf hl hv hε _
    order := fun _ hk _ hw hle hne => hu.strict_order hp hg hn hε hk hw hle hne
    shift := hu.local_shift hp hg hn hε (by linarith) s
    boundary := fun _ hw _ => hu.boundary_of_projection hp hg hn hε
      he hproj (by positivity) (by linarith) hw
    D := fun w => -M.correctedVariation (dVg u) ε w M.z
    derivative := fun _ hw => M.derivative_relaxed (dVg u) hf hl hv hd hε hw M.z_smooth
    continuous_D := M.variation_relaxed (dVg u) hf hl hv hd hε (b/2) M.z _
      (hmono (show 0 ≤ b/2 by positivity) hs₀)
    residual := μ
    finite := hμ
    variation := hD
    lower := mem_nhdsWithin_of_mem_nhds (M.stable_sub hf hl hb hε (by positivity) hs₀ M.z_smooth)
    barrier := mem_nhdsWithin_of_mem_nhds (M.stable_sub hf hl hb hε (by positivity) hs₀ hu.one_mem)
    compare := fun v hv' w hw hle => hproj (b/8) (b/4) (by positivity) (by linarith)
      (by linarith) (b/16) (by positivity) w (by rwa [show b/8-b/16 = b/16 by ring]) v hv' hle
    perturb := fun _ hw _ hψ => mem_nhdsWithin_of_mem_nhds
      (M.stable_sub hf hl hb hε (by linarith) hw (hu.smooth_test_mem hψ))
    m := dVg u
    finite_m := hu.volume_finite
    density := f
    lower_variation := hf₁
    rollback := hf₂ }
  exact ⟨Q,hpair,hu.parameter_relaxed hp hg hn hε (half_pos hb₀) hs⟩

theorem relaxation_of_projection {b : ℝ} (hb₀ : 0 < b) (k : ℕ)
    (hproj : hu.projectionLaw hp hg hn ((hu.model hp hg hn).level k) b)
    (hrec : hu.recoveryLaw hp hg hn ((hu.model hp hg hn).level k) b)
    (hs : s ∈ (hu.model hp hg hn).closedClass ((hu.model hp hg hn).level k)) :
    hu.ObstacleRelaxation hp hg hn k s :=
  hu.relaxation_at_density hp hg hn hb₀ ((hu.model hp hg hn).level_pos k).le
    ((hu.model hp hg hn).level_lt k) hproj hrec hs

end StrictSupport
end KneserPoulsen
