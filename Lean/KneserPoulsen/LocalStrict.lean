module

public import KneserPoulsen.StrictInvariant
public import KneserPoulsen.LocalRaise

/-!
§6.2. Strict admissibility persists for nearby points and small smooth perturbations.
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


open scoped Matrix.Norms.L2Operator
open Garding
open Metric

variable {q w k v : C(Sphere n,ℝ)} {ε t d δ c : ℝ} {x : Sphere n}

include hu in
theorem perturbed_jet_continuous (hq : q ∈ heights u) (hk : k ∈ heights u) (hv : v ∈ heights u)
    (t : ℝ) : Continuous (fun z : (ℝ × ℝ × Sphere n) × FrameSpace u =>
      relaxJet (z.2.D.jet (extension u (q + z.1.1 • k + z.1.2.1 • v))) t) := by
  have hc (s : C(Sphere n,ℝ)) (hs : s ∈ heights u) :
      Continuous (fun z : (ℝ × ℝ × Sphere n) × FrameSpace u =>
        z.2.D.jet (extension u s)) :=
    (FrameSpace.continuous_jet hu hs).comp continuous_snd
  have hj : Continuous (fun z : (ℝ × ℝ × Sphere n) × FrameSpace u =>
      z.2.D.jet (extension u (q + z.1.1 • k + z.1.2.1 • v))) := by
    convert ((hc q hq).add (continuous_fst.fst.smul (hc k hk))).add
      (continuous_fst.snd.fst.smul (hc v hv)) using 1
    funext z
    have hz := ne_zero_of_mem_unit_sphere z.2.x
    rw [extension_line, z.2.D.jet_line (heights_line hq hk _) hv hz hu,
      extension_line, z.2.D.jet_line hq hk hz hu]
    rfl
  exact hj.fst.prodMk (hj.snd.add continuous_const)

theorem strict_near (hε : 0 ≤ ε) (hq : q ∈ heights u) (hk : k ∈ heights u) (hv : v ∈ heights u)
    (ha : let M := hu.model hp hg hn
      relaxJet (M.jet q x) t ∈ strictJets (M.frame x) (M.γ x) ε) :
    ∀ᶠ z : ℝ × ℝ × Sphere n in 𝓝 (0,0,x),
      let M := hu.model hp hg hn
      relaxJet (M.jet (q + z.1 • k + z.2.1 • v) z.2.2) t ∈
        strictJets (M.frame z.2.2) (M.γ z.2.2) ε := by
  let := FrameSpace.compact hu
  have h : ∀ᶠ z : ℝ × ℝ × Sphere n in 𝓝 (0,0,x), ∀ a : FrameSpace u, a ∈ univ →
      a.x = z.2.2 → relaxJet (a.D.jet (extension u (q + z.1 • k + z.2.1 • v))) t ∈
        strictJets a.D.frame (massConstant n * a.D.second.det) ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    rintro ⟨y,D⟩ -
    by_cases he : y = x
    · subst y
      have hg' := (hu.model hp hg hn).factor x
      have h₁ := (hu.basisAt x).strict_change D hu (norm_eq_of_mem_sphere x)
        (F := extension u q) (t := t) hq hε hg' ha
      have h₂ : 0 < massConstant n * D.second.det := by
        rw [D.second_det hu (norm_eq_of_mem_sphere x), ← (hu.basisAt x).second_det hu
          (norm_eq_of_mem_sphere x)]
        exact hg'
      have ht := (hu.perturbed_jet_continuous hq hk hv t).tendsto
        ((0,0,x), ⟨x,D⟩)
      simp only [zero_smul, add_zero] at ht
      filter_upwards [eventually_strictJets h₂ h₁
        (((FrameSpace.continuous_frame hu).comp continuous_snd).tendsto ((0,0,x), ⟨x,D⟩))
        ((continuous_const.mul ((FrameSpace.continuous_second hu).matrix_det.comp
          continuous_snd)).tendsto _) tendsto_const_nhds ht] with z hz _
      exact hz
    have ho : IsOpen {z : (ℝ × ℝ × Sphere n) × FrameSpace u | z.2.x ≠ z.1.2.2} :=
      isOpen_ne_fun (FrameSpace.continuous_x.comp continuous_snd) continuous_fst.snd.snd
    filter_upwards [ho.eventually_mem (x := ((0,0,x),⟨y,D⟩)) he] with z hz hzx
    exact (hz hzx).elim
  filter_upwards [h] with z hz
  exact hz ⟨_,hu.basisAt z.2.2⟩ trivial rfl

end StrictSupport
end KneserPoulsen
