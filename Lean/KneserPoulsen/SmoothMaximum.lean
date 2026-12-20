module

public import KneserPoulsen.RelaxedLimit

/-!
Uniform smoothing of a maximum and its geometric jet decomposition.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator
open Garding


open Hyperbolic Radial Flat

def smoothSup (δ : ℝ) (s w : C(Sphere n, ℝ)) : C(Sphere n, ℝ) :=
  w + ⟨fun x => smoothPositive δ ((s-w) x),by
    unfold smoothPositive
    fun_prop⟩

theorem smoothSup_limit (s w : C(Sphere n, ℝ)) :
    Tendsto (fun δ => smoothSup δ s w) (𝓝[>] 0) (𝓝 (s ⊔ w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  refine lt_of_le_of_lt ((ContinuousMap.dist_le hδ.1.le).mpr ?_) hδ.2
  intro x
  rw [Real.dist_eq]
  change |w x + smoothPositive δ (s x-w x) - max (s x) (w x)| ≤ δ
  obtain ⟨h₁,h₂⟩ := smoothPositive.approximation hδ.1 (s x-w x)
  rw [show max (s x) (w x) = w x + max (s x-w x) 0 by
    rw [add_max,add_sub_cancel,add_zero]]
  rw [abs_le]
  constructor <;> linarith [hδ.1]

theorem relaxJet_add_psd {B : Matrix (Fin n) (Fin n) ℝ} {γ ε t : ℝ} {u : HeightJet n}
    (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : relaxJet u t ∈ admissibleJets B γ ε) (V : symmetricMatrices n) (hV : V.val.PosSemidef) :
    relaxJet (u + (0,V)) t ∈ admissibleJets B γ ε := by
  change (u.1+0,u.2+V+t • (identityDirection n).1) ∈ admissibleJets B γ ε
  rw [add_zero,add_right_comm]
  exact hessians_add (x := u.1) (H := u.2+t • (identityDirection n).1) hB hγ hε hu V hV

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}
variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


variable {w : C(Sphere n, ℝ)} {δ : ℝ}

theorem smoothSup_mem (hδ : 0 < δ)
    (hs : s ∈ (hu.model hp hg hn).smooth) (hw : w ∈ (hu.model hp hg hn).smooth) :
    smoothSup δ s w ∈ (hu.model hp hg hn).smooth := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  exact M.add_smooth hl hw (hu.scalar_mem (smoothPositive.smooth hδ) (M.sub_smooth hl hs hw))

theorem smoothSup_jet (hδ : 0 < δ)
    (hs : s ∈ (hu.model hp hg hn).smooth) (hw : w ∈ (hu.model hp hg hn).smooth) (x : Sphere n) :
    let M := hu.model hp hg hn
    ∃ a ∈ Icc (0:ℝ) 1, ∃ c : ℝ, |c| ≤ δ ∧ ∃ V : symmetricMatrices n, V.val.PosSemidef ∧
      M.jet (smoothSup δ s w) x =
        a • M.jet s x + (1-a) • M.jet w x + c • M.jet 1 x + (0,V) := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hh := M.sub_smooth hl hs hw
  have hφ := smoothPositive.smooth hδ
  obtain ⟨V,hV,h⟩ := hu.scalar_jet hφ hh x (hu.basisAt x) (smoothPositive.convex hδ _)
  let a := deriv (smoothPositive δ) ((s-w) x)
  let c := smoothPositive δ ((s-w) x) - (s-w) x*a
  refine ⟨a,smoothPositive.slope hδ _,c,smoothPositive.error hδ _,V,hV,?_⟩
  change M.jet (w+scalarHeight hφ (s-w)) x = _
  change M.jet (scalarHeight hφ (s-w)) x = a • M.jet (s-w) x + c • M.jet 1 x + (0,V) at h
  have he : M.jet (s-w) x = M.jet s x - M.jet w x := by
    have hh' := hl.jet_line _ hs _ hw (-1) x
    rw [show s + (-1 : ℝ) • w = s-w by module] at hh'
    rw [hh']
    module
  rw [M.add_jet hl hw (hu.scalar_mem hφ hh),h,he]
  module

end StrictSupport
end KneserPoulsen
