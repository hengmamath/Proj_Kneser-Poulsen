module

public import KneserPoulsen.RoundedMax

/-!
The rounded maximum satisfies a slightly relaxed constraint wherever its two arguments are admissible.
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

theorem local_max_jet (hε : 0 ≤ ε) (ht : t < d)
    (hq : q ∈ (hu.model hp hg hn).smooth) (hs : s ∈ (hu.model hp hg hn).relaxedSmooth ε t) :
    let M := hu.model hp hg hn
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : Sphere n,
      relaxJet (M.jet q x) t ∈ admissibleJets (M.frame x) (M.γ x) ε →
      relaxJet (M.jet (roundedMax δ q s) x) d ∈ admissibleJets (M.frame x) (M.γ x) ε := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  obtain ⟨K,hK,hK'⟩ := M.jet_norm_bound hl (w := 1) hu.one_mem
  obtain ⟨R,_,hr⟩ := M.jet_norm_bound hl hq
  obtain ⟨R',_,hr'⟩ := M.jet_norm_bound hl hs.1
  obtain ⟨ρ,hρ,he⟩ := M.stable_jets hf hε ht (max R R')
  filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hK)] with δ hδ
  intro x hx
  obtain ⟨a,ha,c,hc,V,hV,hh⟩ := hu.roundedMax_jet hp hg hn hδ.1 hq hs.1 x
  have ha' := sub_nonneg.mpr ha.2
  have h₁ : a + (1-a) = 1 := by ring
  let U := a • M.jet q x + (1-a) • M.jet s x
  have hU : relaxJet U t ∈ admissibleJets (M.frame x) (M.γ x) ε := by
    have h := relaxJet_mix hn (M.factor x) hε hx (hs.2 x) ha.1 ha' h₁
    rwa [← add_mul,h₁,one_mul] at h
  have hb : ‖U.1‖ ≤ max R R' := by
    have h := convex_closedBall (0 : HeightJet n) (max R R')
      (x := M.jet q x) (y := M.jet s x) (by
        rw [mem_closedBall,dist_zero_right];exact (hr x).trans (le_max_left _ _))
      (by rw [mem_closedBall,dist_zero_right];exact (hr' x).trans (le_max_right _ _))
      ha.1 ha' h₁
    rw [mem_closedBall,dist_zero_right] at h
    exact (norm_fst_le U).trans h
  have hj := he x U hb hU 1 ε (by simpa) hε (by simpa) (c • M.jet 1 x) (by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hc (hK' x) (norm_nonneg _) hδ.1.le).trans_lt
      ((lt_div_iff₀ hK).mp hδ.2))
  rw [one_smul] at hj
  rw [hh]
  exact relaxJet_add_psd (hf.unit x) (M.factor x) hε hj V hV

end StrictSupport
end KneserPoulsen
