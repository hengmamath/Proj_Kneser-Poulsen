module

public import KneserPoulsen.FeasibleTransfer

/-!
# Upper semicontinuity in the position, height jet, control and density floor

A strictly feasible Hessian whose trace is below a prescribed upper value
remains a valid competitor for all nearby data.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}
variable {ι : Type*} {l : Filter ι} {B' C' : ι → Matrix (Fin n) (Fin n) ℝ}
  {γ' ε' : ι → ℝ} {x' : ι → FirstJet n} {u' : ι → HeightJet n} {b β : ℝ}

theorem tendsto_jetPair (hB' : Tendsto B' l (𝓝 B)) (hu' : Tendsto u' l (𝓝 u)) :
    Tendsto (fun i => jetPair (B' i) (u' i)) l (𝓝 (jetPair B u)) := by
  have hf : Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × HeightJet n => jetPair z.1 z.2) :=
    jetPair_continuous continuous_fst continuous_snd
  have ht := (hf.tendsto (B, u)).comp (hB'.prodMk_nhds hu')
  simp only [Function.comp_def] at ht
  exact ht

theorem tendsto_jetDensity (hB' : Tendsto B' l (𝓝 B)) (hγ' : Tendsto γ' l (𝓝 γ))
    (hu' : Tendsto u' l (𝓝 u)) :
    Tendsto (fun i => jetDensity (B' i) (γ' i) (u' i)) l (𝓝 (jetDensity B γ u)) := by
  have hp := tendsto_jetPair hB' hu'
  exact (hγ'.div (hp.snd_nhds.pow (2*n+1)) (pow_ne_zero _ (jetLength_pos u.1).ne')).mul
    (((smooth_matrixForm n n).continuous.tendsto _).comp hp)

theorem eventually_strictJets (hγ : 0 < γ) (hu : u ∈ strictJets B γ ε)
    (hB' : Tendsto B' l (𝓝 B)) (hγ' : Tendsto γ' l (𝓝 γ))
    (hε' : Tendsto ε' l (𝓝 ε)) (hu' : Tendsto u' l (𝓝 u)) :
    ∀ᶠ i in l, u' i ∈ strictJets (B' i) (γ' i) (ε' i) := by
  have h : jetPair B u ∈ strictPairs n (ε / γ) := hu
  have hp := tendsto_jetPair hB' hu'
  have hq := (hε'.div hγ' hγ.ne').mul (hp.snd_nhds.pow (2*n+1))
  have hv := ((smooth_matrixForm n n).continuous.tendsto _).comp hp
  filter_upwards [hp.eventually (isOpen_interior.eventually_mem h.1),
    hq.eventually_lt hv h.2.2] with i hi he
  exact ⟨hi, jetLength_pos _, he⟩

theorem strict_competitor (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hC : C ∈ controls n) (hb : φ B γ ε x C < b) :
    ∃ H : symmetricMatrices n, (x, H) ∈ strictJets B γ ε ∧ pairing C H < b := by
  obtain ⟨H, hH, h⟩ := exists_pairing_lt hn hB hb
  have ht : 0 < (b - pairing C H) / 2 := by linarith
  exact ⟨_, strictJets_shift (x := x) (H := H) hn hB hγ hε hH ht,
    by rw [pairing_relax hC]; linarith⟩

theorem φ_upper (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hC : C ∈ controls n) (hB' : Tendsto B' l (𝓝 B)) (hγ' : Tendsto γ' l (𝓝 γ))
    (hε' : Tendsto ε' l (𝓝 ε)) (hx' : Tendsto x' l (𝓝 x)) (hC' : Tendsto C' l (𝓝 C))
    (hi : ∀ᶠ i in l, IsUnit (B' i)) (hc : ∀ᶠ i in l, C' i ∈ controls n)
    (hb : φ B γ ε x C < b) :
    ∀ᶠ i in l, φ (B' i) (γ' i) (ε' i) (x' i) (C' i) < b := by
  obtain ⟨H, hH, h⟩ := strict_competitor hn hB hγ hε hC hb
  have hs := eventually_strictJets hγ hH hB' hγ' hε'
    (hx'.prodMk_nhds (tendsto_const_nhds (x := H)))
  have hp : Tendsto (fun i => pairing (C' i) H) l (𝓝 (pairing C H)) :=
    ((pairing_continuous continuous_id continuous_const).tendsto _).comp hC'
  filter_upwards [hi, hc, hs, hp.eventually_lt_const h] with i h₁ h₂ h₃ h₄
  exact (φ_le hn h₁ h₂ (strictJets_subset _ _ _ h₃)).trans_lt h₄

end KneserPoulsen
