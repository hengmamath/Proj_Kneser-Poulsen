module

public import KneserPoulsen.ControlLower

/-!
# Compact families of jets and the uniform margin

Joint continuity gives a common positive margin over all positions in
a compact set and all controls simultaneously. No constant-rank hypothesis
is imposed on the controls.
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

variable {X : Type*} [TopologicalSpace X] {s : Set X}
  {B' C' : X → Matrix (Fin n) (Fin n) ℝ} {γ' ε' t' : X → ℝ}
  {x' : X → FirstJet n} {H' : X → symmetricMatrices n}

theorem continuousOn_φ (hn : 2 ≤ n) (hB : ContinuousOn B' s) (hγ : ContinuousOn γ' s)
    (hε : ContinuousOn ε' s) (hx : ContinuousOn x' s) (hC : ContinuousOn C' s)
    (hi : ∀ p ∈ s, IsUnit (B' p)) (hp : ∀ p ∈ s, 0 < γ' p) (he : ∀ p ∈ s, 0 ≤ ε' p)
    (hc : ∀ p ∈ s, C' p ∈ controls n) :
    ContinuousOn (fun p => φ (B' p) (γ' p) (ε' p) (x' p) (C' p)) s := by
  intro p h
  exact tendsto_φ hn (hi p h) (hp p h) (he p h) (hc p h) (hB p h) (hγ p h) (hε p h)
    (hx p h) (hC p h) (eventually_mem_nhdsWithin.mono hi)
      (eventually_mem_nhdsWithin.mono hc) (eventually_mem_nhdsWithin.mono he)

theorem uniform_control_margin (hn : 2 ≤ n) (hs : IsCompact s)
    (hB : ContinuousOn B' s) (hγ : ContinuousOn γ' s) (hε : ContinuousOn ε' s)
    (hx : ContinuousOn x' s) (hH : ContinuousOn H' s) (ht : ContinuousOn t' s)
    (hi : ∀ p ∈ s, IsUnit (B' p)) (hp : ∀ p ∈ s, 0 < γ' p) (he : ∀ p ∈ s, 0 ≤ ε' p)
    (ha : ∀ p ∈ s, (x' p, H' p + t' p • (identityDirection n).1) ∈
      strictJets (B' p) (γ' p) (ε' p)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ s, ∀ C ∈ controls n,
      φ (B' p) (γ' p) (ε' p) (x' p) C - t' p + η ≤ pairing C (H' p) := by
  rcases s.eq_empty_or_nonempty with rfl | hs₀
  · exact ⟨1, one_pos, by simp⟩
  let F := fun z : X × Matrix (Fin n) (Fin n) ℝ =>
    pairing z.2 (H' z.1) - (φ (B' z.1) (γ' z.1) (ε' z.1) (x' z.1) z.2 - t' z.1)
  have hfst : MapsTo Prod.fst (s ×ˢ controls n) s := fun _ hz => hz.1
  have hφ := continuousOn_φ hn (hB.comp continuous_fst.continuousOn hfst)
    (hγ.comp continuous_fst.continuousOn hfst) (hε.comp continuous_fst.continuousOn hfst)
    (hx.comp continuous_fst.continuousOn hfst) continuous_snd.continuousOn
    (fun _ hz => hi _ hz.1) (fun _ hz => hp _ hz.1) (fun _ hz => he _ hz.1)
    (fun _ hz => hz.2)
  have hPair : Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × symmetricMatrices n =>
      pairing z.1 z.2) := pairing_continuous continuous_fst continuous_snd
  have hP := hPair.comp_continuousOn
    (continuous_snd.continuousOn.prodMk (hH.comp continuous_fst.continuousOn hfst))
  have hf := hP.sub (hφ.sub (ht.comp continuous_fst.continuousOn hfst))
  simp only [Function.comp_def] at hf
  change ContinuousOn F (s ×ˢ controls n) at hf
  obtain ⟨⟨p, C⟩, ⟨h₁, h₂⟩, hmin⟩ := (hs.prod (compact_controls n)).exists_isMinOn
    (hs₀.prod (nonempty_controls (by omega))) hf
  obtain ⟨η, hη, hm⟩ := (strictJets_iff_margin hn (hi p h₁) (hp p h₁) (he p h₁)).mp (ha p h₁)
  refine ⟨η, hη, fun q hq D hD => ?_⟩
  have hle : F (p, C) ≤ F (q, D) := hmin (show (q,D) ∈ s ×ˢ controls n from ⟨hq,hD⟩)
  dsimp only [F] at hle
  linarith [hm C h₂]

end KneserPoulsen
