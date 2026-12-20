module

public import KneserPoulsen.HessianSlice

/-!
# The support function φ and the exact inequality (control)

The first-order data have unconstrained domain. The infimum is finite
for every control and is convex in the first-order data. The equivalence
with translated Hessians holds for any real translation.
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

def φ (B : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) (x : FirstJet n)
    (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (pairing C '' hessians B γ ε x)

theorem pairing_lower (hn : 2 ≤ n) (hB : IsUnit B) (hC : C ∈ controls n)
    (hH : H ∈ hessians B γ ε x) : -(x 0) ≤ pairing C H := by
  have hp := trace_pair_nonneg hC.1 (hessian_lower hn hB hH).posSemidef
  change 0 ≤ pairing C (H + x 0 • (identityDirection n).1) at hp
  rw [pairing_relax hC] at hp
  linarith

theorem glb_φ (hn : 2 ≤ n) (hB : IsUnit B) (hC : C ∈ controls n)
    (γ ε : ℝ) (x : FirstJet n) :
    IsGLB (pairing C '' hessians B γ ε x) (φ B γ ε x C) := by
  refine isGLB_csInf ((nonempty_hessians hn hB γ ε x).image _) ⟨-(x 0), ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  exact pairing_lower hn hB hC hH

theorem φ_lower (hn : 2 ≤ n) (hB : IsUnit B) (hC : C ∈ controls n)
    (γ ε : ℝ) (x : FirstJet n) : -(x 0) ≤ φ B γ ε x C := by
  apply (glb_φ hn hB hC γ ε x).2
  rintro _ ⟨H, hH, rfl⟩
  exact pairing_lower hn hB hC hH

theorem φ_le (hn : 2 ≤ n) (hB : IsUnit B) (hC : C ∈ controls n)
    (hH : H ∈ hessians B γ ε x) : φ B γ ε x C ≤ pairing C H :=
  (glb_φ hn hB hC γ ε x).1 (mem_image_of_mem _ hH)

theorem exists_pairing_lt (hn : 2 ≤ n) (hB : IsUnit B) {b : ℝ}
    (hb : φ B γ ε x C < b) :
    ∃ H ∈ hessians B γ ε x, pairing C H < b := by
  obtain ⟨_, ⟨H, hH, rfl⟩, hh⟩ := exists_lt_of_csInf_lt
    ((nonempty_hessians hn hB γ ε x).image (pairing C)) hb
  exact ⟨H, hH, hh⟩

theorem hessians_iff_controls (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    H ∈ hessians B γ ε x ↔ ∀ C ∈ controls n, φ B γ ε x C ≤ pairing C H := by
  refine ⟨fun hH _ hC => φ_le hn hB hC hH, ?_⟩
  intro h
  by_contra hH
  obtain ⟨C, hC, hlt⟩ := separate_control (nonempty_hessians hn hB γ ε x)
    (convex_hessians hn hγ hε) (closed_hessians _ _ _ _)
    (fun _ hW => hessians_add hB hγ hε hW) hH
  exact hlt.not_ge (h C hC)

theorem eq_control (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε) :
    (x, H + t • (identityDirection n).1) ∈ admissibleJets B γ ε ↔
      ∀ C ∈ controls n, φ B γ ε x C - t ≤ pairing C H := by
  rw [← show H + t • (identityDirection n).1 ∈ hessians B γ ε x ↔
      (x, H + t • (identityDirection n).1) ∈ admissibleJets B γ ε from Iff.rfl,
    hessians_iff_controls hn hB hγ hε]
  exact forall_congr' fun _ => forall_congr' fun hC => by
    rw [pairing_relax hC, sub_le_iff_le_add]

theorem convex_φ (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hC : C ∈ controls n) : ConvexOn ℝ univ (fun x => φ B γ ε x C) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨H, hH, hp⟩ := exists_pairing_lt hn hB (lt_add_of_pos_right (φ B γ ε x C) hr)
  obtain ⟨K, hK, hq⟩ := exists_pairing_lt hn hB (lt_add_of_pos_right (φ B γ ε y C) hr)
  have hW : a • H + b • K ∈ hessians B γ ε (a • x + b • y) :=
    convex_admissibleJets (B := B) hn hγ hε (x := (x,H)) (y := (y,K)) hH hK ha hb hab
  refine (φ_le hn hB hC hW).trans ?_
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hp.le ha, mul_le_mul_of_nonneg_left hq.le hb,
    congrArg (fun z => z * r) hab]

end KneserPoulsen
