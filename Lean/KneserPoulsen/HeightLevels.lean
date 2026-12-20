module

public import KneserPoulsen.HeightCompact

/-!
§§6.3 and 8.2. Nested convex classes and a positive sequence of density bounds.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

def strictClass (ε : ℝ) : Set C(Sphere n, ℝ) :=
  {s | s ∈ P.smooth ∧ ∀ x, P.jet s x ∈ strictJets (P.frame x) (P.γ x) ε}

theorem strictClass_subset (ε : ℝ) : P.strictClass ε ⊆ P.smoothClass ε :=
  fun _ hs => ⟨hs.1, fun x => strictJets_subset _ _ _ (hs.2 x)⟩

theorem smoothClass_convex (h : P.AffineJets) (hε : 0 ≤ ε) : Convex ℝ (P.smoothClass ε) := by
  intro f hf g hg a b ha hb hab
  have he : a = 1 - b := by linarith
  rw [he, show (1-b) • f + b • g = f + b • (g-f) by module]
  obtain ⟨hv, hj⟩ := h _ hf.1 _ hg.1 b ⟨hb, by linarith⟩
  refine ⟨hv, fun x => ?_⟩
  rw [hj, ← he]
  exact convex_admissibleJets P.dimension (P.factor x) hε (hf.2 x) (hg.2 x) ha hb hab

theorem closedClass_convex (h : P.AffineJets) (hε : 0 ≤ ε) : Convex ℝ (P.closedClass ε) :=
  (P.smoothClass_convex h hε).closure

theorem z_strict : P.z ∈ P.strictClass 0 :=
  ⟨P.z_smooth, fun x => ambient_strict P.dimension _ (P.ambient x)⟩

theorem shift_strict (hs : s ∈ P.admissible) (ht : 0 < t) : s + t • P.z ∈ P.strictClass 0 := by
  refine ⟨P.translate s hs.1 _ ht.le, fun x => ?_⟩
  rw [P.shift_jet s hs.1 _ ht.le]
  exact strict_ambient_shift P.dimension (hs.2 x) (P.ambient x) ht

def minDensity (s : C(Sphere n, ℝ)) :=
  sInf (range (fun x => jetDensity (P.frame x) (P.γ x) (P.jet s x)))

theorem strictClass_floor (hs : s ∈ P.strictClass 0) :
    0 < P.minDensity s ∧ ∀ x, P.minDensity s ≤ jetDensity (P.frame x) (P.γ x) (P.jet s x) := by
  have : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (P.continuous_density _ hs.1).continuousOn
  have h : IsLeast (range (fun x => jetDensity (P.frame x) (P.γ x) (P.jet s x)))
      (jetDensity (P.frame y) (P.γ y) (P.jet s y)) :=
    ⟨mem_range_self _, by rintro _ ⟨x, rfl⟩; exact hy (mem_univ _)⟩
  unfold minDensity
  rw [h.csInf_eq]
  exact ⟨((strictJets_iff (P.factor y) le_rfl).mp (hs.2 y)).2, fun x => hy (mem_univ x)⟩

theorem strictClass_of_lt (hs : s ∈ P.strictClass 0) (hε : 0 ≤ ε)
    (hlt : ε < P.minDensity s) : s ∈ P.strictClass ε := by
  refine ⟨hs.1, fun x => (strictJets_iff (P.factor x) hε).mpr ⟨?_, ?_⟩⟩
  · exact ((strictJets_iff (P.factor x) le_rfl).mp (hs.2 x)).1
  · exact hlt.trans_le ((P.strictClass_floor hs).2 x)

def level (k : ℕ) : ℝ := P.minDensity P.z / ((k : ℝ) + 2)

theorem level_pos (k : ℕ) : 0 < P.level k :=
  div_pos (P.strictClass_floor P.z_strict).1 (by positivity)

theorem level_lt (k : ℕ) : P.level k < P.minDensity P.z :=
  div_lt_self (P.strictClass_floor P.z_strict).1 (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem tendsto_level : Tendsto P.level atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_mono
    (fun k => show (k : ℝ) ≤ k + 2 from le_add_of_nonneg_right (by norm_num))
    tendsto_natCast_atTop_atTop

theorem z_strict_level (k : ℕ) : P.z ∈ P.strictClass (P.level k) :=
  P.strictClass_of_lt P.z_strict (P.level_pos k).le (P.level_lt k)

theorem z_closed_level (k : ℕ) : P.z ∈ P.closedClass (P.level k) :=
  subset_closure (P.strictClass_subset _ (P.z_strict_level k))

end SmoothShifts
end KneserPoulsen
