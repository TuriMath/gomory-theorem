import Mathlib
import Theorems.GomoryTheorem.A
import Theorems.GomoryTheorem.B

/-!
# Gomory's theorem: A ↔ B

The matching formulation (A) and the partner-function formulation (B) are matched directly:
a matching `M` gives `partner s = ` the unique `M`-neighbour of `s`; a partner function gives the
subgraph with edges `s — partner s`. The colour conditions agree by unfolding.
-/

namespace TuriMath.GomoryTheorem

open SimpleGraph

lemma tile_iff (a b : Fin 8 × Fin 8) :
    (∃ M : (pathGraph 8 □ pathGraph 8).Subgraph,
        M.verts = ({a, b} : Set (Fin 8 × Fin 8))ᶜ ∧ M.IsMatching) ↔ B.Tileable a b := by
  constructor
  · rintro ⟨M, hv, hm⟩
    classical
    let partner : Fin 8 × Fin 8 → Fin 8 × Fin 8 := fun s =>
      if h : s ∈ M.verts then (hm h).choose else s
    have hp : ∀ s, s ∈ M.verts → M.Adj s (partner s) := by
      intro s h
      simp only [partner, h, dite_true]
      exact (hm h).choose_spec.1
    refine ⟨partner, fun s hs1 hs2 => ?_⟩
    have hsv : s ∈ M.verts := by
      rw [hv]; simp [hs1, hs2]
    have h1 := hp s hsv
    have h2 : partner s ∈ M.verts := M.edge_vert h1.symm
    rw [hv] at h2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
    refine ⟨h2.1, h2.2, ?_, ?_⟩
    · have := A.grid_adj_iff s (partner s) |>.mp (M.adj_sub h1)
      unfold B.Adjacent; exact this
    · have h3 := hp (partner s) (M.edge_vert h1.symm)
      exact ((hm (M.edge_vert h1.symm)).unique h3 h1.symm)
  · rintro ⟨partner, hp⟩
    refine ⟨{ verts := ({a, b} : Set (Fin 8 × Fin 8))ᶜ
              Adj := fun p q => p ≠ a ∧ p ≠ b ∧ q = partner p
              adj_sub := ?_, edge_vert := ?_, symm := ?_ }, rfl, ?_⟩
    · rintro p q ⟨h1, h2, rfl⟩
      exact (A.grid_adj_iff _ _).mpr (hp p h1 h2).2.2.1
    · rintro p q ⟨h1, h2, rfl⟩
      simp [h1, h2]
    · constructor
      rintro p q ⟨h1, h2, rfl⟩
      obtain ⟨h3, h4, -, h5⟩ := hp p h1 h2
      exact ⟨h3, h4, h5.symm⟩
    · intro v hv
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      refine ⟨partner v, ⟨hv.1, hv.2, rfl⟩, ?_⟩
      rintro w ⟨-, -, rfl⟩
      rfl

/-- Statement A is equivalent to statement B. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h r₁ r₂ hne
    have := h r₁ r₂ hne
    rw [← tile_iff]
    exact this
  · intro h a b hne
    have := h a b hne
    rw [tile_iff]
    exact this

end TuriMath.GomoryTheorem
