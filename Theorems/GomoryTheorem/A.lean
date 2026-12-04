import Mathlib

/-!
# Gomory's theorem (mutilated chessboard): statement A

Formalizer A (Noether), written blind to statement B.

Source (Wikipedia, "Mutilated chessboard problem", read 2026-12-04; due to R. E. Gomory):
> More generally, if any two squares are removed from the chessboard, the rest can be tiled by
> dominoes if and only if the removed squares are of different colors.

Choices:
* Board: `Fin 8 × Fin 8`, square `(i, j)` = row `i`, column `j`. The source says the standard 8×8 board.
* Colour: the parity `(i + j) % 2` of the coordinates, as natural numbers. This is the standard
  chessboard colouring; which parity is called "black" does not matter, only equal vs different.
* Dominoes: a domino covers two squares sharing an edge, i.e. an edge of the grid graph
  `pathGraph 8 □ pathGraph 8` (Mathlib's box product of two 8-vertex paths). Its adjacency is
  "same row and columns differ by 1, or same column and rows differ by 1"; the lemma
  `grid_adj_iff` below proves this, so no diagonal or distant pairs count.
* Tiling: a set of dominoes such that every remaining square lies in exactly one domino and no
  domino touches a removed square. In Mathlib terms: a subgraph `M` of the grid graph with
  `M.IsMatching` (every vertex of `M` has exactly one `M`-neighbour) and `M.verts = {a, b}ᶜ`
  (the vertices covered are exactly the squares not removed). The dominoes are `M`'s edges.
* "Any two squares": two *distinct* squares `a ≠ b`, quantified over all such pairs.
* "If and only if": both directions are stated, as one `↔`.
-/

namespace TuriMath.GomoryTheorem.A

open SimpleGraph

/-- Gomory's theorem.

Source → Lean, one line each:
* "the chessboard" → squares `Fin 8 × Fin 8`.
* "any two squares are removed" → `∀ a b, a ≠ b → …`; the remaining squares are `{a, b}ᶜ`.
* "the rest can be tiled by dominoes" → `∃ M : (pathGraph 8 □ pathGraph 8).Subgraph,
  M.verts = {a, b}ᶜ ∧ M.IsMatching` (dominoes = edges of `M`, each an edge-sharing pair).
* "if and only if" → `↔`.
* "the removed squares are of different colors" →
  `(a.1.val + a.2.val) % 2 ≠ (b.1.val + b.2.val) % 2`.
-/
def Statement : Prop :=
  ∀ a b : Fin 8 × Fin 8, a ≠ b →
    ((∃ M : (pathGraph 8 □ pathGraph 8).Subgraph,
        M.verts = ({a, b} : Set (Fin 8 × Fin 8))ᶜ ∧ M.IsMatching) ↔
      (a.1.val + a.2.val) % 2 ≠ (b.1.val + b.2.val) % 2)

/-! ## Sanity section -/

/-- The grid graph joins exactly the edge-sharing pairs of squares. -/
lemma grid_adj_iff (p q : Fin 8 × Fin 8) :
    (pathGraph 8 □ pathGraph 8).Adj p q ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) := by
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
  tauto

/-- The hypothesis (two distinct squares) can hold: e.g. two neighbouring corner-row squares. -/
example : ((0, 0) : Fin 8 × Fin 8) ≠ (0, 1) := by decide

/-- The tiling notion is not vacuous: removing `(0,0)` and `(0,1)` (different colours) leaves a
board tiled by horizontal dominoes `{(i, 2k), (i, 2k+1)}`, all but the one removed. -/
example : ∃ M : (pathGraph 8 □ pathGraph 8).Subgraph,
    M.verts = ({(0, 0), (0, 1)} : Set (Fin 8 × Fin 8))ᶜ ∧ M.IsMatching := by
  refine ⟨{ verts := ({(0, 0), (0, 1)} : Set (Fin 8 × Fin 8))ᶜ
            Adj := fun p q => p.1 = q.1 ∧ p.2.val / 2 = q.2.val / 2 ∧ p ≠ q ∧
              ¬ (p.1.val = 0 ∧ p.2.val / 2 = 0)
            adj_sub := ?_, edge_vert := ?_, symm := ?_ }, rfl, ?_⟩
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h1, h2, hne, -⟩
    simp only at h1 h2
    subst h1
    rw [grid_adj_iff]
    left
    refine ⟨rfl, ?_⟩
    simp only
    have : p2 ≠ q2 := fun h => hne (by rw [h])
    have := Fin.val_ne_of_ne this
    omega
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨-, -, -, h0⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      not_or, not_and]
    constructor <;> rintro rfl rfl <;> simp at h0
  · constructor
    rintro p q ⟨h1, h2, hne, h0⟩
    refine ⟨h1.symm, h2.symm, hne.symm, ?_⟩
    rw [← h1, ← h2]; exact h0
  · rintro ⟨p1, p2⟩ hp
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      not_or, not_and] at hp
    let w : Fin 8 := ⟨if p2.val % 2 = 0 then p2.val + 1 else p2.val - 1, by split <;> omega⟩
    refine ⟨(p1, w), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [w]; split <;> omega
    · intro h
      have := congrArg (fun x : Fin 8 × Fin 8 => x.2.val) h
      simp only [w] at this; split at this <;> omega
    · rintro ⟨h1, h2⟩
      simp only at h2
      have : p1 = 0 := Fin.ext h1
      subst this
      have : p2.val = 0 ∨ p2.val = 1 := by omega
      rcases this with h | h
      · exact hp.1 rfl (Fin.ext h)
      · exact hp.2 rfl (Fin.ext h)
    · rintro ⟨q1, q2⟩ ⟨h1, h2, hne, -⟩
      simp only at h1 h2
      subst h1
      have : p2 ≠ q2 := fun h => hne (by rw [h])
      have := Fin.val_ne_of_ne this
      ext <;> simp only [w]
      split <;> omega

end TuriMath.GomoryTheorem.A
