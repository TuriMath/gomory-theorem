import Mathlib

/-!
# Gomory's theorem (mutilated chessboard), statement B

Source (Wikipedia, "Mutilated chessboard problem", read 2026-12-04; due to R. E. Gomory):
> Suppose a standard 8×8 chessboard (or checkerboard) […] More generally, if any two squares are
> removed from the chessboard, the rest can be tiled by dominoes if and only if the removed squares
> are of different colors.

Mapping, one line per part of the quote:
* "a standard 8×8 chessboard"        ↦ squares are `Fin 8 × Fin 8` (row, column).
* "colors"                            ↦ `color s = (s.1 + s.2) % 2` as natural numbers.
* "any two squares are removed"       ↦ `∀ r₁ r₂, r₁ ≠ r₂ → …` (two distinct removed squares).
* "dominoes"                          ↦ `Adjacent s t`: same row and columns differ by one, or same
                                         column and rows differ by one.
* "the rest can be tiled by dominoes" ↦ `Tileable r₁ r₂`: there is a `partner` map sending every
                                         remaining square to a remaining, adjacent square, with
                                         `partner (partner s) = s`. The dominoes are the pairs
                                         `{s, partner s}`; the involution law makes each remaining
                                         square lie in exactly one of them, and adjacency makes
                                         each pair two different, edge-sharing squares.
* "if and only if … different colors" ↦ `Tileable r₁ r₂ ↔ color r₁ ≠ color r₂`.

This is the elementary "partner function" phrasing of a domino tiling (no `Finset` of dominoes,
no graph matchings). The values of `partner` on the two removed squares are irrelevant.
-/

namespace TuriMath.GomoryTheorem.B

/-- A square of the board: (row, column), each in `0..7`. -/
abbrev Square := Fin 8 × Fin 8

/-- Colour of a square: the parity of row + column. -/
def color (s : Square) : ℕ := (s.1.val + s.2.val) % 2

/-- Two squares share an edge (horizontal or vertical neighbours). -/
def Adjacent (s t : Square) : Prop :=
  (s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val)) ∨
  (s.2 = t.2 ∧ (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val))

instance (s t : Square) : Decidable (Adjacent s t) := by unfold Adjacent; infer_instance

/-- The board with `r₁` and `r₂` removed can be tiled by dominoes: each remaining square `s` is
paired with a remaining neighbour `partner s`, and the pairing is symmetric. -/
def Tileable (r₁ r₂ : Square) : Prop :=
  ∃ partner : Square → Square, ∀ s : Square, s ≠ r₁ → s ≠ r₂ →
    partner s ≠ r₁ ∧ partner s ≠ r₂ ∧ Adjacent s (partner s) ∧ partner (partner s) = s

/-- **Gomory's theorem.** Removing two distinct squares from the 8×8 board leaves a region that can
be tiled by dominoes if and only if the two removed squares have different colours. -/
def Statement : Prop :=
  ∀ r₁ r₂ : Square, r₁ ≠ r₂ → (Tileable r₁ r₂ ↔ color r₁ ≠ color r₂)

/-! ## Sanity section -/

/-- The hypotheses can all hold at once, with different colours: (0,0) and (0,1). -/
example : ((0, 0) : Square) ≠ (0, 1) ∧ color (0, 0) ≠ color (0, 1) := by decide

/-- … and with the same colour: opposite corners (0,0) and (7,7), the classic puzzle
(0 + 0 = 0 and 7 + 7 = 14 are both even, so the theorem says "not tileable"). -/
example : ((0, 0) : Square) ≠ (7, 7) ∧ color (0, 0) = color (7, 7) := by decide

/-- Adjacency is what a domino needs: (3,4)–(3,5) and (3,4)–(4,4) are neighbours,
the diagonal (3,4)–(4,5) and the far pair (3,4)–(3,6) are not. -/
example : Adjacent (3, 4) (3, 5) ∧ Adjacent (3, 4) (4, 4) ∧
    ¬ Adjacent (3, 4) (4, 5) ∧ ¬ Adjacent (3, 4) (3, 6) := by decide

/-- No square is its own neighbour, so a `partner` can never pair a square with itself. -/
example : ∀ s : Square, ¬ Adjacent s s := by decide

set_option maxRecDepth 100000 in
/-- Each square has a different colour from each neighbour (the colouring is a real chessboard). -/
example : ∀ s t : Square, Adjacent s t → color s ≠ color t := by decide

set_option maxRecDepth 100000 in
/-- `Tileable` is not vacuous: removing (0,0) and (0,1) (different colours), an explicit tiling
exists. Row 0 pairs columns (2,3),(4,5),(6,7); every other row pairs (0,1),(2,3),(4,5),(6,7). -/
example : Tileable (0, 0) (0, 1) := by
  refine ⟨fun s => if s.1 = 0 ∧ s.2.val < 2 then s
    else (s.1, if s.2.val % 2 = 0 then s.2 + 1 else s.2 - 1), ?_⟩
  decide

/-- `Tileable` is not trivially true: with nothing paired (`partner = id`) the conditions fail. -/
example : ¬ ∀ s : Square, s ≠ (0, 0) → s ≠ (0, 1) →
    id s ≠ (0, 0) ∧ id s ≠ (0, 1) ∧ Adjacent s (id s) ∧ id (id s) = s := by decide

end TuriMath.GomoryTheorem.B
