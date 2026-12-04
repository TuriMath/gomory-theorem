# Gomory's theorem (mutilated chessboard)

Take the standard `8 × 8` board, with squares `Fin 8 × Fin 8` and dominoes given by the edges of the grid graph `pathGraph 8 □ pathGraph 8` (two squares sharing an edge). If two distinct squares `a` and `b` are removed, the remaining squares can be tiled by dominoes (a matching whose vertex set is exactly the complement of `{a, b}`) if and only if the removed squares have different colours, i.e. `(i + j) % 2` differs for `a` and `b`.

**Source:** Wikipedia, "Mutilated chessboard problem" (the target of "Gomory's theorem"); R. E. Gomory; R. Honsberger, *Mathematical Gems I*, MAA 1973, ch. 7.
**Status:** verified, Tier 3.

## What is checked

`Theorems/GomoryTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

**Same colour:** a tiling pairs each remaining square with its partner, and the partner map is a colour-swapping involution, so the two colours would occur equally often among the remaining squares. Removing two squares of the same colour leaves a colour count of 30 against 32, a contradiction. **Different colours:** an explicit Hamiltonian cycle of the board is checked by `decide`. Removing two squares of different colours cuts it into two arcs of even length, and each arc is paired off consecutively using an arithmetic function `g` (its properties, `g_spec`, are discharged by `omega`).

Main Mathlib lemmas: `Finset.card_bij'`, `Finset.card_erase_of_mem`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
