import Mathlib
import Theorems.GomoryTheorem.A
import Theorems.GomoryTheorem.B
import Theorems.GomoryTheorem.Equiv

/-!
# Gomory's theorem: proof

* Same colour ⇒ not tileable: `partner` is a colour-swapping involution on the remaining squares,
  so they have equally many squares of each colour; but 32 + 32 squares minus two of one colour
  leaves 30 vs 32.
* Different colours ⇒ tileable: a Hamiltonian cycle `cyc` of the board; colours alternate along it.
  Removing two squares at positions `x`, `y` (odd distance) leaves two arcs of even length,
  paired off consecutively.
-/

set_option maxRecDepth 100000

namespace TuriMath.GomoryTheorem

open B

/-- Hamiltonian cycle of the 8×8 board. -/
def cyc (n : Fin 64) : Square :=
  if n.val < 8 then (0, ⟨n.val % 8, by omega⟩)
  else if n.val < 57 then
    (⟨1 + (n.val - 8) / 7 % 7, by omega⟩,
     ⟨if (n.val - 8) / 7 % 2 = 0 then 7 - (n.val - 8) % 7 else 1 + (n.val - 8) % 7, by split <;> omega⟩)
  else (⟨(64 - n.val) % 8, by omega⟩, 0)

lemma cyc_surj : ∀ s : Square, ∃ n, cyc n = s := by decide
lemma cyc_inj : ∀ m n : Fin 64, cyc m = cyc n → m = n := by decide
lemma cyc_color : ∀ n : Fin 64, color (cyc n) = n.val % 2 := by decide
lemma cyc_adj : ∀ n : Fin 64, Adjacent (cyc n) (cyc (n + 1)) := by decide

lemma adjacent_symm {s t : Square} (h : Adjacent s t) : Adjacent t s := by
  unfold Adjacent at *; omega

lemma cyc_adj' (p q : Fin 64) (h : q.val = (p.val + 1) % 64 ∨ p.val = (q.val + 1) % 64) :
    Adjacent (cyc p) (cyc q) := by
  rcases h with h | h
  · have : q = p + 1 := Fin.ext (by rw [Fin.val_add]; simpa using h)
    subst this; exact cyc_adj p
  · have : p = q + 1 := Fin.ext (by rw [Fin.val_add]; simpa using h)
    subst this; exact adjacent_symm (cyc_adj q)

/-- relative pairing on arcs: `d` is the (odd) offset of the second removed square. -/
def g (d r : ℕ) : ℕ :=
  if r < d then (if r % 2 = 1 then r + 1 else r - 1)
  else (if (r - d) % 2 = 1 then r + 1 else r - 1)

lemma g_spec (d r : ℕ) (hd : d % 2 = 1) (hd1 : d < 64) (hr : 1 ≤ r) (hr2 : r < 64) (hrd : r ≠ d) :
    1 ≤ g d r ∧ g d r < 64 ∧ g d r ≠ d ∧ g d (g d r) = r ∧
      (g d r = r + 1 ∨ g d r + 1 = r) := by
  unfold g
  split_ifs <;> omega

lemma tileable_of_diff (r₁ r₂ : Square) (h : color r₁ ≠ color r₂) : Tileable r₁ r₂ := by
  obtain ⟨x, hx⟩ := cyc_surj r₁
  obtain ⟨y, hy⟩ := cyc_surj r₂
  subst hx hy
  rw [cyc_color, cyc_color] at h
  set d : ℕ := (y.val + 64 - x.val) % 64 with hd
  let σ : Fin 64 → Fin 64 := fun p =>
    ⟨(x.val + g d ((p.val + 64 - x.val) % 64)) % 64, Nat.mod_lt _ (by norm_num)⟩
  have key : ∀ p : Fin 64, p ≠ x → p ≠ y →
      σ p ≠ x ∧ σ p ≠ y ∧ (((σ p).val = (p.val + 1) % 64 ∨ p.val = ((σ p).val + 1) % 64)) ∧
        σ (σ p) = p := by
    intro p hpx hpy
    have h1 : p.val ≠ x.val := fun e => hpx (Fin.ext e)
    have h2 : p.val ≠ y.val := fun e => hpy (Fin.ext e)
    have hp := p.isLt; have hx := x.isLt; have hy := y.isLt
    have hr : 1 ≤ (p.val + 64 - x.val) % 64 := by omega
    have hrd : (p.val + 64 - x.val) % 64 ≠ d := by omega
    obtain ⟨g1, g2, g3, g4, g5⟩ := g_spec d ((p.val + 64 - x.val) % 64) (by omega) (by omega) hr
      (by omega) hrd
    simp only [σ, ne_eq, Fin.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · have e : ((x.val + g d ((p.val + 64 - x.val) % 64)) % 64 + 64 - x.val) % 64
          = g d ((p.val + 64 - x.val) % 64) := by omega
      rw [e, g4]; omega
  refine ⟨fun s => if hs : ∃ n, cyc n = s then cyc (σ hs.choose) else s, fun s hs1 hs2 => ?_⟩
  obtain ⟨n, rfl⟩ := cyc_surj s
  have hex : ∃ m, cyc m = cyc n := ⟨n, rfl⟩
  have hc : hex.choose = n := cyc_inj _ _ hex.choose_spec
  have hnx : n ≠ x := fun e => hs1 (by rw [e])
  have hny : n ≠ y := fun e => hs2 (by rw [e])
  obtain ⟨k1, k2, k3, k4⟩ := key n hnx hny
  simp only [dif_pos hex, hc]
  have hex2 : ∃ m, cyc m = cyc (σ n) := ⟨_, rfl⟩
  have hc2 : hex2.choose = σ n := cyc_inj _ _ hex2.choose_spec
  refine ⟨fun e => k1 (cyc_inj _ _ e), fun e => k2 (cyc_inj _ _ e), cyc_adj' _ _ k3, ?_⟩
  simp only [dif_pos hex2, hc2, k4]

lemma not_tileable_of_same (r₁ r₂ : Square) (hne : r₁ ≠ r₂) (h : color r₁ = color r₂) :
    ¬ Tileable r₁ r₂ := by
  classical
  rintro ⟨partner, hp⟩
  let T : ℕ → Finset Square := fun c => Finset.univ.filter fun s => s ≠ r₁ ∧ s ≠ r₂ ∧ color s = c
  have hflip : ∀ s, color (partner s) ≠ color s → True := fun _ _ => trivial
  have adj_color : ∀ s t : Square, Adjacent s t → color s ≠ color t := by decide
  have hcard : (T 0).card = (T 1).card := by
    apply Finset.card_bij' (fun s _ => partner s) (fun s _ => partner s)
    · intro s hs
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨a, b, c, -⟩ := hp s hs.1 hs.2.1
      have := adj_color _ _ c
      have : color s < 2 := by unfold color; omega
      have : color (partner s) < 2 := by unfold color; omega
      exact ⟨a, b, by omega⟩
    · intro s hs
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨a, b, c, -⟩ := hp s hs.1 hs.2.1
      have := adj_color _ _ c
      have : color s < 2 := by unfold color; omega
      have : color (partner s) < 2 := by unfold color; omega
      exact ⟨a, b, by omega⟩
    · intro s hs
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (hp s hs.1 hs.2.1).2.2.2
    · intro s hs
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (hp s hs.1 hs.2.1).2.2.2
  have F : ∀ c, (Finset.univ.filter fun s : Square => color s = c).card = 32 ∨ c ≥ 2 := by
    intro c
    by_cases hc : c < 2
    · left; interval_cases c <;> decide
    · right; omega
  have big : ∀ c, color r₁ = c → color r₂ = c → c < 2 → (T c).card = 30 := by
    intro c h1 h2 hc
    have : T c = ((Finset.univ.filter fun s : Square => color s = c).erase r₁).erase r₂ := by
      ext s; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · rcases F c with hF | hF
      · rw [hF]
      · omega
    · simp [h1]
    · simp [h2, Ne.symm hne]
  have small : ∀ c, color r₁ ≠ c → color r₂ ≠ c → c < 2 → (T c).card = 32 := by
    intro c h1 h2 hc
    have : T c = Finset.univ.filter fun s : Square => color s = c := by
      ext s; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · tauto
      · intro hs; exact ⟨fun e => h1 (by rw [← e]; exact hs), fun e => h2 (by rw [← e]; exact hs), hs⟩
    rw [this]
    rcases F c with hF | hF
    · exact hF
    · omega
  have c1 : color r₁ < 2 := by unfold color; omega
  have : color r₁ = 0 ∨ color r₁ = 1 := by omega
  rcases this with h0 | h0
  · have := big 0 h0 (h ▸ h0) (by norm_num)
    have := small 1 (by omega) (by omega) (by norm_num)
    omega
  · have := big 1 h0 (h ▸ h0) (by norm_num)
    have := small 0 (by omega) (by omega) (by norm_num)
    omega

theorem B_main : B.Statement := fun r₁ r₂ hne =>
  ⟨fun ht hc => not_tileable_of_same r₁ r₂ hne hc ht,
   fun hc => tileable_of_diff r₁ r₂ hc⟩

/-- Gomory's theorem. -/
theorem main : A.Statement := equiv.mpr B_main

end TuriMath.GomoryTheorem
