import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-- A classical occurrence preserves strict comparisons and equalities on an increasing
tuple of positions. -/
def ElizaldeLuo.occurs {n : ℕ} (w : Fin (2 * n) → Fin n)
    (pattern : Fin 4 → ℕ) : Prop :=
  ∃ i : Fin 4 → Fin (2 * n), StrictMono i ∧
    ∀ r s : Fin 4,
      (w (i r) < w (i s) ↔ pattern r < pattern s) ∧
      (w (i r) = w (i s) ↔ pattern r = pattern s)

/-- The words on `Fin n` with two of each letter, no nested pair of equal-letter arcs,
and no occurrence of either `1132` or `3312`. -/
def ElizaldeLuo.admissible {n : ℕ} (w : Fin (2 * n) → Fin n) : Prop :=
  (∀ a : Fin n, (Finset.univ.filter fun i => w i = a).card = 2) ∧
    ¬ ElizaldeLuo.occurs w ![1, 2, 2, 1] ∧
    ¬ ElizaldeLuo.occurs w ![2, 1, 1, 2] ∧
    ¬ ElizaldeLuo.occurs w ![1, 1, 3, 2] ∧
    ¬ ElizaldeLuo.occurs w ![3, 3, 1, 2]

/-- The cardinality of the avoidance class in Table 4, fourth entry. -/
noncomputable def ElizaldeLuo.count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin (2 * n) → Fin n => ElizaldeLuo.admissible w).card

/-- The empty word contributes one. For positive sizes the table's formula is written
with its subtraction term moved to the left. -/
def wishpool_target_prop : Prop :=
  ElizaldeLuo.count 0 = 1 ∧
    ∀ n : ℕ, ElizaldeLuo.count (n + 1) + 3 * 2 ^ n = 3 ^ (n + 1) + 1
