import Nonnesting1132.Patterns
import Mathlib.Data.Finset.Sort

namespace Nonnesting1132

variable {n : ℕ}

/-- There are exactly two positions of each letter, listed in their order in the word. -/
structure LetterPositions (w : Fin (2 * n) → Fin n) where
  first : Fin n → Fin (2 * n)
  last : Fin n → Fin (2 * n)
  first_lt_last : ∀ a, first a < last a
  at_first : ∀ a, w (first a) = a
  at_last : ∀ a, w (last a) = a
  covers : ∀ p, p = first (w p) ∨ p = last (w p)

namespace LetterPositions

noncomputable def ofCounts (w : Fin (2 * n) → Fin n)
    (hcount : ∀ a : Fin n, (Finset.univ.filter fun i => w i = a).card = 2) :
    LetterPositions w := by
  classical
  let fiber (a : Fin n) : Finset (Fin (2 * n)) := Finset.univ.filter fun p => w p = a
  let pair (a : Fin n) : Fin 2 ≃o fiber a := (fiber a).orderIsoOfFin (hcount a)
  refine ⟨fun a => (pair a 0).val, fun a => (pair a 1).val, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (pair a).strictMono (show (0 : Fin 2) < 1 by decide)
  · intro a
    exact (Finset.mem_filter.mp (pair a 0).property).2
  · intro a
    exact (Finset.mem_filter.mp (pair a 1).property).2
  · intro p
    obtain ⟨i, hi⟩ := (pair (w p)).surjective ⟨p, by simp [fiber]⟩
    have heq := congrArg Subtype.val hi
    fin_cases i
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm

theorem first_injective {w : Fin (2 * n) → Fin n} (p : LetterPositions w) :
    Function.Injective p.first := by
  intro a b h
  simpa only [p.at_first] using congrArg w h

theorem last_injective {w : Fin (2 * n) → Fin n} (p : LetterPositions w) :
    Function.Injective p.last := by
  intro a b h
  simpa only [p.at_last] using congrArg w h

theorem occurrence_pair {w : Fin (2 * n) → Fin n} (p : LetterPositions w)
    {i j : Fin (2 * n)} (hij : i < j) (hword : w i = w j) :
    i = p.first (w i) ∧ j = p.last (w i) := by
  have hpos := p.first_lt_last (w i)
  rcases p.covers i with hi | hi
  · rcases p.covers j with hj | hj
    · rw [← hword, ← hi] at hj
      subst j
      exact (lt_irrefl _ hij).elim
    · exact ⟨hi, hj.trans (congrArg p.last hword.symm)⟩
  · rcases p.covers j with hj | hj
    · rw [← hword] at hj
      omega
    · rw [← hword, ← hi] at hj
      subst j
      exact (lt_irrefl _ hij).elim

theorem order_iff_nonnesting {w : Fin (2 * n) → Fin n} (p : LetterPositions w) :
    (∀ a b, p.first a < p.first b → p.last a < p.last b) ↔
      ¬ ElizaldeLuo.occurs w ![1, 2, 2, 1] ∧ ¬ ElizaldeLuo.occurs w ![2, 1, 1, 2] := by
  rw [occurs1221_iff, occurs2112_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hil, he, _⟩
      obtain ⟨hi, hl⟩ := p.occurrence_pair (hij.trans (hjk.trans hkl)) hil
      obtain ⟨hj, hk⟩ := p.occurrence_pair hjk he
      rw [hi, hj] at hij
      rw [hk, hl] at hkl
      exact (not_lt_of_gt (h _ _ hij)) hkl
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hil, he, _⟩
      obtain ⟨hi, hl⟩ := p.occurrence_pair (hij.trans (hjk.trans hkl)) hil
      obtain ⟨hj, hk⟩ := p.occurrence_pair hjk he
      rw [hi, hj] at hij
      rw [hk, hl] at hkl
      exact (not_lt_of_gt (h _ _ hij)) hkl
  · rintro ⟨h12, h21⟩ a b hab
    by_contra hlast
    have hne : a ≠ b := fun h => (lt_irrefl (p.first a)) (h ▸ hab)
    have hba : p.last b < p.last a :=
      lt_of_le_of_ne (le_of_not_gt hlast) (fun h => hne (p.last_injective h).symm)
    have hb := p.first_lt_last b
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply h12
      exact ⟨p.first a, p.first b, p.last b, p.last a, hab, hb, hba,
        (p.at_first _).trans (p.at_last _).symm,
        (p.at_first _).trans (p.at_last _).symm,
        by simpa only [p.at_first] using hlt⟩
    · apply h21
      exact ⟨p.first a, p.first b, p.last b, p.last a, hab, hb, hba,
        (p.at_first _).trans (p.at_last _).symm,
        (p.at_first _).trans (p.at_last _).symm,
        by simpa only [p.at_first] using hgt⟩

end LetterPositions

end Nonnesting1132
