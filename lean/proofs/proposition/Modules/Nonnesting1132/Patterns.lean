import Target
import Mathlib.Tactic.FinCases

namespace Nonnesting1132

variable {n : ℕ}

private theorem four_strictMono {a b c d : Fin (2 * n)}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem occurs1221_iff (w : Fin (2 * n) → Fin n) :
    ElizaldeLuo.occurs w ![1, 2, 2, 1] ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w d ∧ w b = w c ∧ w a < w b := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨i 0, i 1, i 2, i 3, hi (by decide), hi (by decide), hi (by decide), ?_, ?_, ?_⟩
    · exact (hp 0 3).2.mpr (by decide)
    · exact (hp 1 2).2.mpr (by decide)
    · exact (hp 0 1).1.mpr (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, he, hlt⟩
    refine ⟨![a, b, c, d], four_strictMono hab hbc hcd, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s <;> simp [had, he] <;> omega

theorem occurs2112_iff (w : Fin (2 * n) → Fin n) :
    ElizaldeLuo.occurs w ![2, 1, 1, 2] ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w d ∧ w b = w c ∧ w b < w a := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨i 0, i 1, i 2, i 3, hi (by decide), hi (by decide), hi (by decide), ?_, ?_, ?_⟩
    · exact (hp 0 3).2.mpr (by decide)
    · exact (hp 1 2).2.mpr (by decide)
    · exact (hp 1 0).1.mpr (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, he, hlt⟩
    refine ⟨![a, b, c, d], four_strictMono hab hbc hcd, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s <;> simp [had, he] <;> omega

theorem occurs1132_iff (w : Fin (2 * n) → Fin n) :
    ElizaldeLuo.occurs w ![1, 1, 3, 2] ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w b ∧ w a < w d ∧ w d < w c := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨i 0, i 1, i 2, i 3, hi (by decide), hi (by decide), hi (by decide), ?_, ?_, ?_⟩
    · exact (hp 0 1).2.mpr (by decide)
    · exact (hp 0 3).1.mpr (by decide)
    · exact (hp 3 2).1.mpr (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hlt, hlt'⟩
    refine ⟨![a, b, c, d], four_strictMono hab hbc hcd, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s <;> simp [he] <;> omega

theorem occurs3312_iff (w : Fin (2 * n) → Fin n) :
    ElizaldeLuo.occurs w ![3, 3, 1, 2] ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w b ∧ w c < w d ∧ w d < w a := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨i 0, i 1, i 2, i 3, hi (by decide), hi (by decide), hi (by decide), ?_, ?_, ?_⟩
    · exact (hp 0 1).2.mpr (by decide)
    · exact (hp 2 3).1.mpr (by decide)
    · exact (hp 3 0).1.mpr (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hlt, hlt'⟩
    refine ⟨![a, b, c, d], four_strictMono hab hbc hcd, ?_⟩
    intro r s
    fin_cases r <;> fin_cases s <;> simp [he] <;> omega

end Nonnesting1132
