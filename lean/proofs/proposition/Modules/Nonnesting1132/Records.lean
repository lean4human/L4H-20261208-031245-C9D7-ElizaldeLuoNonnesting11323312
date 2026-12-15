import Nonnesting1132.Positions

namespace Nonnesting1132

variable {n : ℕ}

/-- The record property says that each new letter is below all previous letters
or above all previous letters. -/
def Records (letter : Fin n → Fin n) : Prop :=
  ∀ j, (∀ i, i < j → letter i < letter j) ∨ (∀ i, i < j → letter j < letter i)

theorem records_of_no_between {letter : Fin n → Fin n} (hinj : Function.Injective letter)
    (h : ∀ a b j, a < b → b < j →
      ¬ (letter a < letter j ∧ letter j < letter b) ∧
      ¬ (letter b < letter j ∧ letter j < letter a)) : Records letter := by
  intro j
  by_cases habove : ∀ i, i < j → letter i < letter j
  · exact Or.inl habove
  · right
    push Not at habove
    obtain ⟨b, hbj, hjb⟩ := habove
    have hjb' : letter j < letter b := lt_of_le_of_ne hjb (fun he => hbj.ne (hinj he).symm)
    intro i hij
    by_contra! hji
    have hij' : letter i < letter j := lt_of_le_of_ne hji (fun he => hij.ne (hinj he))
    rcases lt_trichotomy i b with hib | rfl | hbi
    · exact (h i b j hib hbj).1 ⟨hij', hjb'⟩
    · exact (not_lt_of_gt hjb') hij'
    · exact (h b i j hbi hij).2 ⟨hij', hjb'⟩

end Nonnesting1132
