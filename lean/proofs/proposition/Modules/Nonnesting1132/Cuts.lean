import Nonnesting1132.Avoidance
import Mathlib.Order.Interval.Finset.Fin

namespace Nonnesting1132

variable {n : ℕ}

structure Cuts (n : ℕ) where
  before : Fin n → ℕ
  monotone_before : Monotone before
  before_le : ∀ j, before j ≤ j.val

namespace Cuts

def startsBefore (c : Cuts n) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => c.before j ≤ i

private theorem startsBefore_subset (c : Cuts n) {i k : ℕ} (hik : i ≤ k) :
    c.startsBefore i ⊆ c.startsBefore k := by
  simp only [startsBefore, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun _ h => h.trans hik

def opening (c : Cuts n) (j : Fin n) : Fin (2 * n) :=
  ⟨j.val + c.before j, by have h := c.before_le j; omega⟩

def closing (c : Cuts n) (i : Fin n) : Fin (2 * n) :=
  ⟨i.val + (c.startsBefore i.val).card, by
    have h : (c.startsBefore i.val).card ≤ n := by
      simpa using Finset.card_le_univ (c.startsBefore i.val)
    omega⟩

theorem opening_mono (c : Cuts n) : StrictMono c.opening := by
  intro i j hij
  have h := c.monotone_before hij.le
  change i.val + c.before i < j.val + c.before j
  exact Nat.add_lt_add_of_lt_of_le hij h

theorem closing_mono (c : Cuts n) : StrictMono c.closing := by
  intro i j hij
  have h := Finset.card_le_card (c.startsBefore_subset hij.le)
  change i.val + (c.startsBefore i.val).card < j.val + (c.startsBefore j.val).card
  exact Nat.add_lt_add_of_lt_of_le hij h

private theorem card_startsBefore_le (c : Cuts n) {i : ℕ} {j : Fin n}
    (h : i < c.before j) : (c.startsBefore i).card ≤ j.val := by
  have hsub : c.startsBefore i ⊆ Finset.Iio j := by
    intro k hk
    rw [Finset.mem_Iio]
    simp only [startsBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra! hkj
    exact (not_le_of_gt h) ((c.monotone_before hkj).trans hk)
  simpa using Finset.card_le_card hsub

private theorem lt_card_startsBefore (c : Cuts n) {i : ℕ} {j : Fin n}
    (h : c.before j ≤ i) : j.val < (c.startsBefore i).card := by
  have hsub : Finset.Iic j ⊆ c.startsBefore i := by
    intro k hk
    rw [Finset.mem_Iic] at hk
    simp only [startsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (c.monotone_before hk).trans h
  have hcard := Finset.card_le_card hsub
  simp at hcard
  omega

theorem closing_lt_opening (c : Cuts n) (i j : Fin n) :
    c.closing i < c.opening j ↔ i.val < c.before j := by
  have hlt (h : i.val < c.before j) : c.closing i < c.opening j := by
    have hc := c.card_startsBefore_le h
    change i.val + (c.startsBefore i.val).card < j.val + c.before j
    omega
  have hgt (h : c.before j ≤ i.val) : c.opening j < c.closing i := by
    have hc := c.lt_card_startsBefore h
    change j.val + c.before j < i.val + (c.startsBefore i.val).card
    omega
  exact ⟨fun h => lt_of_not_ge (fun he => (hgt he).asymm h), hlt⟩

theorem opening_lt_closing (c : Cuts n) (j i : Fin n) :
    c.opening j < c.closing i ↔ c.before j ≤ i.val := by
  constructor
  · intro h
    exact Nat.le_of_not_gt fun h' => h.asymm ((c.closing_lt_opening i j).mpr h')
  · intro h
    have hc := c.lt_card_startsBefore h
    change j.val + c.before j < i.val + (c.startsBefore i.val).card
    omega

def queue (c : Cuts n) (letters : Equiv.Perm (Fin n)) : Queue n :=
  ⟨letters, c.opening, c.closing, c.opening_mono, c.closing_mono,
    fun j => (c.opening_lt_closing j j).mpr (c.before_le j),
    fun i j he => by
      rcases lt_or_ge j.val (c.before i) with h | h
      · exact ((c.closing_lt_opening j i).mpr h).ne he.symm
      · exact ((c.opening_lt_closing i j).mpr h).ne he⟩

end Cuts
end Nonnesting1132
