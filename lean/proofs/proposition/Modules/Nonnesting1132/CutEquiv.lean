import Nonnesting1132.Cuts
import Mathlib.Order.Preorder.Finite

namespace Nonnesting1132

variable {n : ℕ}

namespace Queue

def closingsBefore (q : Queue n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => q.closing i < q.opening j

private theorem closing_lt_iff_card (q : Queue n) (i j : Fin n) :
    q.closing i < q.opening j ↔ i.val < (q.closingsBefore j).card := by
  constructor
  · intro hij
    have hs : Finset.Iic i ⊆ q.closingsBefore j := by
      intro k hk
      have hki := Finset.mem_Iic.mp hk
      simp only [closingsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (q.closing_mono.monotone hki).trans_lt hij
    have hc := Finset.card_le_card hs
    simp at hc
    omega
  · intro hij
    by_contra! he
    have hs : q.closingsBefore j ⊆ Finset.Iio i := by
      intro k hk
      rw [Finset.mem_Iio]
      simp only [closingsBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_contra! hki
      exact (not_lt_of_ge (he.trans (q.closing_mono.monotone hki))) hk
    have hc := Finset.card_le_card hs
    simp at hc
    omega

def cuts (q : Queue n) : Cuts n where
  before j := (q.closingsBefore j).card
  monotone_before := by
    intro i j hij
    apply Finset.card_le_card
    simp only [closingsBefore, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ h => h.trans_le (q.opening_mono.monotone hij)
  before_le j := by
    apply Nat.le_of_not_gt
    intro h
    exact (q.opening_lt_closing j).asymm ((q.closing_lt_iff_card j j).mpr h)

theorem closing_lt_opening_iff (q : Queue n) (i j : Fin n) :
    q.closing i < q.opening j ↔ i.val < q.cuts.before j :=
  q.closing_lt_iff_card i j

theorem queue_ext {q r : Queue n} (hletter : q.letter = r.letter)
    (hcomp : ∀ i j, q.closing i < q.opening j ↔ r.closing i < r.opening j) : q = r := by
  let e : Fin (2 * n) ≃ Fin (2 * n) := q.index.symm.trans r.index
  have hmono : StrictMono e := by
    intro a b hab
    obtain ⟨a, rfl⟩ := q.index.surjective a
    obtain ⟨b, rfl⟩ := q.index.surjective b
    change q.position a < q.position b at hab
    change r.index (q.index.symm (q.index a)) < r.index (q.index.symm (q.index b))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        exact r.opening_mono (q.opening_mono.lt_iff_lt.mp hab)
      | inr j =>
        have hn : ¬ r.closing j < r.opening i := fun h =>
          (hcomp j i).mpr h |>.asymm hab
        exact lt_of_le_of_ne (le_of_not_gt hn) (r.disjoint i j)
    | inr i =>
      cases b with
      | inl j => exact (hcomp i j).mp hab
      | inr j => exact r.closing_mono (q.closing_mono.lt_iff_lt.mp hab)
  have hid : (e : Fin (2 * n) → Fin (2 * n)) = id := hmono.eq_id
  have hposition : q.position = r.position := by
    funext j
    have h := congrFun hid (q.index j)
    change r.index (q.index.symm (q.index j)) = q.index j at h
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hopen : q.opening = r.opening := funext fun j => congrFun hposition (Sum.inl j)
  have hclose : q.closing = r.closing := funext fun j => congrFun hposition (Sum.inr j)
  cases q
  cases r
  cases hletter
  cases hopen
  cases hclose
  rfl

theorem queue_cuts (q : Queue n) : q.cuts.queue q.letter = q := by
  refine queue_ext (q := q.cuts.queue q.letter) (r := q) rfl ?_
  intro i j
  exact (q.cuts.closing_lt_opening i j).trans (q.closing_lt_opening_iff i j).symm

end Queue

namespace Cuts

theorem cuts_queue (c : Cuts n) (letter : Equiv.Perm (Fin n)) :
    (c.queue letter).cuts = c := by
  have hbefore : (c.queue letter).cuts.before = c.before := by
    funext j
    have h (i : Fin n) :
        i.val < (c.queue letter).cuts.before j ↔ i.val < c.before j :=
      ((c.queue letter).closing_lt_opening_iff i j).symm.trans (c.closing_lt_opening i j)
    have h₁ := (c.queue letter).cuts.before_le j
    have h₂ := c.before_le j
    apply le_antisymm
    · by_contra! hlt
      exact (Nat.lt_irrefl _) ((h ⟨c.before j, h₂.trans_lt j.isLt⟩).mp hlt)
    · by_contra! hlt
      exact (Nat.lt_irrefl _) ((h ⟨(c.queue letter).cuts.before j, h₁.trans_lt j.isLt⟩).mpr hlt)
  generalize (c.queue letter).cuts = d at *
  cases d
  cases c
  cases hbefore
  rfl

end Cuts
end Nonnesting1132
