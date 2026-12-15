import Nonnesting1132.Records
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

namespace Nonnesting1132

variable {n : ℕ}

/-- Read the first and second occurrences in their common order. -/
structure Queue (n : ℕ) where
  letter : Equiv.Perm (Fin n)
  opening : Fin n → Fin (2 * n)
  closing : Fin n → Fin (2 * n)
  opening_mono : StrictMono opening
  closing_mono : StrictMono closing
  opening_lt_closing : ∀ j, opening j < closing j
  disjoint : ∀ i j, opening i ≠ closing j

namespace Queue

private theorem opening_ne_closing {w : Fin (2 * n) → Fin n} (positions : LetterPositions w)
    (a b : Fin n) : positions.first a ≠ positions.last b := by
  intro he
  have he' : a = b := by
    simpa only [positions.at_first, positions.at_last] using congrArg w he
  exact (positions.first_lt_last a).ne (by simpa only [← he'] using he)

noncomputable def ofPositions {w : Fin (2 * n) → Fin n} (p : LetterPositions w)
    (horder : ∀ a b, p.first a < p.first b → p.last a < p.last b) : Queue n := by
  classical
  let allFirst := Finset.univ.image p.first
  have hcard : allFirst.card = n := by
    rw [Finset.card_image_of_injective _ p.first_injective, Finset.card_univ, Fintype.card_fin]
  let e := allFirst.orderIsoOfFin hcard
  have hw : ∀ j, p.first (w (e j).val) = (e j).val := by
    intro j
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp (e j).property
    rw [← he, p.at_first]
  have hbij : Function.Bijective (fun j => w (e j).val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro i j he
    change w (e i).val = w (e j).val at he
    apply e.injective
    apply Subtype.ext
    rw [← hw i, ← hw j, he]
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j => w (e j).val) hbij
  refine ⟨perm, p.first ∘ perm, p.last ∘ perm, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change p.first (w (e i).val) < p.first (w (e j).val)
    rw [hw, hw]
    exact e.strictMono hij
  · intro i j hij
    apply horder
    change p.first (w (e i).val) < p.first (w (e j).val)
    rw [hw, hw]
    exact e.strictMono hij
  · exact fun j => p.first_lt_last (perm j)
  · exact fun i j => opening_ne_closing p (perm i) (perm j)

def position (q : Queue n) : Fin n ⊕ Fin n → Fin (2 * n) :=
  Sum.elim q.opening q.closing

private theorem position_injective (q : Queue n) : Function.Injective q.position := by
  intro p r h
  cases p with
  | inl i =>
    cases r with
    | inl j => exact congrArg Sum.inl (q.opening_mono.injective h)
    | inr j => exact (q.disjoint i j h).elim
  | inr i =>
    cases r with
    | inl j => exact (q.disjoint j i h.symm).elim
    | inr j => exact congrArg Sum.inr (q.closing_mono.injective h)

noncomputable def index (q : Queue n) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) := by
  apply Equiv.ofBijective q.position
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨q.position_injective, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩

noncomputable def word (q : Queue n) (p : Fin (2 * n)) : Fin n :=
  Sum.elim q.letter q.letter (q.index.symm p)

@[simp] theorem word_opening (q : Queue n) (j : Fin n) : q.word (q.opening j) = q.letter j := by
  change Sum.elim q.letter q.letter (q.index.symm (q.index (Sum.inl j))) = _
  rw [q.index.symm_apply_apply]
  rfl

@[simp] theorem word_closing (q : Queue n) (j : Fin n) : q.word (q.closing j) = q.letter j := by
  change Sum.elim q.letter q.letter (q.index.symm (q.index (Sum.inr j))) = _
  rw [q.index.symm_apply_apply]
  rfl

theorem covers (q : Queue n) (p : Fin (2 * n)) :
    p = q.opening (q.letter.symm (q.word p)) ∨ p = q.closing (q.letter.symm (q.word p)) := by
  have h := q.index.apply_symm_apply p
  unfold word
  cases hindex : q.index.symm p with
  | inl j =>
    rw [hindex] at h
    change q.opening j = p at h
    exact Or.inl (by simpa only [Sum.elim_inl, Equiv.symm_apply_apply] using h.symm)
  | inr j =>
    rw [hindex] at h
    change q.closing j = p at h
    exact Or.inr (by simpa only [Sum.elim_inr, Equiv.symm_apply_apply] using h.symm)

def letterPositions (q : Queue n) : LetterPositions q.word where
  first a := q.opening (q.letter.symm a)
  last a := q.closing (q.letter.symm a)
  first_lt_last a := q.opening_lt_closing (q.letter.symm a)
  at_first a := by simp
  at_last a := by simp
  covers := q.covers

theorem nonnesting (q : Queue n) :
    ¬ ElizaldeLuo.occurs q.word ![1, 2, 2, 1] ∧ ¬ ElizaldeLuo.occurs q.word ![2, 1, 1, 2] :=
  q.letterPositions.order_iff_nonnesting.mp fun _ _ h =>
    q.closing_mono (q.opening_mono.lt_iff_lt.mp h)

theorem double (q : Queue n) (a : Fin n) : (Finset.univ.filter fun i => q.word i = a).card = 2 := by
  classical
  have hs : (Finset.univ.filter fun i => q.word i = a) =
      {q.opening (q.letter.symm a), q.closing (q.letter.symm a)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      simpa only [h] using q.covers p
    · rintro (rfl | rfl) <;> simp
  rw [hs]
  simp [q.disjoint]

end Queue

end Nonnesting1132
