import Nonnesting1132.Signs

namespace Nonnesting1132

namespace Queue

variable {n : ℕ}

theorem word_ofPositions {w : Fin (2 * n) → Fin n} (p : LetterPositions w)
    (horder : ∀ a b, p.first a < p.first b → p.last a < p.last b) :
    (ofPositions p horder).word = w := by
  let q := ofPositions p horder
  funext k
  rcases q.covers k with hk | hk
  · have hk' : k = p.first (q.word k) := by
      change k = p.first (q.letter (q.letter.symm (q.word k))) at hk
      simpa only [Equiv.apply_symm_apply] using hk
    exact ((congrArg w hk').trans (p.at_first _)).symm
  · have hk' : k = p.last (q.word k) := by
      change k = p.last (q.letter (q.letter.symm (q.word k))) at hk
      simpa only [Equiv.apply_symm_apply] using hk
    exact ((congrArg w hk').trans (p.at_last _)).symm

theorem word_injective : Function.Injective (word : Queue n → _) := by
  intro q r he
  let e := q.letter.trans r.letter.symm
  have hpos (j : Fin n) :
      q.opening j = r.opening (e j) ∧ q.closing j = r.closing (e j) := by
    have heq : r.word (q.opening j) = r.word (q.closing j) := by
      rw [← he, q.word_opening, q.word_closing]
    obtain ⟨ha, hb⟩ := r.letterPositions.occurrence_pair (q.opening_lt_closing j) heq
    have hw : r.word (q.opening j) = q.letter j := by rw [← he, q.word_opening]
    change q.opening j = r.opening (r.letter.symm (r.word (q.opening j))) at ha
    change q.closing j = r.closing (r.letter.symm (r.word (q.opening j))) at hb
    rw [hw] at ha hb
    exact ⟨ha, hb⟩
  have hmono : StrictMono e := by
    intro i j hij
    apply r.opening_mono.lt_iff_lt.mp
    rw [← (hpos i).1, ← (hpos j).1]
    exact q.opening_mono hij
  have hid : (e : Fin n → Fin n) = id := hmono.eq_id
  have hfix (j : Fin n) : e j = j := congrFun hid j
  have hletter : q.letter = r.letter := by
    apply Equiv.ext
    intro j
    have hj := congrArg r.letter (hfix j)
    simpa [e] using hj
  apply queue_ext hletter
  intro i j
  rw [(hpos i).2, (hpos j).1, hfix i, hfix j]

end Queue

def Compatible {n : ℕ} (c : Cuts (n + 1)) (s : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → 0 < c.before j.succ → c.before j.succ ≤ i.succ.val →
    s i ≠ s j

theorem compatible_iff_no_overlap {n : ℕ} (c : Cuts (n + 1))
    {p : Equiv.Perm (Fin (n + 1))} (hp : Records p) :
    Compatible c (signs p) ↔ ¬ (c.queue p).forbiddenOverlap := by
  constructor
  · intro hc
    rintro ⟨h, i, j, hhi, hij, hco, hoc, hval⟩
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le h).trans_lt hhi))
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le i'.succ).trans_lt hij))
    have ht : h.val < c.before j'.succ := (c.closing_lt_opening _ _).mp hco
    have hue : c.before j'.succ ≤ i'.succ.val := (c.opening_lt_closing _ _).mp hoc
    apply hc i' j' (Fin.succ_lt_succ_iff.mp hij) (Nat.zero_le h.val |>.trans_lt ht) hue
    rcases hval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ((lt_letter_iff_sign hp hhi).mp h₁).trans ((lt_letter_iff_sign hp hij).mp h₂).symm
    · exact ((lt_letter_iff_not_sign hp hhi).mp h₂).trans
        ((lt_letter_iff_not_sign hp hij).mp h₁).symm
  · intro hn i j hij hpos hle heq
    have h₀ : (0 : Fin (n + 1)) < i.succ := Fin.pos_iff_ne_zero.mpr i.succ_ne_zero
    have h₁ : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
    refine hn ⟨0, i.succ, j.succ, h₀, h₁, (c.closing_lt_opening _ _).mpr hpos,
      (c.opening_lt_closing _ _).mpr hle, ?_⟩
    cases hs : signs p j
    · exact Or.inr ⟨(lt_letter_iff_not_sign hp h₁).mpr hs,
        (lt_letter_iff_not_sign hp h₀).mpr (heq.trans hs)⟩
    · exact Or.inl ⟨(lt_letter_iff_sign hp h₀).mpr (heq.trans hs),
        (lt_letter_iff_sign hp h₁).mpr hs⟩

def Model (n : ℕ) := {cs : Cuts (n + 1) × (Fin n → Bool) // Compatible cs.1 cs.2}

abbrev Words (n : ℕ) := {w : Fin (2 * n) → Fin n // ElizaldeLuo.admissible w}

noncomputable def toWord (n : ℕ) (m : Model n) : Words (n + 1) := by
  let p := (recordEquiv n).symm m.val.2
  let q := m.val.1.queue p.val
  have hs : signs p.val = m.val.2 := (recordEquiv n).apply_symm_apply _
  have ho : ¬ q.forbiddenOverlap := (compatible_iff_no_overlap _ p.property).mp (hs ▸ m.property)
  exact ⟨q.word, q.double, q.nonnesting.1, q.nonnesting.2,
    q.avoiding_of_records_and_no_overlap p.property ho |>.1,
    q.avoiding_of_records_and_no_overlap p.property ho |>.2⟩

noncomputable def modelEquiv (n : ℕ) : Model n ≃ Words (n + 1) := by
  apply Equiv.ofBijective (toWord n)
  constructor
  · intro l r he
    let p := (recordEquiv n).symm l.val.2
    let p' := (recordEquiv n).symm r.val.2
    have hq : l.val.1.queue p.val = r.val.1.queue p'.val :=
      Queue.word_injective (congrArg Subtype.val he)
    have hcuts : l.val.1 = r.val.1 := by
      have h := congrArg Queue.cuts hq
      simpa only [Cuts.cuts_queue] using h
    have hletter : p = p' := Subtype.ext (congrArg Queue.letter hq)
    exact Subtype.ext (Prod.ext hcuts ((recordEquiv n).symm.injective hletter))
  · intro w
    let pos := LetterPositions.ofCounts w.val w.property.1
    have ho := pos.order_iff_nonnesting.mpr ⟨w.property.2.1, w.property.2.2.1⟩
    let q := Queue.ofPositions pos ho
    have hw : q.word = w.val := Queue.word_ofPositions pos ho
    have h13 : ¬ ElizaldeLuo.occurs q.word ![1, 1, 3, 2] := hw.symm ▸ w.property.2.2.2.1
    have h31 : ¬ ElizaldeLuo.occurs q.word ![3, 3, 1, 2] := hw.symm ▸ w.property.2.2.2.2
    have hr := q.records_of_avoiding h13 h31
    have hcompat : Compatible q.cuts (signs q.letter) := by
      apply (compatible_iff_no_overlap _ hr).mpr
      rw [q.queue_cuts]
      exact q.no_forbiddenOverlap h13 h31
    refine ⟨⟨(q.cuts, signs q.letter), hcompat⟩, Subtype.ext ?_⟩
    change (q.cuts.queue ((recordEquiv n).symm (signs q.letter)).val).word = _
    have hs : (recordEquiv n).symm (signs q.letter) = ⟨q.letter, hr⟩ :=
      (recordEquiv n).symm_apply_apply ⟨q.letter, hr⟩
    rw [hs, q.queue_cuts]
    exact hw

end Nonnesting1132
