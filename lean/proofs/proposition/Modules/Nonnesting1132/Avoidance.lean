import Nonnesting1132.Queue

namespace Nonnesting1132

namespace Queue

variable {n : ℕ}

theorem records_of_avoiding (q : Queue n)
    (h13 : ¬ ElizaldeLuo.occurs q.word ![1, 1, 3, 2])
    (h31 : ¬ ElizaldeLuo.occurs q.word ![3, 3, 1, 2]) : Records q.letter := by
  apply records_of_no_between q.letter.injective
  intro a b j hab hbj
  constructor
  · intro ⟨haj, hjb⟩
    apply h13
    exact (occurs1132_iff q.word).mpr ⟨q.opening a, q.closing a, q.closing b, q.closing j,
      q.opening_lt_closing a, q.closing_mono hab, q.closing_mono hbj,
      by simp, by simpa using haj, by simpa using hjb⟩
  · intro ⟨hbj', hja⟩
    apply h31
    exact (occurs3312_iff q.word).mpr ⟨q.opening a, q.closing a, q.closing b, q.closing j,
      q.opening_lt_closing a, q.closing_mono hab, q.closing_mono hbj,
      by simp, by simpa using hbj', by simpa using hja⟩

def forbiddenOverlap (q : Queue n) : Prop :=
  ∃ h i j : Fin n, h < i ∧ i < j ∧
    q.closing h < q.opening j ∧ q.opening j < q.closing i ∧
    ((q.letter h < q.letter i ∧ q.letter i < q.letter j) ∨
     (q.letter j < q.letter i ∧ q.letter i < q.letter h))

theorem no_forbiddenOverlap (q : Queue n)
    (h13 : ¬ ElizaldeLuo.occurs q.word ![1, 1, 3, 2])
    (h31 : ¬ ElizaldeLuo.occurs q.word ![3, 3, 1, 2]) : ¬ q.forbiddenOverlap := by
  rintro ⟨h, i, j, _, _, hclose, hopen, hab | hab⟩
  · apply h13
    exact (occurs1132_iff q.word).mpr ⟨q.opening h, q.closing h, q.opening j, q.closing i,
      q.opening_lt_closing h, hclose, hopen, by simp, by simpa using hab.1, by simpa using hab.2⟩
  · apply h31
    exact (occurs3312_iff q.word).mpr ⟨q.opening h, q.closing h, q.opening j, q.closing i,
      q.opening_lt_closing h, hclose, hopen, by simp, by simpa using hab.1, by simpa using hab.2⟩

private theorem after_closing (q : Queue n) {h : Fin n} {p : Fin (2 * n)}
    (hp : q.closing h < p) : h < q.letter.symm (q.word p) := by
  rcases q.covers p with hp' | hp'
  · apply q.closing_mono.lt_iff_lt.mp
    exact hp.trans_le (hp'.le.trans (q.opening_lt_closing _).le)
  · exact q.closing_mono.lt_iff_lt.mp (hp.trans_le hp'.le)

private theorem reversed_order (q : Queue n) {i j : Fin n} (hij : i < j)
    {p r : Fin (2 * n)} (hp : q.word p = q.letter j) (hr : q.word r = q.letter i)
    (hpr : p < r) : p = q.opening j ∧ r = q.closing i := by
  have hpo := q.covers p
  have hro := q.covers r
  rw [hp, Equiv.symm_apply_apply] at hpo
  rw [hr, Equiv.symm_apply_apply] at hro
  rcases hpo with rfl | rfl <;> rcases hro with rfl | rfl
  · exact (not_lt_of_gt (q.opening_mono hij) hpr).elim
  · exact ⟨rfl, rfl⟩
  · exact (not_lt_of_gt ((q.opening_mono hij).trans (q.opening_lt_closing j)) hpr).elim
  · exact (not_lt_of_gt (q.closing_mono hij) hpr).elim

private theorem record_between_impossible (q : Queue n) (hr : Records q.letter)
    {h i j : Fin n} (hhi : h < i) (hij : i < j) :
    ¬ (q.letter h < q.letter j ∧ q.letter j < q.letter i) ∧
    ¬ (q.letter i < q.letter j ∧ q.letter j < q.letter h) := by
  rcases hr j with habove | hbelow
  · exact ⟨fun hh => (habove i hij).asymm hh.2,
      fun hh => (habove h (hhi.trans hij)).asymm hh.2⟩
  · exact ⟨fun hh => (hbelow h (hhi.trans hij)).asymm hh.1,
      fun hh => (hbelow i hij).asymm hh.1⟩

theorem avoiding_of_records_and_no_overlap (q : Queue n) (hr : Records q.letter)
    (ho : ¬ q.forbiddenOverlap) :
    ¬ ElizaldeLuo.occurs q.word ![1, 1, 3, 2] ∧
      ¬ ElizaldeLuo.occurs q.word ![3, 3, 1, 2] := by
  rw [occurs1132_iff, occurs3312_iff]
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hac, hdc⟩
    have hb := (q.letterPositions.occurrence_pair hab he).2
    change b = q.closing (q.letter.symm (q.word a)) at hb
    let h := q.letter.symm (q.word a)
    let i := q.letter.symm (q.word d)
    let j := q.letter.symm (q.word c)
    have hhi : h < i := q.after_closing (hb ▸ hbc.trans hcd)
    have hhj : h < j := q.after_closing (hb ▸ hbc)
    have ha : q.letter h = q.word a := q.letter.apply_symm_apply _
    have hi : q.letter i = q.word d := q.letter.apply_symm_apply _
    have hj : q.letter j = q.word c := q.letter.apply_symm_apply _
    have hai : q.letter h < q.letter i := by simpa only [ha, hi] using hac
    have hij' : q.letter i < q.letter j := by simpa only [hi, hj] using hdc
    rcases lt_trichotomy i j with hij | heq | hji
    · obtain ⟨hopen, hclose⟩ := q.reversed_order hij hj.symm hi.symm hcd
      have hbo : q.closing h < q.opening j := (hb.symm.trans_lt hbc).trans_le hopen.le
      have hoc : q.opening j < q.closing i := (hopen.symm.trans_lt hcd).trans_le hclose.le
      exact ho ⟨h, i, j, hhi, hij, hbo, hoc, Or.inl ⟨hai, hij'⟩⟩
    · exact hij'.ne (congrArg q.letter heq)
    · exact (q.record_between_impossible hr hhj hji).1 ⟨hai, hij'⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hcd', hda⟩
    have hb := (q.letterPositions.occurrence_pair hab he).2
    change b = q.closing (q.letter.symm (q.word a)) at hb
    let h := q.letter.symm (q.word a)
    let i := q.letter.symm (q.word d)
    let j := q.letter.symm (q.word c)
    have hhi : h < i := q.after_closing (hb ▸ hbc.trans hcd)
    have hhj : h < j := q.after_closing (hb ▸ hbc)
    have ha : q.letter h = q.word a := q.letter.apply_symm_apply _
    have hi : q.letter i = q.word d := q.letter.apply_symm_apply _
    have hj : q.letter j = q.word c := q.letter.apply_symm_apply _
    have hih : q.letter i < q.letter h := by simpa only [ha, hi] using hda
    have hji' : q.letter j < q.letter i := by simpa only [hi, hj] using hcd'
    rcases lt_trichotomy i j with hij | heq | hji
    · obtain ⟨hopen, hclose⟩ := q.reversed_order hij hj.symm hi.symm hcd
      have hbo : q.closing h < q.opening j := (hb.symm.trans_lt hbc).trans_le hopen.le
      have hoc : q.opening j < q.closing i := (hopen.symm.trans_lt hcd).trans_le hclose.le
      exact ho ⟨h, i, j, hhi, hij, hbo, hoc, Or.inr ⟨hji', hih⟩⟩
    · exact hji'.ne (congrArg q.letter heq).symm
    · exact (q.record_between_impossible hr hhj hji).2 ⟨hji', hih⟩

end Queue

end Nonnesting1132
