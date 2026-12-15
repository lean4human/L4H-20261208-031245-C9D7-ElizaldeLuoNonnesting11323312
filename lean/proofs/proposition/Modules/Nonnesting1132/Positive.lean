import Nonnesting1132.Append

namespace Nonnesting1132
namespace Model

variable {n : ℕ}

private theorem lastCut_le (m : Model n) : m.lastCut ≤ n :=
  m.cuts.before_le (Fin.last n)

private theorem positiveExtension_ge (m : Model n) (hm : 0 < m.lastCut)
    (e : Extensions m) : n ≤ e.val.1.val := by
  by_contra! hsmall
  let t := e.val.1.val
  have hpos : 0 < t := hm.trans_le e.property.1
  let a : Fin n := ⟨t - 1, by omega⟩
  let z : Fin n := ⟨n - 1, by omega⟩
  have haz : a < z := by change t - 1 < n - 1; omega
  have hz : z.succ = Fin.last n := by
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  have hta : a.succ.val = t := by
    change t - 1 + 1 = t
    omega
  have hz' : t ≤ z.succ.val := by rw [hz]; exact hsmall.le
  have hma : m.lastCut ≤ a.succ.val := by rw [hta]; exact e.property.1
  have ha := e.property.2 hpos a hta.ge
  have hb := e.property.2 hpos z hz'
  have hn := m.property a z haz (by rwa [hz]) (by rwa [hz])
  exact hn ((Bool.eq_not_of_ne ha).trans (Bool.eq_not_of_ne hb).symm)

private def positiveInl (m : Model n) (b : Bool) : Extensions m :=
  ⟨(Fin.last (n + 1), b), m.lastCut_le.trans (Nat.le_succ n),
    fun _ i hi => by change n + 1 ≤ i.val + 1 at hi; omega⟩

private def positiveInr (m : Model n) (hm : 0 < m.lastCut) : Extensions m := by
  have hn : 0 < n := hm.trans_le m.lastCut_le
  let z : Fin n := ⟨n - 1, by omega⟩
  refine ⟨(⟨n, by omega⟩, !m.bits z), m.lastCut_le, fun _ i hi => ?_⟩
  have he : i = z := by
    apply Fin.ext
    change n ≤ i.val + 1 at hi
    change i.val = n - 1
    omega
  rw [he]
  change m.bits z ≠ (!m.bits z)
  cases m.bits z <;> decide

noncomputable def positiveExtensions (m : Model n) (hm : 0 < m.lastCut) :
    Bool ⊕ Unit ≃ Extensions m := by
  let f : Bool ⊕ Unit → Extensions m := Sum.elim m.positiveInl (fun _ => m.positiveInr hm)
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    have hcut := congrArg (fun e : Extensions m => e.val.1.val) hxy
    have hbit := congrArg (fun e : Extensions m => e.val.2) hxy
    cases x <;> cases y
    · exact congrArg Sum.inl hbit
    · change n + 1 = n at hcut
      omega
    · change n = n + 1 at hcut
      omega
    · simp
  · intro e
    have hge := m.positiveExtension_ge hm e
    have hlt := e.val.1.isLt
    have hcases : e.val.1.val = n ∨ e.val.1.val = n + 1 := by omega
    rcases hcases with h | h
    · refine ⟨Sum.inr (), Subtype.ext (Prod.ext (Fin.ext h.symm) ?_)⟩
      have hn : 0 < n := hm.trans_le m.lastCut_le
      let z : Fin n := ⟨n - 1, by omega⟩
      change (!m.bits z) = e.val.2
      have hz : e.val.1.val ≤ z.succ.val := by
        rw [h]
        change n ≤ n - 1 + 1
        omega
      exact (Bool.eq_not_of_ne (Ne.symm (e.property.2 (h.symm ▸ hn) z hz))).symm
    · exact ⟨Sum.inl e.val.2, Subtype.ext (Prod.ext (Fin.ext h.symm) rfl)⟩

theorem card_positiveExtensions (m : Model n) (hm : 0 < m.lastCut) :
    Nat.card (Extensions m) = 3 := by
  rw [← Nat.card_congr (m.positiveExtensions hm)]
  simp [Nat.card_eq_fintype_card]

end Model
end Nonnesting1132
