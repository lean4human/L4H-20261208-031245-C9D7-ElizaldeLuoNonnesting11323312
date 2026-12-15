import Nonnesting1132.Positive
import Mathlib.Algebra.BigOperators.Fin

namespace Nonnesting1132
namespace Model

variable {n : ℕ}

def zeroModel (s : Fin n → Bool) : Model n :=
  ⟨(⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩, s),
    fun _ _ _ h => (Nat.lt_irrefl 0 h).elim⟩

def ZeroModels (n : ℕ) := {m : Model n // m.lastCut = 0}

noncomputable instance : Fintype (ZeroModels n) := by
  unfold ZeroModels
  exact Fintype.ofFinite _

theorem before_eq_zero {m : Model n} (hm : m.lastCut = 0) (j : Fin (n + 1)) :
    m.cuts.before j = 0 := by
  have hj := m.cuts.monotone_before (Fin.le_last j)
  change m.cuts.before j ≤ m.lastCut at hj
  omega

noncomputable def zeroEquiv (n : ℕ) : ZeroModels n ≃ (Fin n → Bool) where
  toFun m := m.val.bits
  invFun s := ⟨zeroModel s, rfl⟩
  left_inv m := Subtype.ext (ext (funext fun j => (before_eq_zero m.property j).symm) rfl)
  right_inv _ := rfl

theorem card_zeroModels (n : ℕ) : Nat.card (ZeroModels n) = 2 ^ n := by
  rw [Nat.card_congr (zeroEquiv n)]
  simp [Nat.card_eq_fintype_card]

def CutColors (n : ℕ) (t : Fin (n + 2)) :=
  {sb : (Fin n → Bool) × Bool // 0 < t.val →
    ∀ i : Fin n, t.val ≤ i.succ.val → sb.1 i ≠ sb.2}

noncomputable instance (t : Fin (n + 2)) : Fintype (CutColors n t) := by
  unfold CutColors
  exact Fintype.ofFinite _

noncomputable def zeroExtensionEquiv (n : ℕ) :
    (Σ m : ZeroModels n, Extensions m.val) ≃ (Σ t : Fin (n + 2), CutColors n t) where
  toFun
    | ⟨m, e⟩ => ⟨e.val.1, ⟨(m.val.bits, e.val.2), e.property.2⟩⟩
  invFun
    | ⟨t, b⟩ => ⟨⟨zeroModel b.val.1, rfl⟩, ⟨(t, b.val.2), Nat.zero_le _, b.property⟩⟩
  left_inv := by
    rintro ⟨m, e⟩
    obtain ⟨s, rfl⟩ := (zeroEquiv n).symm.surjective m
    rfl
  right_inv := by rintro ⟨_, _⟩; rfl

private def cutColorsZero : CutColors n 0 ≃ (Fin n → Bool) × Bool where
  toFun sb := sb.val
  invFun sb := ⟨sb, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def cutColorsPos (t : Fin (n + 2)) (ht : 0 < t.val) :
    CutColors n t ≃ (Fin (t.val - 1) → Bool) × Bool where
  toFun sb := (fun j => sb.val.1 ⟨j.val, by have hj := j.isLt; have hb := t.isLt; omega⟩, sb.val.2)
  invFun sb := ⟨(fun i => if hi : i.val < t.val - 1 then sb.1 ⟨i.val, hi⟩ else !sb.2, sb.2), by
    intro _ i hi
    have hn : ¬ i.val < t.val - 1 := by change t.val ≤ i.val + 1 at hi; omega
    simp [hn]⟩
  left_inv sb := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      by_cases hi : i.val < t.val - 1
      · simp [hi]
      · have hc : t.val ≤ i.succ.val := by change t.val ≤ i.val + 1; omega
        simpa [hi] using (Bool.eq_not_of_ne (sb.property ht i hc)).symm
    · rfl
  right_inv sb := by
    apply Prod.ext
    · funext j
      have h := j.isLt
      simp [h]
    · rfl

theorem card_cutColors_zero : Nat.card (CutColors n 0) = 2 ^ (n + 1) := by
  rw [Nat.card_congr cutColorsZero]
  simp [Nat.card_eq_fintype_card, pow_succ]

theorem card_cutColors_pos (t : Fin (n + 2)) (ht : 0 < t.val) :
    Nat.card (CutColors n t) = 2 ^ t.val := by
  rw [Nat.card_congr (cutColorsPos t ht)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt ht)]

end Model
end Nonnesting1132
