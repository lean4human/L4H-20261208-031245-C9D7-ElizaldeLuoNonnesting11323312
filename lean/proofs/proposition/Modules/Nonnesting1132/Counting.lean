import Nonnesting1132.ZeroExtensions
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Sum

namespace Nonnesting1132
namespace Model

open scoped BigOperators

private theorem sum_powers_two (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 : ℕ) ^ (i + 1)) + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ' 2 (k + 1)]
    omega

theorem card_zeroExtensions (n : ℕ) :
    Nat.card (Σ m : ZeroModels n, Extensions m.val) + 2 = 3 * 2 ^ (n + 1) := by
  rw [Nat.card_congr (zeroExtensionEquiv n), Nat.card_sigma, Fin.sum_univ_succ, card_cutColors_zero]
  have he : (∑ i : Fin (n + 1), Nat.card (CutColors n i.succ)) =
      ∑ i ∈ Finset.range (n + 1), (2 : ℕ) ^ (i + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    exact card_cutColors_pos i.succ (Nat.succ_pos i.val)
  rw [he]
  have hh := sum_powers_two (n + 1)
  rw [pow_succ' 2 (n + 1)] at hh
  omega

private abbrev PositiveModels (n : ℕ) := {m : Model n // ¬ m.lastCut = 0}

private noncomputable instance (n : ℕ) : Fintype (PositiveModels n) :=
  Fintype.ofFinite _

private theorem card_posExtensions (n : ℕ) :
    Nat.card (Σ m : PositiveModels n, Extensions m.val) = 3 * Nat.card (PositiveModels n) := by
  rw [Nat.card_sigma]
  have h (m : PositiveModels n) : Nat.card (Extensions m.val) = 3 :=
    card_positiveExtensions m.val (Nat.pos_of_ne_zero m.property)
  simp_rw [h]
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

private def sigmaRestrict {α : Type} (p : α → Prop) (β : α → Type) :
    (Σ a : {a // p a}, β a.val) ≃ {v : Σ a : α, β a // p v.1} where
  toFun
    | ⟨⟨a, h⟩, b⟩ => ⟨⟨a, b⟩, h⟩
  invFun
    | ⟨⟨a, b⟩, h⟩ => ⟨⟨a, h⟩, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def splitExtensions (n : ℕ) :
    (Σ m : ZeroModels n, Extensions m.val) ⊕
      (Σ m : PositiveModels n, Extensions m.val) ≃
      (Σ m : Model n, Extensions m) :=
  (Equiv.sumCongr (sigmaRestrict (fun m : Model n => m.lastCut = 0) Extensions)
    (sigmaRestrict (fun m : Model n => ¬ m.lastCut = 0) Extensions)).trans
      (Equiv.sumCompl (fun v : Σ m : Model n, Extensions m => v.1.lastCut = 0))

theorem card_step (n : ℕ) :
    Nat.card (Model (n + 1)) + 2 = 3 * Nat.card (Model n) + 3 * 2 ^ n := by
  rw [← Nat.card_congr (appendEquiv n), ← Nat.card_congr (splitExtensions n), Nat.card_sum,
    card_posExtensions]
  have hbase : Nat.card (Model n) = 2 ^ n + Nat.card (PositiveModels n) := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun m : Model n => m.lastCut = 0)), Nat.card_sum]
    exact congrArg (· + Nat.card (PositiveModels n)) (card_zeroModels n)
  have hzero := card_zeroExtensions n
  rw [pow_succ' 2 n] at hzero
  rw [hbase]
  omega

private def baseEquiv : Model 0 ≃ Unit where
  toFun _ := ()
  invFun _ := zeroModel (Fin.elim0 : Fin 0 → Bool)
  left_inv m := by
    have hz : m.lastCut = 0 := Nat.eq_zero_of_le_zero (m.cuts.before_le (Fin.last 0))
    exact ext (funext fun j => (before_eq_zero hz j).symm) (funext fun j => Fin.elim0 j)
  right_inv _ := rfl

theorem card_formula (n : ℕ) : Nat.card (Model n) + 3 * 2 ^ n = 3 ^ (n + 1) + 1 := by
  induction n with
  | zero => rw [Nat.card_congr baseEquiv]; simp
  | succ n ih =>
    have hstep := card_step n
    rw [pow_succ' 2 n, pow_succ' 3 (n + 1)]
    omega

end Model

theorem count_eq_card (n : ℕ) : ElizaldeLuo.count n = Nat.card (Words n) := by
  classical
  unfold ElizaldeLuo.count
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem count_empty : ElizaldeLuo.count 0 = 1 := by
  rw [count_eq_card]
  let w : Fin (2 * 0) → Fin 0 := fun i => Fin.elim0 i
  have hw : ElizaldeLuo.admissible w := by
    have noPattern (p : Fin 4 → ℕ) : ¬ ElizaldeLuo.occurs w p := by
      rintro ⟨i, _, _⟩
      exact Fin.elim0 (i 0)
    exact ⟨fun a => Fin.elim0 a, noPattern _, noPattern _, noPattern _, noPattern _⟩
  let e : Words 0 ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨w, hw⟩
    left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e]
  simp

theorem count_positive (n : ℕ) :
    ElizaldeLuo.count (n + 1) + 3 * 2 ^ n = 3 ^ (n + 1) + 1 := by
  rw [count_eq_card, ← Nat.card_congr (modelEquiv n)]
  exact Model.card_formula n

end Nonnesting1132
