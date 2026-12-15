import Nonnesting1132.Model
import Mathlib.SetTheory.Cardinal.Finite

namespace Nonnesting1132

namespace Model

variable {n : ℕ}

abbrev cuts (m : Model n) : Cuts (n + 1) := m.val.1
abbrev bits (m : Model n) : Fin n → Bool := m.val.2
abbrev lastCut (m : Model n) : ℕ := m.cuts.before (Fin.last n)

def Extends (m : Model n) (t : Fin (n + 2)) (b : Bool) : Prop :=
  m.lastCut ≤ t.val ∧
    (0 < t.val → ∀ i : Fin n, t.val ≤ i.succ.val → m.bits i ≠ b)

abbrev Extensions (m : Model n) :=
  {tb : Fin (n + 2) × Bool // m.Extends tb.1 tb.2}

noncomputable instance modelFintype (n : ℕ) : Fintype (Model n) :=
  letI : Fintype (Words (n + 1)) := Fintype.ofFinite _
  Fintype.ofEquiv (Words (n + 1)) (modelEquiv n).symm

noncomputable instance extensionsFintype (m : Model n) : Fintype (Extensions m) :=
  Fintype.ofFinite _

private def appendCuts (m : Model n) (e : Extensions m) : Cuts (n + 2) where
  before := Fin.snoc (α := fun _ => ℕ) m.cuts.before e.val.1.val
  monotone_before := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;>
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro h
    · exact le_rfl
    · exact ((not_le_of_gt j'.castSucc_lt_last) h).elim
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        (m.cuts.monotone_before (Fin.le_last i')).trans e.property.1
    · simpa only [Fin.snoc_castSucc] using m.cuts.monotone_before (Fin.castSucc_le_castSucc_iff.mp h)
  before_le := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last, Fin.val_last]
      exact Nat.le_of_lt_succ e.val.1.isLt
    · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using m.cuts.before_le j'

private theorem compatible_append (m : Model n) (e : Extensions m) :
    Compatible (appendCuts m e) (Fin.snoc m.bits e.val.2) := by
  intro i j
  refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij ht hcut
  · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
    have ht' : (appendCuts m e).before (Fin.last n).succ = e.val.1.val := by
      change Fin.snoc (α := fun _ => ℕ) m.cuts.before e.val.1.val (Fin.last (n + 1)) = _
      exact Fin.snoc_last _ _
    rw [ht'] at ht hcut
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using e.property.2 ht i' hcut
  · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans j'.castSucc_lt_last).ne
    have hlt := Fin.castSucc_lt_castSucc_iff.mp hij
    have ht' : (appendCuts m e).before j'.castSucc.succ = m.cuts.before j'.succ := by
      change Fin.snoc (α := fun _ => ℕ) m.cuts.before e.val.1.val j'.succ.castSucc = _
      exact Fin.snoc_castSucc _ _ _
    rw [ht'] at ht hcut
    simpa only [Fin.snoc_castSucc] using m.property i' j' hlt ht hcut

def append (m : Model n) (e : Extensions m) : Model (n + 1) :=
  ⟨(appendCuts m e, Fin.snoc m.bits e.val.2), compatible_append m e⟩

private def prefixCuts (m : Model (n + 1)) : Cuts (n + 1) where
  before j := m.cuts.before j.castSucc
  monotone_before := fun _ _ h => m.cuts.monotone_before (Fin.castSucc_le_castSucc_iff.mpr h)
  before_le j := m.cuts.before_le j.castSucc

def dropLast (m : Model (n + 1)) : Model n :=
  ⟨(prefixCuts m, fun j => m.bits j.castSucc), by
    intro i j hij hcut hbefore
    exact m.property i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) hcut hbefore⟩

private def lastExtension (m : Model (n + 1)) : Extensions (m.dropLast) :=
  ⟨(⟨m.lastCut, Nat.lt_succ_of_le (m.cuts.before_le (Fin.last (n + 1)))⟩, m.bits (Fin.last n)),
    m.cuts.monotone_before (Fin.le_last (Fin.last n).castSucc),
    fun h i hi => m.property i.castSucc (Fin.last n) i.castSucc_lt_last h hi⟩

theorem cuts_ext {a b : Cuts n} (h : a.before = b.before) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem ext {a b : Model n} (hc : a.cuts.before = b.cuts.before) (hb : a.bits = b.bits) : a = b :=
  Subtype.ext (Prod.ext (cuts_ext hc) hb)

@[simp] theorem append_before_last (m : Model n) (e : Extensions m) :
    (append m e).lastCut = e.val.1.val := by
  simp [lastCut, cuts, append, appendCuts]

@[simp] theorem append_before_castSucc (m : Model n) (e : Extensions m) (j : Fin (n + 1)) :
    (append m e).cuts.before j.castSucc = m.cuts.before j := by
  simp [append, appendCuts]

@[simp] theorem append_bits_last (m : Model n) (e : Extensions m) :
    (append m e).bits (Fin.last n) = e.val.2 := by
  simp [bits, append]

@[simp] theorem append_bits_castSucc (m : Model n) (e : Extensions m) (j : Fin n) :
    (append m e).bits j.castSucc = m.bits j := by
  simp [bits, append]

private theorem append_injective :
    Function.Injective (fun x : Σ m : Model n, Extensions m => append x.1 x.2) := by
  rintro ⟨m, e⟩ ⟨m', e'⟩ he
  change append m e = append m' e' at he
  have hm : m = m' := by
    apply ext
    · funext j
      simpa only [append_before_castSucc] using
        congrArg (fun a : Model (n + 1) => a.cuts.before j.castSucc) he
    · funext j
      simpa only [append_bits_castSucc] using
        congrArg (fun a : Model (n + 1) => a.bits j.castSucc) he
  subst m'
  have he' : e = e' := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simpa only [append_before_last] using congrArg lastCut he
    · simpa only [append_bits_last] using
        congrArg (fun a : Model (n + 1) => a.bits (Fin.last n)) he
  cases he'
  rfl

noncomputable def appendEquiv (n : ℕ) : (Σ m : Model n, Extensions m) ≃ Model (n + 1) :=
  Equiv.ofBijective _ ⟨append_injective, by
    intro m
    refine ⟨⟨m.dropLast, m.lastExtension⟩, ?_⟩
    change append m.dropLast m.lastExtension = m
    apply ext
    · funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change (append m.dropLast m.lastExtension).lastCut = m.lastCut
        rw [append_before_last]
        rfl
      · rw [append_before_castSucc]
        rfl
    · funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [append_bits_last]
        rfl
      · rw [append_bits_castSucc]
        rfl⟩

end Model
end Nonnesting1132
