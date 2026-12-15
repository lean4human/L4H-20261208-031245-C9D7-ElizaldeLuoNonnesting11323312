import Nonnesting1132.CutEquiv
import Mathlib.Data.Fin.Tuple.Basic

namespace Nonnesting1132

def signs {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (j : Fin n) : Bool :=
  decide (p 0 < p j.succ)

theorem lt_letter_iff_sign {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (hp : Records p) {i : Fin (n + 1)} {j : Fin n} (hij : i < j.succ) :
    p i < p j.succ ↔ signs p j = true := by
  have hz : (0 : Fin (n + 1)) < j.succ := Fin.pos_iff_ne_zero.mpr j.succ_ne_zero
  rw [signs, decide_eq_true_eq]
  rcases hp j.succ with habove | hbelow
  · exact iff_of_true (habove i hij) (habove 0 hz)
  · exact iff_of_false (hbelow i hij).asymm (hbelow 0 hz).asymm

theorem lt_letter_iff_not_sign {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (hp : Records p) {i : Fin (n + 1)} {j : Fin n} (hij : i < j.succ) :
    p j.succ < p i ↔ signs p j = false := by
  rw [← Bool.not_eq_true, ← lt_letter_iff_sign hp hij]
  exact ⟨fun h => h.asymm, fun hn =>
    lt_of_le_of_ne (le_of_not_gt hn) (fun he => hij.ne (p.injective he).symm)⟩

theorem perm_eq_of_signs {n : ℕ} {p q : Equiv.Perm (Fin (n + 1))}
    (hp : Records p) (hq : Records q) (hs : signs p = signs q) : p = q := by
  have h (i j : Fin (n + 1)) : p i < p j ↔ q i < q j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij))
      rw [lt_letter_iff_sign hp hij, lt_letter_iff_sign hq hij, hs]
    · simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le j).trans_lt hji))
      rw [lt_letter_iff_not_sign hp hji, lt_letter_iff_not_sign hq hji, hs]
  let f := p.symm.trans q
  have hf : StrictMono f := by
    intro a b hab
    simpa [f] using (h (p.symm a) (p.symm b)).1 (by simpa using hab)
  have hid : (f : Fin (n + 1) → Fin (n + 1)) = id := hf.eq_id
  apply Equiv.ext
  intro i
  have hi := congrFun hid (p i)
  simpa [f] using hi.symm

private def endpoint (n : ℕ) (above : Bool) : Fin (n + 1) :=
  if above then Fin.last n else 0

private theorem append_bijective {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) :
    Function.Bijective
      (Fin.snoc (fun j => (endpoint n b).succAbove (p j)) (endpoint n b)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro he
  · rfl
  · rw [Fin.snoc_last, Fin.snoc_castSucc] at he
    exact ((endpoint n b).succAbove_ne (p j') he.symm).elim
  · rw [Fin.snoc_last, Fin.snoc_castSucc] at he
    exact ((endpoint n b).succAbove_ne (p i') he).elim
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at he
    exact congrArg Fin.castSucc (p.injective (Fin.succAbove_right_injective he))

noncomputable def appendRecord {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ (append_bijective p b)

@[simp] theorem appendRecord_last {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) :
    appendRecord p b (Fin.last n) = endpoint n b := by
  simp [appendRecord]

@[simp] theorem appendRecord_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) :
    appendRecord p b i.castSucc = (endpoint n b).succAbove (p i) := by
  simp [appendRecord]

theorem appendRecord_records {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : Records p) (b : Bool) :
    Records (appendRecord p b) := by
  intro j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · cases b
    · right
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
      simp [endpoint]
    · left
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
      simp [endpoint]
  · rcases hp j' with hj' | hj'
    · left
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
        (hi.trans j'.castSucc_lt_last).ne
      rw [appendRecord_castSucc, appendRecord_castSucc]
      exact (Fin.strictMono_succAbove _) (hj' _ (Fin.castSucc_lt_castSucc_iff.mp hi))
    · right
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
        (hi.trans j'.castSucc_lt_last).ne
      rw [appendRecord_castSucc, appendRecord_castSucc]
      exact (Fin.strictMono_succAbove _) (hj' _ (Fin.castSucc_lt_castSucc_iff.mp hi))

theorem exists_records_of_signs (n : ℕ) (s : Fin n → Bool) :
    ∃ p : Equiv.Perm (Fin (n + 1)), Records p ∧ signs p = s := by
  induction n with
  | zero =>
    refine ⟨Equiv.refl _, ?_, funext fun j => Fin.elim0 j⟩
    intro j
    exact Or.inl fun i hij => by omega
  | succ n ih =>
    obtain ⟨p, hp, hs⟩ := ih (fun j => s j.castSucc)
    refine ⟨appendRecord p (s (Fin.last n)), appendRecord_records hp _, ?_⟩
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · unfold signs
      rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl, appendRecord_last]
      have hz : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [hz, appendRecord_castSucc]
      cases s (Fin.last n) <;> simp [endpoint]
    · unfold signs
      have hz : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [hz, show j'.castSucc.succ = j'.succ.castSucc by rfl,
        appendRecord_castSucc, appendRecord_castSucc]
      simp only [(Fin.strictMono_succAbove _).lt_iff_lt]
      exact congrFun hs j'

noncomputable def recordEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin (n + 1)) // Records p} ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun p => signs p.val) ⟨
    fun p q he => Subtype.ext (perm_eq_of_signs p.property q.property he),
    fun s => by
      obtain ⟨p, hp, hs⟩ := exists_records_of_signs n s
      exact ⟨⟨p, hp⟩, hs⟩⟩

end Nonnesting1132
