import OMAStatements.S_mo_195190

open OMA.S_mo_195190

/-- the bit of a doubled spin: its parity -/
def bitOf {k : ℕ} (a : Fin (k + 1)) : ZMod 2 := (((a : ℕ) % 2 : ℕ) : ZMod 2)

/-- the adjoint representative: a itself if even, else k - a -/
def adjOf {k : ℕ} (a : Fin (k + 1)) : Fin (k + 1) :=
  ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) else k - (a : ℕ), by split_ifs <;> omega⟩

lemma adjOf_even {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) : Even (adjOf a : ℕ) := by
  obtain ⟨m, hm⟩ := hk
  unfold adjOf
  simp only
  split_ifs with h
  · exact Nat.even_iff.mpr h
  · exact Nat.even_iff.mpr (by omega)

def unAdj {k : ℕ} (x : ZMod 2) (a : Fin (k + 1)) : Fin (k + 1) :=
  ⟨if x = 0 then (a : ℕ) else k - (a : ℕ), by split_ifs <;> omega⟩

lemma bitOf_cases {k : ℕ} (a : Fin (k + 1)) :
    ((a : ℕ) % 2 = 0 ∧ bitOf a = 0) ∨ ((a : ℕ) % 2 = 1 ∧ bitOf a = 1) := by
  unfold bitOf
  rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with h | h
  · left; simp [h]
  · right; simp [h]

lemma bit_iff {k : ℕ} (a b c : Fin (k + 1)) :
    (bitOf a + bitOf b = bitOf c) ↔ (((a : ℕ) % 2 + (b : ℕ) % 2) % 2 = (c : ℕ) % 2) := by
  rcases bitOf_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases bitOf_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases bitOf_cases c with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  rw [h2, h4, h6, h1, h3, h5] <;> decide

lemma key (k : ℕ) (hk : k % 2 = 1) (a b c : Fin (k + 1)) :
    N k a b c = (if bitOf a + bitOf b = bitOf c then 1 else 0) *
      N k (adjOf a) (adjOf b) (adjOf c) := by
  rw [if_congr (bit_iff a b c) rfl rfl]
  unfold N adjOf
  simp only
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_195190.main := by
  intro k hk
  obtain ⟨m, hm⟩ := hk
  refine ⟨
    { toFun := fun a => (bitOf a, ⟨adjOf a, adjOf_even ⟨m, hm⟩ a⟩)
      invFun := fun p => unAdj p.1 p.2.1
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · intro a
    rcases bitOf_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Fin.ext
      simp [unAdj, adjOf, h2, h1]
    · apply Fin.ext
      have : bitOf a ≠ 0 := by rw [h2]; decide
      simp [unAdj, adjOf, this, h1]
      omega
  · rintro ⟨x, ⟨a, ha⟩⟩
    have ha' : (a : ℕ) % 2 = 0 := Nat.even_iff.mp ha
    have hx : x = 0 ∨ x = 1 := by
      revert x; decide
    rcases hx with rfl | rfl
    · simp [unAdj, adjOf, bitOf, ha']
    · have h3 : ¬ ((k - (a : ℕ)) % 2 = 0) := by omega
      have h4 : ((k - (a : ℕ)) % 2 = 1) := by omega
      refine Prod.ext ?_ (Subtype.ext (Fin.ext ?_))
      · simp [unAdj, bitOf, h4]
      · simp [unAdj, adjOf, h3]
        omega
  · intro a b c
    exact key k (by omega) a b c
