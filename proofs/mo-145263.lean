import OMAStatements.S_mo_145263

open OMA.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hconsec
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have heven : 2 ∣ p + q := by
    omega
  have hne : p + q ≠ 0 := by
    omega
  have hprod : (p + q).primeFactorsList.prod = p + q :=
    Nat.prod_primeFactorsList hne
  by_contra hlt
  have hlen : (p + q).primeFactorsList.length ≤ 2 := by
    omega
  generalize hl : (p + q).primeFactorsList = l at hprod hlen
  have hpr : ∀ a ∈ l, a.Prime := by
    intro a ha
    have ha' : a ∈ (p + q).primeFactorsList := by
      rw [hl]
      exact ha
    exact Nat.prime_of_mem_primeFactorsList ha'
  cases l with
  | nil =>
      simp at hprod
      omega
  | cons a t =>
      cases t with
      | nil =>
          have ha : a.Prime := hpr a (by simp)
          simp at hprod
          rcases ha.eq_two_or_odd with ha2 | haodd <;> omega
      | cons b t =>
          cases t with
          | nil =>
              have ha : a.Prime := hpr a (by simp)
              have hb : b.Prime := hpr b (by simp)
              simp at hprod
              have h2 : 2 ∣ a ∨ 2 ∣ b := by
                apply (Nat.prime_two.dvd_mul).mp
                rw [hprod]
                exact heven
              rcases h2 with h2a | h2b
              · have ha2 : a = 2 := by
                  rcases ha.eq_two_or_odd with h | h
                  · exact h
                  · omega
                rw [ha2] at hprod
                exact hconsec b (by omega) (by omega) hb
              · have hb2 : b = 2 := by
                  rcases hb.eq_two_or_odd with h | h
                  · exact h
                  · omega
                rw [hb2] at hprod
                exact hconsec a (by omega) (by omega) ha
          | cons c t =>
              simp only [List.length_cons] at hlen
              omega
