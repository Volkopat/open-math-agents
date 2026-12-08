import OMAStatements.S_mo_36738

open OMA.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv : n.minFac * (n / n.minFac) = n :=
    Nat.mul_div_cancel' (Nat.minFac_dvd n)
  constructor
  · intro h
    rcases h with hnprime | ⟨a, b, ha, hb, hab⟩
    · left
      rw [hnprime.minFac_eq, Nat.div_self (by omega)]
    · right
      have hd : n.minFac ∣ a * b := by
        rw [← hab]
        exact Nat.minFac_dvd n
      rcases (hp.dvd_mul).mp hd with hpa | hpb
      · have hpa' : n.minFac = a := by
          rcases (Nat.dvd_prime ha).mp hpa with h | h
          · exact (hp.ne_one h).elim
          · exact h
        have heq : n.minFac * (n / n.minFac) = n.minFac * b := by
          calc
            n.minFac * (n / n.minFac) = n := hdiv
            _ = a * b := hab
            _ = n.minFac * b := by rw [hpa']
        have hm : n / n.minFac = b :=
          Nat.eq_of_mul_eq_mul_left (Nat.minFac_pos n) heq
        rw [hm]
        exact hb
      · have hpb' : n.minFac = b := by
          rcases (Nat.dvd_prime hb).mp hpb with h | h
          · exact (hp.ne_one h).elim
          · exact h
        have heq : n.minFac * (n / n.minFac) = n.minFac * a := by
          calc
            n.minFac * (n / n.minFac) = n := hdiv
            _ = a * b := hab
            _ = b * a := Nat.mul_comm a b
            _ = n.minFac * a := by rw [hpb']
        have hm : n / n.minFac = a :=
          Nat.eq_of_mul_eq_mul_left (Nat.minFac_pos n) heq
        rw [hm]
        exact ha
  · intro h
    rcases h with hm | hq
    · left
      have hnp : n.minFac = n := by
        simpa [hm] using hdiv
      rw [← hnp]
      exact hp
    · right
      exact ⟨n.minFac, n / n.minFac, hp, hq, hdiv.symm⟩
