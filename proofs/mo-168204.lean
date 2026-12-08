import OMAStatements.S_mo_168204

open OMA.S_mo_168204

lemma tot_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hxp : x.Prime := hS x (Finset.mem_insert_self x s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hcop : Nat.Coprime x (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hxp (hs p hp)).2 (fun h => hx (h ▸ hp))
    rw [Nat.totient_mul hcop, Nat.totient_prime hxp, ih hs]

lemma cnt (P : ℕ) (a m : ℕ) :
    ((Finset.Ico a (a + m * P)).filter (fun n => Nat.Coprime n P)).card = m * Nat.totient P := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Ico a (a + (m + 1) * P) = Finset.Ico a (a + P) ∪ Finset.Ico (a + P) (a + P + m * P) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      ring
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint]
    · have h2 : ((Finset.Ico a (a + P)).filter (fun n => Nat.Coprime n P)).card = Nat.totient P := by
        have := Nat.filter_coprime_Ico_eq_totient P a
        simpa [Nat.coprime_comm] using this
      rw [h2, ih (a + P)]
      ring
    · apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_Ico] at hx hy
      omega

theorem OMA.solution : type_of% @OMA.S_mo_168204.main := by
  intro S hS
  have htot := tot_prod S hS
  have hpos : 0 < ∏ p ∈ S, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (hS p hp).two_le
    omega
  refine ⟨fun a m => ?_, ?_⟩
  · rw [cnt, htot]
  · have hc := cnt (∏ p ∈ S, p) 2 1
    rw [htot] at hc
    have hne : ((Finset.Ico 2 (2 + 1 * ∏ p ∈ S, p)).filter
        (fun n => Nat.Coprime n (∏ p ∈ S, p))).Nonempty := by
      rw [← Finset.card_pos, hc]
      omega
    obtain ⟨n, hn⟩ := hne
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn2, _⟩, hcop⟩ := hn
    have hn1 : n ≠ 1 := by omega
    refine ⟨n.minFac, Nat.minFac_prime hn1, fun hq => ?_⟩
    have h1 : n.minFac ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hq
    have h2 : n.minFac ∣ n := Nat.minFac_dvd n
    have := Nat.dvd_gcd h2 h1
    rw [hcop] at this
    exact (Nat.minFac_prime hn1).one_lt.ne' (Nat.dvd_one.mp this)
