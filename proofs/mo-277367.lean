import OMAStatements.S_mo_277367

open OMA.S_mo_277367

lemma hp_arith (p : ℕ) [hpp : Fact p.Prime] (hp : p ≠ 2) (a : ℕ) (hmod : a ^ p ≡ 1 [MOD p ^ 2]) :
    ((∑ i ∈ Finset.range p, a ^ (i + 1) : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have := ZMod.natCast_self (p ^ 2)
    push_cast at this
    exact this
  have hmod1 : a ^ p ≡ 1 [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p two_ne_zero) hmod
  have hap : (a : ZMod p) = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod1
    push_cast at h1
    rwa [ZMod.pow_card] at h1
  have hdvd : (p : ℤ) ∣ (a : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hap]; ring
  obtain ⟨m, hm⟩ := hdvd
  have hu : (a : ZMod (p ^ 2)) = 1 + (p : ZMod (p ^ 2)) * m := by
    have h2 : (a : ℤ) = 1 + p * m := by linarith
    have := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h2
    push_cast at this
    exact this
  have hpow : ∀ j : ℕ, ((a : ZMod (p ^ 2)) ^ j) = 1 + (j : ZMod (p ^ 2)) * p * m := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      linear_combination (a : ZMod (p ^ 2)) * ih + (1 + (j : ZMod (p ^ 2)) * p * m) * hu
        + (j * (m : ZMod (p ^ 2)) ^ 2) * hp2
  have hodd : Odd p := hpp.out.odd_of_ne_two hp
  obtain ⟨k, hk⟩ := hodd
  have hT : (∑ i ∈ Finset.range p, (i + 1)) = (k + 1) * p := by
    have h1 := Finset.sum_range_id_mul_two (p + 1)
    rw [Finset.sum_range_succ'] at h1
    simp only [add_zero] at h1
    have h2 : (∑ i ∈ Finset.range p, (i + 1)) * 2 = (2 * k + 1 + 1) * (2 * k + 1) := by
      rw [hk] at h1 ⊢
      simpa using h1
    have h3 : (∑ i ∈ Finset.range p, (i + 1)) * 2 = ((k + 1) * p) * 2 := by
      rw [h2, hk]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h3
  push_cast
  simp_rw [hpow]
  have hT' : ((∑ i ∈ Finset.range p, ((i : ZMod (p ^ 2)) + 1))) = ((k : ZMod (p ^ 2)) + 1) * p := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hT
    push_cast at this
    simpa using this
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have : ∑ i ∈ Finset.range p, (((i + 1 : ℕ) : ZMod (p ^ 2)) * p * m)
      = (∑ i ∈ Finset.range p, ((i : ZMod (p ^ 2)) + 1)) * p * m := by
    rw [Finset.sum_mul, Finset.sum_mul]
    push_cast
    rfl
  rw [this, hT']
  simp only [nsmul_eq_mul, mul_one]
  linear_combination (((k : ZMod (p ^ 2)) + 1) * m) * hp2

lemma hp_key (p : ℕ) [hpp : Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G] (x h : G)
    (hx : x ^ p = 1) (hh : orderOf h = p ^ 2) (a : ℕ) (hxh : x * h * x⁻¹ = h ^ a) :
    (x * h) ^ p ≠ 1 := by
  have hconj : ∀ k : ℕ, x * h ^ k * x⁻¹ = h ^ (a * k) := by
    intro k
    rw [← conj_pow, hxh, pow_mul]
  have hxn : ∀ n : ℕ, x ^ n * h * (x ^ n)⁻¹ = h ^ (a ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : x ^ (n + 1) * h * (x ^ (n + 1))⁻¹ = x * (x ^ n * h * (x ^ n)⁻¹) * x⁻¹ := by
        rw [pow_succ']; group
      rw [this, ih, hconj, pow_succ']
  have hmod : a ^ p ≡ 1 [MOD p ^ 2] := by
    have h1 := hxn p
    rw [hx] at h1
    simp only [one_mul, inv_one, mul_one] at h1
    have h2 : h ^ (a ^ p) = h ^ 1 := by rw [pow_one]; exact h1.symm
    rw [pow_eq_pow_iff_modEq, hh] at h2
    exact h2
  have hmul : ∀ n : ℕ, (x * h) ^ n = h ^ (∑ i ∈ Finset.range n, a ^ (i + 1)) * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hS : ∑ i ∈ Finset.range (n + 1), a ^ (i + 1)
          = a * ((∑ i ∈ Finset.range n, a ^ (i + 1)) + 1) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp [pow_succ']
      have e := hconj ((∑ i ∈ Finset.range n, a ^ (i + 1)) + 1)
      rw [hS, pow_succ', ih]
      calc x * h * ((h ^ ∑ i ∈ Finset.range n, a ^ (i + 1)) * x ^ n)
          = x * h ^ ((∑ i ∈ Finset.range n, a ^ (i + 1)) + 1) * x ^ n := by
            rw [pow_succ' h]; simp only [mul_assoc]
        _ = (x * h ^ ((∑ i ∈ Finset.range n, a ^ (i + 1)) + 1) * x⁻¹) * (x * x ^ n) := by
            simp only [mul_assoc, inv_mul_cancel_left]
        _ = _ := by rw [e, ← pow_succ' x n]
  intro hcon
  rw [hmul, hx, mul_one] at hcon
  have hd : p ^ 2 ∣ ∑ i ∈ Finset.range p, a ^ (i + 1) := by
    rw [← hh]; exact orderOf_dvd_of_pow_eq_one hcon
  have hz : ((∑ i ∈ Finset.range p, a ^ (i + 1) : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [hp_arith p hp a hmod] at hz
  have := (ZMod.natCast_eq_zero_iff _ _).1 hz
  have h1 := Nat.le_of_dvd hpp.out.pos this
  have h2 := hpp.out.two_le
  nlinarith

lemma hp_cyc {G : Type} [Group G] [Finite G] (H : Subgroup G) [IsCyclic H] (h y : G)
    (hH : h ∈ H) (hy : y ∈ H) (n : ℕ) (hn : 0 < n) (hh : orderOf h = n) (hyo : orderOf y = n) :
    y ∈ Subgroup.zpowers h := by
  classical
  let _inst : Fintype H := Fintype.ofFinite H
  let h' : H := ⟨h, hH⟩
  let y' : H := ⟨y, hy⟩
  have hh' : orderOf h' = n := by rw [← hh]; exact (orderOf_injective H.subtype Subtype.val_injective h').symm
  have hy' : orderOf y' = n := by rw [← hyo]; exact (orderOf_injective H.subtype Subtype.val_injective y').symm
  let A : Finset H := (Subgroup.zpowers h' : Set H).toFinset
  have hA : A.card = n := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers h').trans hh'
  let T : Finset H := Finset.univ.filter (fun z : H => z ^ n = 1)
  have hAT : A ⊆ T := by
    intro z hz
    simp only [A, Set.mem_toFinset, SetLike.mem_coe] at hz
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hh', pow_orderOf_eq_one, one_zpow]
  have hT : T.card ≤ A.card := by
    rw [hA]; exact IsCyclic.card_pow_eq_one_le hn
  have hTA : T = A := (Finset.eq_of_subset_of_card_le hAT hT).symm
  have hyT : y' ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hy']; exact pow_orderOf_eq_one y'
  rw [hTA] at hyT
  simp only [A, Set.mem_toFinset, SetLike.mem_coe] at hyT
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hyT
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa [h', y'] using congrArg Subtype.val hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p _ hp G _ _ hG hab
  constructor
  · intro hcyc
    by_contra hne
    push Not at hne
    obtain ⟨g, hg⟩ := hne
    have hgo : orderOf g ≠ p := fun h => hg (h ▸ pow_orderOf_eq_one g)
    have hgS : g ∈ {x : G | orderOf x ≠ p} := hgo
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) g
    have hk2 : 2 ≤ k := by
      by_contra hlt
      interval_cases k
      · simp at hk; exact hg (by simp [hk])
      · exact hgo (by simpa using hk)
    set H := Subgroup.closure {x : G | orderOf x ≠ p} with hHdef
    have hgH : g ∈ H := Subgroup.subset_closure hgS
    set h : G := g ^ (p ^ (k - 2)) with hhdef
    have hho : orderOf h = p ^ 2 := by
      have hdvd : p ^ (k - 2) ∣ orderOf g := by rw [hk]; exact pow_dvd_pow _ (by omega)
      rw [hhdef, orderOf_pow_of_dvd (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hdvd, hk,
        Nat.pow_div (by omega) (Fact.out : p.Prime).pos]
      congr 1
      omega
    have hhH : h ∈ H := H.pow_mem hgH _
    -- some element outside H
    obtain ⟨x, hxH⟩ : ∃ x : G, x ∉ H := by
      by_contra hall
      push Not at hall
      obtain ⟨a, b, hab⟩ := hab
      let _inst : CommGroup H := IsCyclic.commGroup
      have := mul_comm (⟨a, hall a⟩ : H) ⟨b, hall b⟩
      exact hab (congrArg Subtype.val this)
    have hxo : orderOf x = p := by
      by_contra hne
      exact hxH (Subgroup.subset_closure hne)
    have hx : x ^ p = 1 := hxo ▸ pow_orderOf_eq_one x
    have hconj : ∀ y ∈ H, x * y * x⁻¹ ∈ H := by
      intro y hy
      have hle : H ≤ H.comap (MulAut.conj x).toMonoidHom := by
        rw [hHdef, Subgroup.closure_le]
        intro s hs
        show (MulAut.conj x) s ∈ H
        apply Subgroup.subset_closure
        show orderOf ((MulAut.conj x) s) ≠ p
        rw [MulEquiv.orderOf_eq]; exact hs
      exact hle hy
    have hyo : orderOf (x * h * x⁻¹) = p ^ 2 := by
      have := MulEquiv.orderOf_eq (MulAut.conj x) h
      rw [MulAut.conj_apply] at this
      rw [this, hho]
    have hmem := hp_cyc H h (x * h * x⁻¹) hhH (hconj h hhH) (p ^ 2)
      (pow_pos (Fact.out : p.Prime).pos 2) hho hyo
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hmem)
    have hxhH : x * h ∉ H := fun hm => hxH (by simpa using H.mul_mem hm (H.inv_mem hhH))
    have hxho : orderOf (x * h) = p := by
      by_contra hne
      exact hxhH (Subgroup.subset_closure hne)
    exact hp_key p hp x h hx hho n hn.symm (hxho ▸ pow_orderOf_eq_one (x * h))
  · intro hall
    have : Subgroup.closure {x : G | orderOf x ≠ p} = ⊥ := by
      rw [eq_bot_iff, Subgroup.closure_le]
      intro s hs
      have hd : orderOf s ∣ p := orderOf_dvd_of_pow_eq_one (hall s)
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hd with h1 | h1
      · simpa using h1
      · exact absurd h1 hs
    rw [this]
    infer_instance
