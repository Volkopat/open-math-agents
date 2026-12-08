import OMAStatements.S_mo_238155

open OMA.S_mo_238155
open scoped BigOperators

namespace OMA.S_mo_238155

lemma idempotent_eq_zero_of_nilpotent {R : Type*} [Ring R] {a : R}
    (ha : a * a = a) (hnil : IsNilpotent a) : a = 0 := by
  have hpow : ∀ k : ℕ, a ^ (k + 1) = a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show Nat.succ k + 1 = (k + 1) + 1 by omega, pow_succ, ih, ha]
  obtain ⟨n, hn⟩ := hnil
  cases n with
  | zero =>
      have h10 : (1 : R) = 0 := by simpa using hn
      calc
        a = a * 1 := by simp
        _ = a * 0 := by rw [h10]
        _ = 0 := by simp
  | succ n =>
      have hz : a ^ (n + 1) = 0 := by
        simpa [Nat.succ_eq_add_one] using hn
      rw [hpow n] at hz
      exact hz

lemma idempotent_sub_of_supported {R : Type*} [Ring R] {e a : R}
    (he : e * e = e) (ha : a * a = a) (hs : Supported e a) :
    (e - a) * (e - a) = e - a := by
  calc
    (e - a) * (e - a) = e * e - e * a - a * e + a * a := by noncomm_ring
    _ = e - a - a + a := by rw [he, hs.1, hs.2, ha]
    _ = e - a := by abel

lemma newton_lift_idempotent {R S : Type*} [Ring R] [Ring S]
    (q : R →+* S) {e : R} (_he : e * e = e)
    (N : ℕ) (x : R) (hx : Supported e x)
    (hker : q (x * x - x) = 0)
    (hnil : (x * x - x) ^ (N + 1) = 0) :
    ∃ a : R, a * a = a ∧ Supported e a ∧ q a = q x := by
  induction N generalizing x with
  | zero =>
      have hxx : x * x - x = 0 := by simpa using hnil
      exact ⟨x, sub_eq_zero.mp hxx, hx, rfl⟩
  | succ N ih =>
      let n : R := x * x - x
      let y : R := 3 * x ^ 2 - 2 * x ^ 3
      have hnker : q n = 0 := by simpa [n] using hker
      have hx2l : e * x ^ 2 = x ^ 2 := by
        rw [pow_two, ← mul_assoc, hx.1]
      have hx3l : e * x ^ 3 = x ^ 3 := by
        rw [pow_succ, ← mul_assoc, hx2l]
      have hx2r : x ^ 2 * e = x ^ 2 := by
        rw [pow_two, mul_assoc, hx.2]
      have hx3r : x ^ 3 * e = x ^ 3 := by
        rw [pow_succ, mul_assoc, hx.2]
      have hy : Supported e y := by
        constructor
        · calc
            e * y = 3 * (e * x ^ 2) - 2 * (e * x ^ 3) := by
              dsimp [y]
              noncomm_ring
            _ = 3 * x ^ 2 - 2 * x ^ 3 := by rw [hx2l, hx3l]
            _ = y := by rfl
        · calc
            y * e = 3 * (x ^ 2 * e) - 2 * (x ^ 3 * e) := by
              dsimp [y]
              noncomm_ring
            _ = 3 * x ^ 2 - 2 * x ^ 3 := by rw [hx2r, hx3r]
            _ = y := by rfl
      have hyform : y = x + n * (1 - 2 * x) := by
        dsimp [y, n]
        noncomm_ring
      have hqy : q y = q x := by
        rw [hyform]
        simp [hnker]
      have hyker : q (y * y - y) = 0 := by
        rw [map_sub, map_mul, hqy]
        simpa only [map_sub, map_mul] using hker
      have hyerr : y * y - y = n ^ 2 * (4 * n - 3) := by
        dsimp [y, n]
        noncomm_ring
      have hniln : n ^ (Nat.succ N + 1) = 0 := by
        simpa [n] using hnil
      have hcomm : Commute (n ^ 2) (4 * n - 3) := by
        show n ^ 2 * (4 * n - 3) = (4 * n - 3) * n ^ 2
        noncomm_ring
      have hzero : n ^ (2 * (N + 1)) = 0 := by
        rw [show 2 * (N + 1) = (Nat.succ N + 1) + N by omega,
          pow_add, hniln, zero_mul]
      have hynil : (y * y - y) ^ (N + 1) = 0 := by
        rw [hyerr, hcomm.mul_pow, ← pow_mul, hzero, zero_mul]
      obtain ⟨a, ha, hae, hqa⟩ := ih y hy hyker hynil
      exact ⟨a, ha, hae, hqa.trans hqy⟩

lemma lift_idempotent_supported {R S : Type*} [Ring R] [Ring S]
    (q : R →+* S) (hq : Function.Surjective q) (hn : NilKernel q)
    {e : R} (he : e * e = e) {p : S} (hp : p * p = p)
    (hpe : Supported (q e) p) :
    ∃ a : R, a * a = a ∧ Supported e a ∧ q a = p := by
  obtain ⟨x, hx⟩ := hq p
  let y : R := e * x * e
  have hyq : q y = p := by
    dsimp [y]
    rw [map_mul, map_mul, hx, hpe.1, hpe.2]
  have hye : Supported e y := by
    constructor
    · dsimp [y]
      simp only [← mul_assoc, he]
    · dsimp [y]
      simp only [mul_assoc, he]
  have hyker : q (y * y - y) = 0 := by
    rw [map_sub, map_mul, hyq, hp, sub_self]
  obtain ⟨k, hk⟩ := hn (y * y - y) hyker
  have hkn : (y * y - y) ^ (k + 1) = 0 := by
    rw [pow_succ, hk, zero_mul]
  obtain ⟨a, ha, hae, hqa⟩ :=
    newton_lift_idempotent q he k y hye hyker hkn
  exact ⟨a, ha, hae, hqa.trans hyq⟩

lemma completeAt_map_one {R S ι : Type*} [Ring R] [Ring S]
    (q : R →+* S) {s : Finset ι} {p : ι → R}
    (hp : CompleteAt s p 1) : CompleteAt s (fun i => q (p i)) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [← map_mul, hp.1 i hi]
  · intro i hi j hj hij
    rw [← map_mul, hp.2.1 i hi j hj hij, map_zero]
  · rw [← map_sum, hp.2.2, map_one]

lemma lift_complete_supported {R S ι : Type*} [Ring R] [Ring S]
    (q : R →+* S) (hq : Function.Surjective q) (hn : NilKernel q)
    (s : Finset ι) (p : ι → S) :
    ∀ e : R, e * e = e →
      (∀ i ∈ s, p i * p i = p i) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) →
      (∀ i ∈ s, Supported (q e) (p i)) →
      (∑ i ∈ s, p i = q e) →
      ∃ a : ι → R, CompleteAt s a e ∧
        (∀ i ∈ s, Supported e (a i)) ∧
        (∀ i ∈ s, q (a i) = p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro e he hid hor hsup hsum
      have hqe : q e = 0 := by
        have h := hsum.symm
        simpa using h
      have he0 : e = 0 := by
        apply idempotent_eq_zero_of_nilpotent he
        exact hn e hqe
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · simp [CompleteAt, he0]
      · simp
      · simp
  | @insert i s hi ih =>
      intro e he hid hor hsup hsum
      classical
      have his : i ∈ insert i s := Finset.mem_insert_self i s
      have hne : ∀ j ∈ s, j ≠ i := by
        intro j hj hji
        subst j
        exact hi hj
      obtain ⟨ai, hai, hae, haiq⟩ :=
        lift_idempotent_supported q hq hn he (hid i his) (hsup i his)
      let e' : R := e - ai
      have he' : e' * e' = e' := by
        exact idempotent_sub_of_supported he hai hae
      rw [Finset.sum_insert hi] at hsum
      have hrest : ∑ j ∈ s, p j = q e' := by
        dsimp [e']
        rw [map_sub, haiq, ← hsum]
        abel
      have hsup' : ∀ j ∈ s, Supported (q e') (p j) := by
        intro j hj
        have hji : j ≠ i := hne j hj
        have hij : i ≠ j := hji.symm
        have hjmem : j ∈ insert i s := Finset.mem_insert_of_mem hj
        have hzij : p i * p j = 0 := hor i his j hjmem hij
        have hzji : p j * p i = 0 := hor j hjmem i his hji
        have hjold : Supported (q e) (p j) := hsup j hjmem
        constructor
        · dsimp [e']
          rw [map_sub, sub_mul, haiq, hjold.1, hzij, sub_zero]
        · dsimp [e']
          rw [map_sub, mul_sub, haiq, hjold.2, hzji, sub_zero]
      obtain ⟨b, hb, hbe', hbq⟩ :=
        ih e' he'
          (fun j hj => hid j (Finset.mem_insert_of_mem hj))
          (fun j hj k hk hjk =>
            hor j (Finset.mem_insert_of_mem hj)
              k (Finset.mem_insert_of_mem hk) hjk)
          hsup' hrest
      have hai_e' : ai * e' = 0 := by
        dsimp [e']
        rw [mul_sub, hae.2, hai, sub_self]
      have he'_ai : e' * ai = 0 := by
        dsimp [e']
        rw [sub_mul, hae.1, hai, sub_self]
      have hai_b : ∀ j ∈ s, ai * b j = 0 := by
        intro j hj
        calc
          ai * b j = ai * (e' * b j) := by rw [(hbe' j hj).1]
          _ = (ai * e') * b j := by rw [mul_assoc]
          _ = 0 := by rw [hai_e', zero_mul]
      have hb_ai : ∀ j ∈ s, b j * ai = 0 := by
        intro j hj
        calc
          b j * ai = (b j * e') * ai := by rw [(hbe' j hj).2]
          _ = b j * (e' * ai) := by rw [mul_assoc]
          _ = 0 := by rw [he'_ai, mul_zero]
      let a : ι → R := Function.update b i ai
      have haid : ∀ k ∈ insert i s, a k * a k = a k := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simpa [a] using hai
        · have hki : k ≠ i := hne k hk
          simpa [a, hki] using hb.1 k hk
      have haorth : ∀ k ∈ insert i s, ∀ l ∈ insert i s,
          k ≠ l → a k * a l = 0 := by
        intro k hk l hl hkl
        by_cases hki : k = i
        · by_cases hli : l = i
          · exact (hkl (hki.trans hli.symm)).elim
          · have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left hli
            simpa [a, hki, hli] using hai_b l hls
        · have hks : k ∈ s := (Finset.mem_insert.mp hk).resolve_left hki
          by_cases hli : l = i
          · simpa [a, hki, hli] using hb_ai k hks
          · have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left hli
            simpa [a, hki, hli] using hb.2.1 k hks l hls hkl
      have hsum_s : (∑ k ∈ s, a k) = ∑ k ∈ s, b k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hki : k ≠ i := hne k hk
        simp [a, hki]
      have hsum_a : ∑ k ∈ insert i s, a k = e := by
        rw [Finset.sum_insert hi]
        have hai_a : a i = ai := by simp [a]
        rw [hai_a, hsum_s, hb.2.2]
        dsimp [e']
        abel
      have hasupp : ∀ k ∈ insert i s, Supported e (a k) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with hki | hk
        · have hak : a k = ai := by simp [a, hki]
          rw [hak]
          exact hae
        · have hki : k ≠ i := hne k hk
          have hak : a k = b k := by simp [a, hki]
          rw [hak]
          have he_eq : e = e' + ai := by
            dsimp [e']
            abel
          constructor
          · calc
              e * b k = (e' + ai) * b k := by rw [he_eq]
              _ = e' * b k + ai * b k := by rw [add_mul]
              _ = b k := by rw [(hbe' k hk).1, hai_b k hk, add_zero]
          · calc
              b k * e = b k * (e' + ai) := by rw [he_eq]
              _ = b k * e' + b k * ai := by rw [mul_add]
              _ = b k := by rw [(hbe' k hk).2, hb_ai k hk, add_zero]
      have hamap : ∀ k ∈ insert i s, q (a k) = p k := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simpa [a] using haiq
        · have hki : k ≠ i := hne k hk
          simpa [a, hki] using hbq k hk
      exact ⟨a, ⟨haid, haorth, hsum_a⟩, hasupp, hamap⟩

lemma lift_complete_one {R S ι : Type*} [Ring R] [Ring S]
    (q : R →+* S) (hq : Function.Surjective q) (hn : NilKernel q)
    {s : Finset ι} {p : ι → S} (hp : CompleteAt s p 1) :
    ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
  obtain ⟨a, ha, _, hqa⟩ :=
    lift_complete_supported q hq hn s p 1 (by simp)
      hp.1 hp.2.1
      (by
        intro i _
        simp [Supported])
      (by simpa using hp.2.2)
  exact ⟨a, ha, hqa⟩

end OMA.S_mo_238155

theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ q ι s p hp
    classical
    have hm : CompleteAt s (fun i => q (p i)) 1 :=
      completeAt_map_one q hp
    let t : Finset ι := s.filter fun i => q (p i) ≠ 0
    have hts : t ⊆ s := by
      intro i hi
      exact (Finset.mem_filter.mp hi).1
    have hsumt : (∑ i ∈ t, q (p i)) = ∑ i ∈ s, q (p i) := by
      apply Finset.sum_subset hts
      intro i his hit
      by_contra hne
      apply hit
      exact Finset.mem_filter.mpr ⟨his, hne⟩
    have ht : CompleteAt t (fun i => q (p i)) 1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact hm.1 i (hts hi)
      · intro i hi j hj hij
        exact hm.2.1 i (hts hi) j (hts hj) hij
      · exact hsumt.trans hm.2.2
    refine ⟨hm, t, ?_, ht, ?_⟩
    · intro i
      simp [t]
    · exact Finset.card_filter_le _ _
  · intro R S _ _ q hq hn
    have hz : ∀ a : R, a * a = a → (q a = 0 ↔ a = 0) := by
      intro a ha
      constructor
      · intro hqa
        exact idempotent_eq_zero_of_nilpotent ha (hn a hqa)
      · intro ha0
        subst a
        simp
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      refine ⟨hz e he, ?_⟩
      constructor
      · intro hSe a ha hae
        have hqa : q a * q a = q a := by
          rw [← map_mul, ha]
        have hqae : Supported (q e) (q a) := by
          constructor
          · rw [← map_mul, hae.1]
          · rw [← map_mul, hae.2]
        rcases hSe (q a) hqa hqae with hqa0 | heqa
        · exact Or.inl ((hz a ha).mp hqa0)
        · have hqsub : q (e - a) = 0 := by
            rw [map_sub, heqa, sub_self]
          have hea0 : e - a = 0 :=
            (hz (e - a) (idempotent_sub_of_supported he ha hae)).mp hqsub
          have hea : e = a := sub_eq_zero.mp hea0
          exact Or.inr hea.symm
      · intro hRe b hb hbe
        obtain ⟨a, ha, hae, hqa⟩ :=
          lift_idempotent_supported q hq hn he hb hbe
        rcases hRe a ha hae with ha0 | hea
        · left
          rw [← hqa, ha0, map_zero]
        · right
          rw [← hqa, hea]
    · intro ι s
      constructor
      · rintro ⟨p, hp, hpnz⟩
        refine ⟨fun i => q (p i), completeAt_map_one q hp, ?_⟩
        intro i hi hqi
        apply hpnz i hi
        exact (hz (p i) (hp.1 i hi)).mp hqi
      · rintro ⟨p, hp, hpnz⟩
        obtain ⟨a, ha, hqa⟩ := lift_complete_one q hq hn hp
        refine ⟨a, ha, ?_⟩
        intro i hi hai
        apply hpnz i hi
        rw [← hqa i hi, hai, map_zero]
    · intro ι s p hp
      exact lift_complete_one q hq hn hp
  · refine ⟨(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), rfl, rfl, ?_⟩
    all_goals norm_num [compose, Prod.ext_iff]
