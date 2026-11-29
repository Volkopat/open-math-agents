import OMAStatements.S_oeis_a392707
import Mathlib

namespace OMA.P_oeis_a392707

open OMA.S_oeis_a392707

private def firstSums (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (prev + x) :: firstSums x xs

private def toOddsAux (prev : ℕ) : List ℕ → Multiset ℕ
  | [] => 0
  | x :: xs => Multiset.replicate (x - prev) (2 * xs.length + 1) + toOddsAux x xs

private def countGe (M : Multiset ℕ) (c : ℕ) : ℕ :=
  (M.filter (fun y => c ≤ y)).card

private def maxOddLen (M : Multiset ℕ) : ℕ :=
  (M.toFinset.sup id + 1) / 2

private def fromOdds (M : Multiset ℕ) : List ℕ :=
  (List.range (maxOddLen M)).map (fun j => countGe M (2 * (maxOddLen M - 1 - j) + 1))

private lemma pas0Aux_firstSums (prev : ℕ) (s : List ℕ) :
    pas0Aux (prev : ℤ) (firstSums prev s) = s.map (fun x : ℕ => (x : ℤ)) := by
  induction s generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [firstSums, pas0Aux, List.map_cons]
    have hsub : ((prev + x : ℕ) : ℤ) - (prev : ℤ) = (x : ℤ) := by push_cast; ring
    rw [hsub, ih x]

private lemma firstSums_pas0Aux_toNat (prev : ℕ) (q : List ℕ)
    (hp : ((prev : ℤ) :: pas0Aux (prev : ℤ) q).Pairwise (· ≤ ·)) :
    firstSums prev ((pas0Aux (prev : ℤ) q).map Int.toNat) = q := by
  induction q generalizing prev with
  | nil => rfl
  | cons a qs ih =>
    simp only [pas0Aux, List.map_cons, firstSums] at hp ⊢
    have hle : (prev : ℤ) ≤ (a : ℤ) - (prev : ℤ) := (List.pairwise_cons.mp hp).1 _ (by simp)
    have htail : (((a : ℤ) - (prev : ℤ)) :: pas0Aux ((a : ℤ) - (prev : ℤ)) qs).Pairwise (· ≤ ·) :=
      (List.pairwise_cons.mp hp).2
    have hnn : 0 ≤ (a : ℤ) - (prev : ℤ) := by omega
    have hcast : (((a : ℤ) - (prev : ℤ)).toNat : ℤ) = (a : ℤ) - (prev : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hsum : prev + ((a : ℤ) - (prev : ℤ)).toNat = a := by omega
    rw [hsum]
    congr 1
    rw [← hcast] at htail ⊢
    exact ih _ htail

private lemma pairwise_lt_toNat_of_nonneg (l : List ℤ)
    (hp : l.Pairwise (· < ·)) (hnn : ∀ z ∈ l, 0 ≤ z) :
    (l.map Int.toNat).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine hp.imp_of_mem (fun {a b} ha hb hab => ?_)
  have ha0 := hnn a ha
  have hb0 := hnn b hb
  omega

private lemma firstSums_pairwise (prev : ℕ) (s : List ℕ) (hp : (prev :: s).Pairwise (· ≤ ·)) :
    (firstSums prev s).Pairwise (· ≤ ·) := by
  induction s generalizing prev with
  | nil => simp [firstSums]
  | cons x xs ih =>
    simp only [firstSums, List.pairwise_cons]
    have hprev_le_x : prev ≤ x := (List.pairwise_cons.mp hp).1 x (by simp)
    have hp_xs : (x :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    refine ⟨?_, ih x hp_xs⟩
    have hmem_ge : ∀ (p : ℕ) (t : List ℕ), (p :: t).Pairwise (· ≤ ·) →
        ∀ y ∈ firstSums p t, p + p ≤ y := by
      intro p t
      induction t generalizing p with
      | nil => intro _ _ hy; simp [firstSums] at hy
      | cons a ts iht =>
        intro hpt y hy
        simp only [firstSums, List.mem_cons] at hy
        have hpa : p ≤ a := (List.pairwise_cons.mp hpt).1 a (by simp)
        rcases hy with rfl | hyt
        · omega
        · have := iht a (List.pairwise_cons.mp hpt).2 y hyt
          omega
    intro y hy
    have h1 := hmem_ge x xs hp_xs y hy
    omega

private lemma firstSums_pos (prev : ℕ) (s : List ℕ)
    (hp : (prev :: s).Pairwise (· < ·)) :
    ∀ y ∈ firstSums prev s, 1 ≤ y := by
  induction s generalizing prev with
  | nil => intro y hy; simp [firstSums] at hy
  | cons x xs ih =>
    intro y hy
    simp only [firstSums, List.mem_cons] at hy
    have hpx : prev < x := (List.pairwise_cons.mp hp).1 x (by simp)
    rcases hy with rfl | hys
    · omega
    · exact ih x (List.pairwise_cons.mp hp).2 y hys

private lemma sort_firstSums_eq (s : List ℕ) (hp : (0 :: s).Pairwise (· ≤ ·)) :
    (Multiset.ofList (firstSums 0 s)).sort (· ≤ ·) = firstSums 0 s := by
  have hsort := firstSums_pairwise 0 s hp
  have hperm : ((Multiset.ofList (firstSums 0 s)).sort (· ≤ ·)).Perm (firstSums 0 s) :=
    Multiset.coe_eq_coe.mp ((Multiset.ofList (firstSums 0 s)).sort_eq (· ≤ ·))
  have hlhs : ((Multiset.ofList (firstSums 0 s)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ _
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hlhs hsort

private lemma toOddsAux_sum (prev : ℕ) (s : List ℕ) (hp : (prev :: s).Pairwise (· ≤ ·)) :
    (toOddsAux prev s).sum + 2 * prev * s.length = (firstSums prev s).sum := by
  induction s generalizing prev with
  | nil => simp [toOddsAux, firstSums]
  | cons x xs ih =>
    have hpx : prev ≤ x := (List.pairwise_cons.mp hp).1 x (by simp)
    have hih := ih x (List.pairwise_cons.mp hp).2
    simp only [toOddsAux, firstSums, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      List.sum_cons, List.length_cons]
    have hmul : (x - prev) * (2 * xs.length + 1) + 2 * prev * (xs.length + 1) =
        prev + x + 2 * x * xs.length := by
      zify [hpx]
      ring
    omega

private lemma toOddsAux_mem_odd (prev : ℕ) (s : List ℕ) :
    ∀ y ∈ toOddsAux prev s, Odd y ∧ y ≤ 2 * (s.length - 1) + 1 := by
  induction s generalizing prev with
  | nil => intro y hy; simp [toOddsAux] at hy
  | cons x xs ih =>
    intro y hy
    simp only [toOddsAux, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | hys
    · exact ⟨⟨xs.length, by omega⟩, by simp⟩
    · obtain ⟨hodd, hle⟩ := ih x y hys
      exact ⟨hodd, by simp; omega⟩

private lemma toOddsAux_all_smaller_odd (prev : ℕ) (s : List ℕ) (hp : (prev :: s).Pairwise (· < ·)) :
    ∀ k : ℕ, k < s.length → 2 * k + 1 ∈ toOddsAux prev s := by
  induction s generalizing prev with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    intro k hk
    have hpx : prev < x := (List.pairwise_cons.mp hp).1 x (by simp)
    have hxs : (x :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    simp only [toOddsAux, Multiset.mem_add, Multiset.mem_replicate]
    simp only [List.length_cons] at hk
    by_cases hkeq : k = xs.length
    · subst hkeq
      exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (ih x hxs k (by omega))

private lemma countGe_add (A B : Multiset ℕ) (c : ℕ) :
    countGe (A + B) c = countGe A c + countGe B c := by
  unfold countGe
  rw [Multiset.filter_add, Multiset.card_add]

private lemma countGe_replicate (n a c : ℕ) :
    countGe (Multiset.replicate n a) c = if c ≤ a then n else 0 := by
  unfold countGe
  by_cases h : c ≤ a
  · rw [if_pos h, Multiset.filter_eq_self.mpr (fun y hy => by
      rw [Multiset.mem_replicate] at hy; rw [hy.2]; exact h), Multiset.card_replicate]
  · rw [if_neg h, Multiset.filter_eq_nil.mpr (fun y hy => by
      rw [Multiset.mem_replicate] at hy; rw [hy.2]; exact h), Multiset.card_zero]

private lemma countGe_toOddsAux_ge (prev : ℕ) (s : List ℕ) (k : ℕ) (hk : s.length ≤ k) :
    countGe (toOddsAux prev s) (2 * k + 1) = 0 := by
  unfold countGe
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro y hy
  have hle := (toOddsAux_mem_odd prev s y hy).2
  cases s with
  | nil => simp [toOddsAux] at hy
  | cons x xs =>
    simp only [List.length_cons] at hk hle
    omega

private lemma countGe_toOddsAux_lt (prev : ℕ) (s : List ℕ) (hp : (prev :: s).Pairwise (· ≤ ·)) :
    ∀ k (hk : k < s.length),
      countGe (toOddsAux prev s) (2 * k + 1) + prev = s[s.length - 1 - k]'(by omega) := by
  induction s generalizing prev with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    intro k hk
    have hpx : prev ≤ x := (List.pairwise_cons.mp hp).1 x (by simp)
    have hxs : (x :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    simp only [toOddsAux, countGe_add, countGe_replicate]
    simp only [List.length_cons] at hk ⊢
    by_cases hkeq : k = xs.length
    · subst hkeq
      rw [if_pos (by omega), countGe_toOddsAux_ge x xs xs.length le_rfl]
      have hidx : xs.length + 1 - 1 - xs.length = 0 := by omega
      simp only [hidx, List.getElem_cons_zero]
      omega
    · have hklt : k < xs.length := by omega
      rw [if_pos (by omega)]
      have hih := ih x hxs k hklt
      have hidx : xs.length + 1 - 1 - k = (xs.length - 1 - k) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
      omega

private lemma maxOddLen_toOddsAux (s : List ℕ) (hp : (0 :: s).Pairwise (· < ·)) :
    maxOddLen (toOddsAux 0 s) = s.length := by
  cases s with
  | nil => simp [maxOddLen, toOddsAux]
  | cons x xs =>
    have hx1 : 0 < x := (List.pairwise_cons.mp hp).1 x (by simp)
    have hmem : 2 * xs.length + 1 ∈ toOddsAux 0 (x :: xs) := by
      simp only [toOddsAux, Multiset.mem_add, Multiset.mem_replicate]
      exact Or.inl ⟨by omega, trivial⟩
    have hsup_ge : 2 * xs.length + 1 ≤ (toOddsAux 0 (x :: xs)).toFinset.sup id :=
      Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hmem)
    have hsup_le : (toOddsAux 0 (x :: xs)).toFinset.sup id ≤ 2 * xs.length + 1 := by
      refine Finset.sup_le (fun y hy => ?_)
      have hy' := Multiset.mem_toFinset.mp hy
      have := (toOddsAux_mem_odd 0 (x :: xs) y hy').2
      simpa using this
    have hsup_eq : (toOddsAux 0 (x :: xs)).toFinset.sup id = 2 * xs.length + 1 :=
      le_antisymm hsup_le hsup_ge
    unfold maxOddLen
    rw [hsup_eq]
    simp only [List.length_cons]
    omega

private lemma fromOdds_toOddsAux (s : List ℕ) (hp : (0 :: s).Pairwise (· < ·)) :
    fromOdds (toOddsAux 0 s) = s := by
  unfold fromOdds
  rw [maxOddLen_toOddsAux s hp]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hlt : s.length - 1 - j < s.length := by omega
    have h := countGe_toOddsAux_lt 0 s (hp.imp (fun h => le_of_lt h)) (s.length - 1 - j) hlt
    have hidx : s.length - 1 - (s.length - 1 - j) = j := by omega
    rw [add_zero] at h
    rw [h]
    congr 1

private lemma countGe_sub_succ (M : Multiset ℕ) (hodd : ∀ y ∈ M, Odd y) (k : ℕ) :
    M.count (2 * k + 1) + countGe M (2 * (k + 1) + 1) = countGe M (2 * k + 1) := by
  unfold countGe
  have hsplit : M.filter (fun y => 2 * k + 1 ≤ y) =
      M.filter (fun y => y = 2 * k + 1) + M.filter (fun y => 2 * (k + 1) + 1 ≤ y) := by
    ext y
    rw [Multiset.count_add]
    by_cases hy : y ∈ M
    · obtain ⟨t, rfl⟩ := hodd y hy
      by_cases h1 : t = k
      · subst h1
        rw [Multiset.count_filter_of_pos (by omega),
          Multiset.count_filter_of_pos (p := fun y => y = 2 * t + 1) rfl,
          Multiset.count_filter_of_neg (by omega), add_zero]
      · by_cases h2 : k < t
        · rw [Multiset.count_filter_of_pos (by omega), Multiset.count_filter_of_neg (by omega),
            Multiset.count_filter_of_pos (by omega), zero_add]
        · rw [Multiset.count_filter_of_neg (by omega), Multiset.count_filter_of_neg (by omega),
            Multiset.count_filter_of_neg (by omega), zero_add]
    · have hc : M.count y = 0 := Multiset.count_eq_zero.mpr hy
      simp [Multiset.count_filter, hc]
  have hcard := congr_arg Multiset.card hsplit
  rw [Multiset.card_add] at hcard
  have hcount : (M.filter (fun y => y = 2 * k + 1)).card = M.count (2 * k + 1) := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1; exact Multiset.filter_congr (fun y _ => eq_comm)
  omega

private lemma fromOdds_strict_pairwise (M : Multiset ℕ)
    (hodd : ∀ y ∈ M, Odd y)
    (hdown : ∀ x ∈ M, ∀ y : ℕ, Odd y → y ≤ x → y ∈ M) :
    (0 :: fromOdds M).Pairwise (· < ·) := by
  have hall : ∀ k : ℕ, k < maxOddLen M → 2 * k + 1 ∈ M := by
    intro k hk
    have hne : M ≠ 0 := by intro h0; subst h0; simp [maxOddLen] at hk
    have hne_fs : M.toFinset.Nonempty := by
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      exact ⟨y, Multiset.mem_toFinset.mpr hy⟩
    obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup M.toFinset hne_fs id
    have hm_M : m ∈ M := Multiset.mem_toFinset.mp hm_mem
    obtain ⟨t, ht⟩ := hodd m hm_M
    have hlen : maxOddLen M = t + 1 := by
      unfold maxOddLen; rw [hm_sup]; dsimp [id]; omega
    exact hdown m hm_M (2 * k + 1) ⟨k, rfl⟩ (by omega)
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold fromOdds at hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hm := hall (maxOddLen M - 1 - j) (by omega)
    have hmem_filt : 2 * (maxOddLen M - 1 - j) + 1 ∈
        M.filter (fun y => 2 * (maxOddLen M - 1 - j) + 1 ≤ y) :=
      Multiset.mem_filter.mpr ⟨hm, le_rfl⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem_filt⟩
  · unfold fromOdds
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hi hj
    have hstep : ∀ a b : ℕ, a < b → b < maxOddLen M →
        countGe M (2 * b + 1) < countGe M (2 * a + 1) := by
      intro a b hab hb
      have hpos : 0 < M.count (2 * a + 1) := Multiset.count_pos.mpr (hall a (by omega))
      have hsub := countGe_sub_succ M hodd a
      have hle : countGe M (2 * b + 1) ≤ countGe M (2 * (a + 1) + 1) := by
        unfold countGe
        refine Multiset.card_le_card (Multiset.le_iff_count.mpr (fun y => ?_))
        by_cases h1 : 2 * b + 1 ≤ y
        · rw [Multiset.count_filter_of_pos h1, Multiset.count_filter_of_pos (by omega)]
        · rw [Multiset.count_filter_of_neg h1]; exact Nat.zero_le _
      omega
    exact hstep (maxOddLen M - 1 - j) (maxOddLen M - 1 - i) (by omega) (by omega)

private lemma toOddsAux_fromOdds (M : Multiset ℕ)
    (hodd : ∀ y ∈ M, Odd y)
    (hdown : ∀ x ∈ M, ∀ y : ℕ, Odd y → y ≤ x → y ∈ M) :
    toOddsAux 0 (fromOdds M) = M := by
  have hp := (fromOdds_strict_pairwise M hodd hdown).imp (fun h => le_of_lt h)
  have hge_eq : ∀ k : ℕ, countGe (toOddsAux 0 (fromOdds M)) (2 * k + 1) = countGe M (2 * k + 1) := by
    intro k
    have hlen : (fromOdds M).length = maxOddLen M := by simp [fromOdds]
    by_cases hk : k < maxOddLen M
    · have h := countGe_toOddsAux_lt 0 (fromOdds M) hp k (by omega)
      rw [add_zero] at h
      rw [h]
      simp only [fromOdds, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; omega
    · rw [countGe_toOddsAux_ge 0 (fromOdds M) k (by omega)]
      symm
      unfold countGe
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro y hy
      have hle_sup : y ≤ M.toFinset.sup id :=
        Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hy)
      obtain ⟨t, rfl⟩ := hodd y hy
      unfold maxOddLen at hk
      omega
  ext y
  rcases Nat.even_or_odd y with hev | ⟨k, rfl⟩
  · have h1 : (toOddsAux 0 (fromOdds M)).count y = 0 := by
      rw [Multiset.count_eq_zero]
      intro hy
      have hodd_y := (toOddsAux_mem_odd 0 (fromOdds M) y hy).1
      rcases hev with ⟨t, rfl⟩; rcases hodd_y with ⟨s, hs⟩; omega
    have h2 : M.count y = 0 := by
      rw [Multiset.count_eq_zero]
      intro hy
      have hodd_y := hodd y hy
      rcases hev with ⟨t, rfl⟩; rcases hodd_y with ⟨s, hs⟩; omega
    rw [h1, h2]
  · have h1 := countGe_sub_succ (toOddsAux 0 (fromOdds M))
      (fun z hz => (toOddsAux_mem_odd 0 (fromOdds M) z hz).1) k
    have h2 := countGe_sub_succ M hodd k
    have hg1 := hge_eq k
    have hg2 := hge_eq (k + 1)
    omega

private abbrev ValidStrictS (n : ℕ) :=
  { s : List ℕ // (0 :: s).Pairwise (· < ·) ∧ (firstSums 0 s).sum = n }

private def equivPartToStrictS (n : ℕ) :
    { p : Nat.Partition n // (0 :: pas0 (p.parts.sort (· ≤ ·))).Pairwise (· < ·) } ≃ ValidStrictS n where
  toFun p :=
    let q := p.val.parts.sort (· ≤ ·)
    let s := (pas0 q).map Int.toNat
    ⟨s, by
      have hp := p.property
      have hnn : ∀ z ∈ (0 :: pas0 q), 0 ≤ z := by
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hp).1 z hz')
      have hps : (0 :: s).Pairwise (· < ·) := by
        have h := pairwise_lt_toNat_of_nonneg (0 :: pas0 q) hp hnn
        simpa [s] using h
      have hfs : firstSums 0 s = q :=
        firstSums_pas0Aux_toNat 0 q (hp.imp (fun h => le_of_lt h))
      have hsum : (firstSums 0 s).sum = n := by
        rw [hfs]
        have hperm := p.val.parts.sort_eq (· ≤ ·)
        have := p.val.parts_sum
        change (Multiset.ofList q) = p.val.parts at hperm
        rw [← hperm, Multiset.sum_coe] at this
        exact this
      exact ⟨hps, hsum⟩⟩
  invFun s :=
    ⟨{ parts := Multiset.ofList (firstSums 0 s.val)
       parts_pos := fun {x} hx => by
         have h1 := firstSums_pos 0 s.val s.property.1 x (Multiset.mem_coe.mp hx)
         omega
       parts_sum := by
         rw [Multiset.sum_coe]; exact s.property.2 },
     by
       change (0 :: pas0 ((Multiset.ofList (firstSums 0 s.val)).sort (· ≤ ·))).Pairwise (· < ·)
       rw [sort_firstSums_eq s.val (s.property.1.imp (fun h => le_of_lt h)), pas0]
       have hpf := pas0Aux_firstSums 0 s.val
       simp only [Nat.cast_zero] at hpf
       rw [hpf]
       have h := s.property.1
       have hmap : ((0 :: s.val).map (fun x : ℕ => (x : ℤ))).Pairwise (· < ·) := by
         rw [List.pairwise_map]
         exact h.imp (fun {a b} hab => by exact_mod_cast hab)
       simpa using hmap⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    change Multiset.ofList (firstSums 0 ((pas0 (p.val.parts.sort (· ≤ ·))).map Int.toNat)) = p.val.parts
    have hp_le : (((0 : ℕ) : ℤ) :: pas0Aux ((0 : ℕ) : ℤ) (p.val.parts.sort (· ≤ ·))).Pairwise (· ≤ ·) := by
      have hp' : ((0 : ℤ) :: pas0Aux 0 (p.val.parts.sort (· ≤ ·))).Pairwise (· < ·) := p.property
      simpa only [Nat.cast_zero] using hp'.imp (fun {a b} (h : a < b) => le_of_lt h)
    have hfp := firstSums_pas0Aux_toNat 0 (p.val.parts.sort (· ≤ ·)) hp_le
    simp only [Nat.cast_zero] at hfp
    rw [pas0, hfp]
    exact p.val.parts.sort_eq (· ≤ ·)
  right_inv s := by
    apply Subtype.ext
    change (pas0 ((Multiset.ofList (firstSums 0 s.val)).sort (· ≤ ·))).map Int.toNat = s.val
    rw [sort_firstSums_eq s.val (s.property.1.imp (fun h => le_of_lt h)), pas0]
    have hpf := pas0Aux_firstSums 0 s.val
    simp only [Nat.cast_zero] at hpf
    rw [hpf, List.map_map]
    have hcomp : (Int.toNat ∘ fun x : ℕ => (x : ℤ)) = id := by funext x; rfl
    rw [hcomp, List.map_id]

private def equivStrictSToA053251 (n : ℕ) :
    ValidStrictS n ≃
      { r : Nat.Partition n //
        (∀ x ∈ r.parts, Odd x) ∧ (∀ x ∈ r.parts, ∀ y : ℕ, Odd y → y ≤ x → y ∈ r.parts) } where
  toFun s :=
    ⟨{ parts := toOddsAux 0 s.val
       parts_pos := fun {x} hx => by
         obtain ⟨k, rfl⟩ := (toOddsAux_mem_odd 0 s.val x hx).1
         omega
       parts_sum := by
         have h := toOddsAux_sum 0 s.val (s.property.1.imp (fun h => le_of_lt h))
         have hs := s.property.2
         omega },
     ⟨fun x hx => (toOddsAux_mem_odd 0 s.val x hx).1,
      fun x hx y hy hyx => by
        obtain ⟨k, rfl⟩ := hy
        have hle := (toOddsAux_mem_odd 0 s.val x hx).2
        have hne : s.val ≠ [] := by
          intro h0
          have hx' : x ∈ toOddsAux 0 s.val := hx
          rw [h0] at hx'
          simp [toOddsAux] at hx'
        have hlen_pos : 0 < s.val.length := List.length_pos_of_ne_nil hne
        exact toOddsAux_all_smaller_odd 0 s.val s.property.1 k (by omega)⟩⟩
  invFun r :=
    ⟨fromOdds r.val.parts,
      fromOdds_strict_pairwise r.val.parts r.property.1 r.property.2,
      by
        have hp := (fromOdds_strict_pairwise r.val.parts r.property.1 r.property.2).imp (fun h => le_of_lt h)
        have h := toOddsAux_sum 0 (fromOdds r.val.parts) hp
        rw [toOddsAux_fromOdds r.val.parts r.property.1 r.property.2, r.val.parts_sum] at h
        omega⟩
  left_inv s := by
    apply Subtype.ext
    exact fromOdds_toOddsAux s.val s.property.1
  right_inv r := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact toOddsAux_fromOdds r.val.parts r.property.1 r.property.2

lemma solve_a392707 : ∀ n : ℕ, 1 ≤ n → a392707Count n = a053251Count n := by
  intro n _
  unfold a392707Count a053251Count
  exact Nat.card_congr ((equivPartToStrictS n).trans (equivStrictSToA053251 n))

end OMA.P_oeis_a392707

theorem OMA.solution : type_of% @OMA.S_oeis_a392707.main :=
  OMA.P_oeis_a392707.solve_a392707
