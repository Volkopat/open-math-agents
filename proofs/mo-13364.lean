import OMAStatements.S_mo_13364

open OMA.S_mo_13364

namespace MO13364

section generic

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def GP (P : I → Finset V) : Prop :=
  (∀ i, (P i).card = 2) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (∀ v, ∃ i, v ∈ P i)

def GV (P Q R : I → Finset V) : Prop :=
  GP P ∧ GP Q ∧ GP R ∧ (∀ i j, P i ≠ Q j) ∧ (∀ i j, P i ≠ R j) ∧ (∀ i j, Q i ≠ R j)

def gcost (P Q R : I → Finset V) (π σ : Equiv.Perm I) : ℕ :=
  ∑ i, (P i ∪ Q (π i) ∪ R (σ i)).card

omit [Fintype V] in
lemma card_union_ge_three {A B : Finset V} (hA : A.card = 2) (hB : B.card = 2) (hAB : A ≠ B) :
    3 ≤ (A ∪ B).card := by
  by_contra h
  have h2 : (A ∪ B).card ≤ 2 := by omega
  have hA' : A = A ∪ B :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hB' : B = A ∪ B :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact hAB (hA'.trans hB'.symm)

omit [Fintype V] in
lemma card_union3_ge {A B C : Finset V} (hA : A.card = 2) (hB : B.card = 2) (hAB : A ≠ B) :
    3 ≤ (A ∪ B ∪ C).card :=
  le_trans (card_union_ge_three hA hB hAB) (Finset.card_le_card Finset.subset_union_left)

omit [Fintype V] in
lemma tri_parity {A B C : Finset V} (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hU : (A ∪ B ∪ C).card = 3) (v : V) :
    ((if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) + (if v ∈ C then 1 else 0) : ℕ) = 0 ∨
    ((if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) + (if v ∈ C then 1 else 0) : ℕ) = 2 := by
  set U := A ∪ B ∪ C with hUdef
  have hAU : A ⊆ U := fun x hx => by simp [hUdef, hx]
  have hBU : B ⊆ U := fun x hx => by simp [hUdef, hx]
  have hCU : C ⊆ U := fun x hx => by simp [hUdef, hx]
  have key : ∀ D : Finset V, D ⊆ U → D.card = 2 →
      ∃ a, a ∈ U ∧ ∀ x, x ∈ D ↔ x ∈ U ∧ x ≠ a := by
    intro D hD hD2
    have h1 : (U \ D).card = 1 := by
      rw [Finset.card_sdiff_of_subset hD]; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hmem : ∀ x, x = a ↔ x ∈ U ∧ x ∉ D := by
      intro x
      have := Finset.ext_iff.mp ha x
      simpa using this.symm
    refine ⟨a, ((hmem a).mp rfl).1, fun x => ?_⟩
    constructor
    · intro hx
      refine ⟨hD hx, fun hxa => ?_⟩
      exact ((hmem x).mp hxa).2 hx
    · rintro ⟨hxU, hxa⟩
      by_contra hxD
      exact hxa ((hmem x).mpr ⟨hxU, hxD⟩)
  obtain ⟨a, haU, hkA⟩ := key A hAU hA
  obtain ⟨b, hbU, hkB⟩ := key B hBU hB
  obtain ⟨c, hcU, hkC⟩ := key C hCU hC
  have hab : a ≠ b := by
    rintro rfl
    apply hAB
    ext x
    rw [hkA, hkB]
  have hac : a ≠ c := by
    rintro rfl
    apply hAC
    ext x
    rw [hkA, hkC]
  have hbc : b ≠ c := by
    rintro rfl
    apply hBC
    ext x
    rw [hkB, hkC]
  have hS : ({a, b, c} : Finset V) = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hU]
      exact (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm.le
  by_cases hv : v ∈ U
  · rw [← hS] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · right
      simp [hkA, hkB, hkC, hab, hac, haU]
    · right
      simp [hkA, hkB, hkC, hab.symm, hbc, hbU]
    · right
      simp [hkA, hkB, hkC, hac.symm, hbc.symm, hcU]
  · left
    have h1 : v ∉ A := fun h => hv (hAU h)
    have h2 : v ∉ B := fun h => hv (hBU h)
    have h3 : v ∉ C := fun h => hv (hCU h)
    simp [h1, h2, h3]

omit [Fintype V] [DecidableEq I] in
lemma pairing_sum_one {P : I → Finset V} (hP : GP P) (v : V) :
    (∑ i, (if v ∈ P i then 1 else 0) : ℕ) = 1 := by
  obtain ⟨_, hdis, hcov⟩ := hP
  obtain ⟨i0, hi0⟩ := hcov v
  rw [Finset.sum_eq_single i0]
  · simp [hi0]
  · intro j _ hj
    have := hdis j i0 hj
    have hvj : v ∉ P j := fun h => Finset.disjoint_left.mp this h hi0
    simp [hvj]
  · intro h
    exact absurd (Finset.mem_univ i0) h

omit [DecidableEq I] in
lemma card_V_eq {P : I → Finset V} (hP : GP P) : Fintype.card V = 2 * Fintype.card I := by
  obtain ⟨hc, hdis, hcov⟩ := hP
  have h1 : (Finset.univ.biUnion P) = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov v
  have h2 : (Finset.univ.biUnion P).card = ∑ i, (P i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdis i j hij)
  rw [h1] at h2
  simp only [Finset.card_univ, hc, Finset.sum_const, smul_eq_mul] at h2
  rw [h2]
  ring

omit [Fintype V] [DecidableEq I] in
lemma cover_nontri {P Q R : I → Finset V} (hv : GV P Q R) (π σ : Equiv.Perm I) (v : V) :
    ∃ i, 4 ≤ (P i ∪ Q (π i) ∪ R (σ i)).card ∧ v ∈ P i ∪ Q (π i) ∪ R (σ i) := by
  obtain ⟨hP, hQ, hR, hPQ, hPR, hQR⟩ := hv
  by_contra hcon
  push Not at hcon
  have hsum : (∑ i, ((if v ∈ P i then 1 else 0) + (if v ∈ Q (π i) then 1 else 0)
      + (if v ∈ R (σ i) then 1 else 0)) : ℕ) = 3 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, pairing_sum_one hP v,
      Equiv.sum_comp π (fun i => if v ∈ Q i then 1 else 0),
      Equiv.sum_comp σ (fun i => if v ∈ R i then 1 else 0),
      pairing_sum_one hQ v, pairing_sum_one hR v]
  have hdvd : (2 : ℕ) ∣ (∑ i, ((if v ∈ P i then 1 else 0) + (if v ∈ Q (π i) then 1 else 0)
      + (if v ∈ R (σ i) then 1 else 0)) : ℕ) := by
    apply Finset.dvd_sum
    intro i _
    have h3 : 3 ≤ (P i ∪ Q (π i) ∪ R (σ i)).card :=
      card_union3_ge (hP.1 i) (hQ.1 (π i)) (hPQ i (π i))
    by_cases hvi : v ∈ P i ∪ Q (π i) ∪ R (σ i)
    · have h4 := hcon i
      have hcard : (P i ∪ Q (π i) ∪ R (σ i)).card = 3 := by
        by_contra hne
        exact absurd hvi (h4 (by omega))
      rcases tri_parity (hP.1 i) (hQ.1 (π i)) (hR.1 (σ i)) (hPQ i (π i)) (hPR i (σ i))
        (hQR (π i) (σ i)) hcard v with h | h <;> simp [h]
    · have e1 : v ∉ P i := fun h => hvi (by simp [h])
      have e2 : v ∉ Q (π i) := fun h => hvi (by simp [h])
      have e3 : v ∉ R (σ i) := fun h => hvi (by simp [h])
      simp [e1, e2, e3]
  rw [hsum] at hdvd
  omega

omit [DecidableEq I] in
theorem lower_bound {P Q R : I → Finset V} (hv : GV P Q R) (π σ : Equiv.Perm I) :
    (7 * Fintype.card I + 1) / 2 ≤ gcost P Q R π σ := by
  have hP := hv.1
  have hQ := hv.2.1
  have hR := hv.2.2.1
  have hPQ := hv.2.2.2.1
  set U : I → Finset V := fun i => P i ∪ Q (π i) ∪ R (σ i) with hU
  have h3 : ∀ i, 3 ≤ (U i).card := fun i =>
    card_union3_ge (hP.1 i) (hQ.1 (π i)) (hPQ i (π i))
  set N : Finset I := Finset.univ.filter (fun i => 4 ≤ (U i).card) with hN
  have hcostU : gcost P Q R π σ = ∑ i, (U i).card := rfl
  -- first bound
  have b1 : 3 * Fintype.card I + N.card ≤ gcost P Q R π σ := by
    have : ∑ i : I, (3 + (if 4 ≤ (U i).card then 1 else 0)) ≤ ∑ i, (U i).card := by
      apply Finset.sum_le_sum
      intro i _
      have := h3 i
      split_ifs with h <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_boole] at this
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [hcostU]
    have hN' : (Finset.univ.filter (fun i => 4 ≤ (U i).card)).card = N.card := rfl
    simp only [Nat.cast_id] at this
    omega
  -- second bound
  have hcover : N.biUnion U = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨i, hi4, hiv⟩ := cover_nontri hv π σ v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi4⟩, hiv⟩
  have hcardV : Fintype.card V = 2 * Fintype.card I := card_V_eq hP
  have b2 : 3 * (Fintype.card I - N.card) + 2 * Fintype.card I ≤ gcost P Q R π σ := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => 4 ≤ (U i).card) (fun i => (U i).card)
    have hA : 2 * Fintype.card I ≤ ∑ i ∈ N, (U i).card := by
      have := Finset.card_biUnion_le (s := N) (t := U)
      rw [hcover, Finset.card_univ] at this
      omega
    have hB : 3 * (Finset.univ.filter (fun i => ¬ 4 ≤ (U i).card)).card ≤
        ∑ i ∈ Finset.univ.filter (fun i => ¬ 4 ≤ (U i).card), (U i).card := by
      calc 3 * (Finset.univ.filter (fun i => ¬ 4 ≤ (U i).card)).card
          = ∑ i ∈ Finset.univ.filter (fun i => ¬ 4 ≤ (U i).card), 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => h3 i)
    have hcc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
      (fun i => 4 ≤ (U i).card)
    rw [Finset.card_univ] at hcc
    rw [hcostU]
    rw [← hsplit]
    rw [← hN] at hsplit hcc ⊢
    omega
  have hNle : N.card ≤ Fintype.card I := by
    have := Finset.card_le_univ N
    simpa using this
  omega

end generic

section build

def sumF {V1 V2 I1 I2 : Type} (A : I1 → Finset V1) (B : I2 → Finset V2) :
    I1 ⊕ I2 → Finset (V1 ⊕ V2)
  | Sum.inl i => (A i).map Function.Embedding.inl
  | Sum.inr j => (B j).map Function.Embedding.inr

variable {V1 V2 I1 I2 : Type} [Fintype V1] [DecidableEq V1] [Fintype I1] [DecidableEq I1]
  [Fintype V2] [DecidableEq V2] [Fintype I2] [DecidableEq I2]

omit [Fintype V1] [DecidableEq V1] [Fintype I1] [DecidableEq I1] [Fintype V2] [DecidableEq V2]
  [Fintype I2] [DecidableEq I2] in
lemma sumF_gp {A : I1 → Finset V1} {B : I2 → Finset V2} (hA : GP A) (hB : GP B) :
    GP (sumF A B) := by
  obtain ⟨hAc, hAd, hAv⟩ := hA
  obtain ⟨hBc, hBd, hBv⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rcases z with i | j
    · simp [sumF, hAc]
    · simp [sumF, hBc]
  · intro z w hzw
    rcases z with i | j <;> rcases w with k | l
    · have hik : i ≠ k := fun h => hzw (by rw [h])
      simp only [sumF]
      exact (Finset.disjoint_map _).mpr (hAd i k hik)
    · simp only [sumF]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hx'
      cases hb
    · simp only [sumF]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hx'
      cases hb
    · have hjl : j ≠ l := fun h => hzw (by rw [h])
      simp only [sumF]
      exact (Finset.disjoint_map _).mpr (hBd j l hjl)
  · intro v
    rcases v with x | y
    · obtain ⟨i, hi⟩ := hAv x
      exact ⟨Sum.inl i, by simp [sumF, hi]⟩
    · obtain ⟨j, hj⟩ := hBv y
      exact ⟨Sum.inr j, by simp [sumF, hj]⟩

omit [Fintype V1] [DecidableEq V1] [Fintype I1] [DecidableEq I1] [Fintype V2] [DecidableEq V2]
  [Fintype I2] [DecidableEq I2] in
lemma sumF_ne {A A' : I1 → Finset V1} {B B' : I2 → Finset V2}
    (hAc : ∀ i, (A i).card = 2) (hBc : ∀ j, (B j).card = 2)
    (h1 : ∀ i j, A i ≠ A' j) (h2 : ∀ i j, B i ≠ B' j) (z w : I1 ⊕ I2) :
    sumF A B z ≠ sumF A' B' w := by
  rcases z with i | j <;> rcases w with k | l
  · simp only [sumF]
    intro h
    exact h1 i k (Finset.map_inj.mp h)
  · simp only [sumF]
    intro h
    have hne : (A i).Nonempty := Finset.card_pos.mp (by rw [hAc i]; omega)
    obtain ⟨x, hx⟩ := hne
    have : (Sum.inl x : V1 ⊕ V2) ∈ (A i).map (Function.Embedding.inl : V1 ↪ V1 ⊕ V2) := by
      simp [hx]
    rw [h] at this
    simp at this
  · simp only [sumF]
    intro h
    have hne : (B j).Nonempty := Finset.card_pos.mp (by rw [hBc j]; omega)
    obtain ⟨x, hx⟩ := hne
    have : (Sum.inr x : V1 ⊕ V2) ∈ (B j).map (Function.Embedding.inr : V2 ↪ V1 ⊕ V2) := by
      simp [hx]
    rw [h] at this
    simp at this
  · simp only [sumF]
    intro h
    exact h2 j l (Finset.map_inj.mp h)

omit [Fintype V1] [DecidableEq V1] [Fintype I1] [DecidableEq I1] [Fintype V2] [DecidableEq V2]
  [Fintype I2] [DecidableEq I2] in
lemma sumF_gv {P1 Q1 R1 : I1 → Finset V1} {P2 Q2 R2 : I2 → Finset V2}
    (h1 : GV P1 Q1 R1) (h2 : GV P2 Q2 R2) :
    GV (sumF P1 P2) (sumF Q1 Q2) (sumF R1 R2) := by
  obtain ⟨hP1, hQ1, hR1, hPQ1, hPR1, hQR1⟩ := h1
  obtain ⟨hP2, hQ2, hR2, hPQ2, hPR2, hQR2⟩ := h2
  refine ⟨sumF_gp hP1 hP2, sumF_gp hQ1 hQ2, sumF_gp hR1 hR2, ?_, ?_, ?_⟩
  · intro z w
    exact sumF_ne hP1.1 hP2.1 hPQ1 hPQ2 z w
  · intro z w
    exact sumF_ne hP1.1 hP2.1 hPR1 hPR2 z w
  · intro z w
    exact sumF_ne hQ1.1 hQ2.1 hQR1 hQR2 z w

omit [Fintype V1] [DecidableEq I1] [Fintype V2] [DecidableEq I2] in
lemma gcost_sum {P1 Q1 R1 : I1 → Finset V1} {P2 Q2 R2 : I2 → Finset V2}
    (π1 σ1 : Equiv.Perm I1) (π2 σ2 : Equiv.Perm I2) :
    gcost (sumF P1 P2) (sumF Q1 Q2) (sumF R1 R2) (Equiv.sumCongr π1 π2) (Equiv.sumCongr σ1 σ2)
      = gcost P1 Q1 R1 π1 σ1 + gcost P2 Q2 R2 π2 σ2 := by
  unfold gcost
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [sumF, ← Finset.map_union]
  · apply Finset.sum_congr rfl
    intro i _
    simp [sumF, ← Finset.map_union]

end build

def Good (p c : ℕ) : Prop :=
  ∃ (V I : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype I) (_ : DecidableEq I)
    (P Q R : I → Finset V), Fintype.card I = p ∧ GV P Q R ∧
    ∃ π σ : Equiv.Perm I, gcost P Q R π σ = c

lemma good_add {p q c d : ℕ} (h1 : Good p c) (h2 : Good q d) : Good (p + q) (c + d) := by
  obtain ⟨V1, I1, _, _, _, _, P1, Q1, R1, hc1, hv1, π1, σ1, hk1⟩ := h1
  obtain ⟨V2, I2, _, _, _, _, P2, Q2, R2, hc2, hv2, π2, σ2, hk2⟩ := h2
  refine ⟨V1 ⊕ V2, I1 ⊕ I2, inferInstance, inferInstance, inferInstance, inferInstance,
    sumF P1 P2, sumF Q1 Q2, sumF R1 R2, ?_, sumF_gv hv1 hv2,
    Equiv.sumCongr π1 π2, Equiv.sumCongr σ1 σ2, ?_⟩
  · rw [Fintype.card_sum, hc1, hc2]
  · rw [gcost_sum, hk1, hk2]

lemma good_k4 : Good 2 7 := by
  refine ⟨Fin 4, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    (![{0, 1}, {2, 3}] : Fin 2 → Finset (Fin 4)), ![{0, 2}, {1, 3}], ![{0, 3}, {1, 2}], by simp, ?_,
    Equiv.refl _, Equiv.swap 0 1, ?_⟩
  · unfold GV GP
    decide
  · unfold gcost
    decide

lemma good_six : Good 3 11 := by
  refine ⟨Fin 6, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    (![{0, 1}, {2, 3}, {4, 5}] : Fin 3 → Finset (Fin 6)), ![{0, 2}, {1, 4}, {3, 5}], ![{0, 3}, {1, 5}, {2, 4}], by simp, ?_,
    Equiv.swap 1 2, Equiv.swap 1 2, ?_⟩
  · unfold GV GP
    decide
  · unfold gcost
    decide

lemma good_all : ∀ p : ℕ, 2 ≤ p → Good p ((7 * p + 1) / 2) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    by_cases h2 : p = 2
    · subst h2
      exact good_k4
    by_cases h3 : p = 3
    · subst h3
      exact good_six
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have := good_add (ih q (by omega) (by omega)) good_k4
    have e : (7 * (q + 2) + 1) / 2 = (7 * q + 1) / 2 + 7 := by omega
    rw [e]
    exact this

lemma transport {p c : ℕ} (h : Good p c) :
    ∃ P Q R : Fin p → Finset (Fin (2 * p)), Valid P Q R ∧
      ∃ π σ : Equiv.Perm (Fin p), cost P Q R π σ = c := by
  obtain ⟨V, I, _, _, _, _, P, Q, R, hcard, hv, π, σ, hk⟩ := h
  have hV : Fintype.card V = 2 * p := by rw [card_V_eq hv.1, hcard]
  let eI : I ≃ Fin p := Fintype.equivFinOfCardEq hcard
  let eV : V ≃ Fin (2 * p) := Fintype.equivFinOfCardEq hV
  have tr : ∀ {D : I → Finset V}, GP D →
      IsPairing (fun i : Fin p => (D (eI.symm i)).map eV.toEmbedding) := by
    intro D hD
    obtain ⟨hc, hd, hcov⟩ := hD
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp [hc]
    · intro i j hij
      have : eI.symm i ≠ eI.symm j := fun h => hij (eI.symm.injective h)
      exact (Finset.disjoint_map _).mpr (hd _ _ this)
    · intro v
      obtain ⟨i, hi⟩ := hcov (eV.symm v)
      exact ⟨eI i, by simp [hi]⟩
  have trne : ∀ {D D' : I → Finset V}, (∀ i j, D i ≠ D' j) →
      ∀ i j : Fin p, (D (eI.symm i)).map eV.toEmbedding ≠ (D' (eI.symm j)).map eV.toEmbedding := by
    intro D D' hne i j heq
    exact hne _ _ (Finset.map_inj.mp heq)
  refine ⟨fun i => (P (eI.symm i)).map eV.toEmbedding, fun i => (Q (eI.symm i)).map eV.toEmbedding,
    fun i => (R (eI.symm i)).map eV.toEmbedding,
    ⟨tr hv.1, tr hv.2.1, tr hv.2.2.1, trne hv.2.2.2.1, trne hv.2.2.2.2.1, trne hv.2.2.2.2.2⟩,
    eI.symm.trans (π.trans eI), eI.symm.trans (σ.trans eI), ?_⟩
  rw [← hk]
  unfold cost gcost
  rw [← Equiv.sum_comp eI.symm (fun j => (P j ∪ Q (π j) ∪ R (σ j)).card)]
  apply Finset.sum_congr rfl
  intro i _
  simp [← Finset.map_union]

end MO13364

theorem OMA.solution : type_of% @OMA.S_mo_13364.main := by
  refine ⟨?_, ?_⟩
  · intro p P Q R hv π σ
    have := MO13364.lower_bound (V := Fin (2 * p)) (I := Fin p) (P := P) (Q := Q) (R := R) hv π σ
    simpa [MO13364.gcost, cost] using this
  · intro p hp
    exact MO13364.transport (MO13364.good_all p hp)
