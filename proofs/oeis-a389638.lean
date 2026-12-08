import OMAStatements.S_oeis_a389638
import Mathlib

open OMA.S_oeis_a389638

def P19 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19]

abbrev GoodF (k : Nat) : Prop :=
  ∃ p ∈ P19, ∃ q ∈ P19, ∃ r ∈ P19, ∃ s ∈ P19,
    2 * k = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

lemma sq_le_396_le_19 {p : Nat} (h : p ^ 2 ≤ 396) : p ≤ 19 := by
  by_contra hnot
  have hp20 : 20 ≤ p := by omega
  have h400 : 400 ≤ p ^ 2 := by
    have h' : 20 * 20 ≤ p * p := Nat.mul_le_mul hp20 hp20
    norm_num at h'
    simpa [pow_two] using h'
  omega

lemma prime_mem_P19 {p : Nat} (hp : p.Prime) (hp19 : p ≤ 19) : p ∈ P19 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> norm_num [P19] at *

lemma mem_P19_prime {p : Nat} (hp : p ∈ P19) : p.Prime := by
  simp only [P19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma Good_iff_GoodF {k : Nat} (hk : k ≤ 198) : Good k ↔ GoodF k := by
  constructor
  · rintro ⟨p, q, r, s, hp, hq, hr, hs, heq⟩
    have h2k : 2 * k ≤ 396 := by omega
    have hp_le : p ^ 2 ≤ 2 * k := by
      rw [heq]
      omega
    have hp19 : p ≤ 19 := sq_le_396_le_19 (le_trans hp_le h2k)
    have hq_le : q ^ 2 ≤ 2 * k := by
      rw [heq]
      omega
    have hq19 : q ≤ 19 := sq_le_396_le_19 (le_trans hq_le h2k)
    have hr_le : r ^ 2 ≤ 2 * k := by
      rw [heq]
      omega
    have hr19 : r ≤ 19 := sq_le_396_le_19 (le_trans hr_le h2k)
    have hs_le : s ^ 2 ≤ 2 * k := by
      rw [heq]
      omega
    have hs19 : s ≤ 19 := sq_le_396_le_19 (le_trans hs_le h2k)
    exact ⟨p, prime_mem_P19 hp hp19, q, prime_mem_P19 hq hq19,
           r, prime_mem_P19 hr hr19, s, prime_mem_P19 hs hs19, heq⟩
  · rintro ⟨p, hp, q, hq, r, hr, s, hs, heq⟩
    exact ⟨p, q, r, s,
      mem_P19_prime hp, mem_P19_prime hq, mem_P19_prime hr, mem_P19_prime hs, heq⟩

def SQ19 : List Nat := [4, 9, 25, 49, 121, 169, 289, 361]

abbrev GoodG (k : Nat) : Prop :=
  ∃ p ∈ P19, ∃ q ∈ P19, ∃ r ∈ P19, p ^ 2 + q ^ 2 + r ^ 2 ≤ 2 * k ∧
    (2 * k - (p ^ 2 + q ^ 2 + r ^ 2)) ∈ SQ19

lemma GoodF_iff_GoodG (k : Nat) : GoodF k ↔ GoodG k := by
  constructor
  · rintro ⟨p, hp, q, hq, r, hr, s, hs, heq⟩
    refine ⟨p, hp, q, hq, r, hr, by omega, ?_⟩
    have : 2 * k - (p ^ 2 + q ^ 2 + r ^ 2) = s ^ 2 := by omega
    rw [this]
    simp only [P19, List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [SQ19, List.mem_cons, List.not_mem_nil, or_false]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro ⟨p, hp, q, hq, r, hr, hle, hs⟩
    simp only [SQ19, List.mem_cons, List.not_mem_nil, or_false] at hs
    have key : ∃ s ∈ P19, 2 * k - (p ^ 2 + q ^ 2 + r ^ 2) = s ^ 2 := by
      rcases hs with h | h | h | h | h | h | h | h
      · exact ⟨2, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨3, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨5, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨7, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨11, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨13, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨17, by simp [P19], by rw [h]; norm_num⟩
      · exact ⟨19, by simp [P19], by rw [h]; norm_num⟩
    obtain ⟨s, hs', hse⟩ := key
    exact ⟨p, hp, q, hq, r, hr, s, hs', by omega⟩

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k hk
  have hk198 : k ≤ 198 := (Finset.mem_Icc.mp hk).2
  have hgood := Good_iff_GoodF hk198
  have hcheck : ∀ k ∈ Finset.Icc 1 198, (GoodG k ↔ k ∈ terms) := by
    decide +kernel
  exact (hgood.trans (GoodF_iff_GoodG k)).trans (hcheck k hk)
