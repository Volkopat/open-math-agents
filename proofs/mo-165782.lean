import OMAStatements.S_mo_165782
import Mathlib


open scoped BigOperators
open OMA.S_mo_165782

theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L fP dP fL dL line h3 H
  change (∀ l : L, ((line l ∩ H).card = 1 ∨ line l ⊆ H)) ↔
    ∀ l : L, (Finset.sum (line l) (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = 0
  have key : ∀ l : L, ((line l ∩ H).card = 1 ∨ line l ⊆ H) ↔
      (Finset.sum (line l) (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = 0 := by
    intro l
    let s := line l
    let t := s.filter (fun v => v ∉ H)
    have hs : s.card = 3 := h3 l
    have hsum : (Finset.sum s (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = (t.card : ZMod 2) := by
      have hterm : ∀ v ∈ s, (if v ∈ H then (0 : ZMod 2) else 1) = (if v ∉ H then (1 : ZMod 2) else 0) := by
        intro v _
        by_cases hv : v ∈ H <;> simp [hv]
      calc
        Finset.sum s (fun v => if v ∈ H then (0 : ZMod 2) else 1)
            = Finset.sum s (fun v => if v ∉ H then (1 : ZMod 2) else 0) := Finset.sum_congr rfl hterm
        _ = Finset.sum (s.filter (fun v => v ∉ H)) (fun _ => (1 : ZMod 2)) := by
              rw [← Finset.sum_filter]
        _ = (t.card : ZMod 2) := by
              simp [t, Finset.sum_const, nsmul_eq_mul]
    have hcard : (s ∩ H).card + t.card = 3 := by
      have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun v => v ∈ H)
      have hfilter : s.filter (fun v => v ∈ H) = s ∩ H := by
        ext v
        simp [Finset.mem_inter]
      have hfilter2 : s.filter (fun v => ¬ v ∈ H) = t := by
        ext v
        simp [t]
      rw [hfilter, hfilter2, hs] at h
      exact h
    have hBle : t.card ≤ 3 := by
      have ht_sub : t ⊆ s := by
        intro v hv
        simp [t] at hv
        exact hv.1
      calc
        t.card ≤ s.card := Finset.card_le_card ht_sub
        _ = 3 := hs
    have hsub_iff : s ⊆ H ↔ t.card = 0 := by
      constructor
      · intro hsub
        have ht_empty : t = ∅ := by
          change s.filter (fun v => v ∉ H) = ∅
          rw [Finset.filter_eq_empty_iff]
          intro v hv h
          exact h (hsub hv)
        rw [ht_empty]
        simp
      · intro ht0 v hv
        by_contra hvH
        have hv_t : v ∈ t := by
          simp [t, hv, hvH]
        have : t.card > 0 := Finset.card_pos.mpr ⟨v, hv_t⟩
        omega
    have hZmod : ∀ n : ℕ, n ≤ 3 → ((n : ZMod 2) = 0 ↔ n = 0 ∨ n = 2) := by
      intro n hn
      interval_cases n <;> decide
    have hcond_iff : ((s ∩ H).card = 1 ∨ s ⊆ H) ↔ (t.card = 0 ∨ t.card = 2) := by
      rw [hsub_iff]
      have hA : (s ∩ H).card = 3 - t.card := by omega
      rw [hA]
      constructor
      · intro h
        rcases h with h1 | h0
        · right
          omega
        · left
          exact h0
      · intro h
        rcases h with h0 | h2
        · right
          exact h0
        · left
          omega
    have hsum_iff : (Finset.sum s (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = 0 ↔ (t.card = 0 ∨ t.card = 2) := by
      rw [hsum]
      exact hZmod t.card hBle
    show ((s ∩ H).card = 1 ∨ s ⊆ H) ↔ (Finset.sum s (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = 0
    exact hcond_iff.trans hsum_iff.symm
  constructor
  · intro hH l
    exact (key l).mp (hH l)
  · intro hsum l
    exact (key l).mpr (hsum l)
