import OMAStatements.S_oeis_a344611
import Mathlib

namespace OMA.P_oeis_a344611

open OMA.S_oeis_a344611

private lemma revAltSum_cons_cons (a b : ℕ) (t : List ℕ) (he_t : Even t.length) :
    revAltSum (a :: b :: t) = (b : ℤ) - (a : ℤ) + revAltSum t := by
  have h1 : revAltSum (a :: b :: t) =
      ∑ i : Fin (t.length + 1 + 1),
        (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - i.val) * ((a :: b :: t)[i.val]'(by simpa using i.isLt) : ℤ) := by
    unfold revAltSum; rfl
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  have h0 : (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - 0) = -1 := by
    rcases he_t with ⟨m, hm⟩; exact Odd.neg_one_pow ⟨m, by omega⟩
  have h2 : (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - 1) = 1 := by
    rcases he_t with ⟨m, hm⟩; exact Even.neg_one_pow ⟨m, by omega⟩
  rw [h0, h2]
  have htail : ∑ i : Fin t.length,
        (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - (i.val + 1 + 1)) * (t[i.val] : ℤ) =
      revAltSum t := by
    unfold revAltSum
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heq : t.length + 1 + 1 - 1 - (i.val + 1 + 1) = t.length - 1 - i.val := by omega
    rw [heq, List.get_eq_getElem]
  rw [htail]
  ring

private lemma revAltSum_le_zero_of_even_sorted :
    ∀ l : List ℕ, Even l.length → l.Pairwise (· ≥ ·) → revAltSum l ≤ 0 := by
  intro l
  induction l using List.twoStepInduction with
  | nil => intro _ _; simp [revAltSum]
  | singleton a => intro he _; simp at he
  | cons_cons a b t ih =>
    intro he hsort
    have he_t : Even t.length := by
      simp only [List.length_cons] at he; rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have hsort_t : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
    have hab : a ≥ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hih := ih he_t hsort_t
    rw [revAltSum_cons_cons a b t he_t]
    omega

/-- If an even-length sorted list `a :: b :: t` has `revAltSum ≥ 0`, then `a = b`! -/
private lemma head_eq_second_of_even_nonneg (a b : ℕ) (t : List ℕ)
    (he : Even (a :: b :: t).length) (hsort : (a :: b :: t).Pairwise (· ≥ ·))
    (hge0 : 0 ≤ revAltSum (a :: b :: t)) :
    a = b := by
  have he_t : Even t.length := by
    simp only [List.length_cons] at he; rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hsort_t : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
  have hab : a ≥ b := (List.pairwise_cons.mp hsort).1 b (by simp)
  have ht_le : revAltSum t ≤ 0 := revAltSum_le_zero_of_even_sorted t he_t hsort_t
  rw [revAltSum_cons_cons a b t he_t] at hge0
  omega

private def incHead : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

private lemma sort_incHead_eq (l : List ℕ) (hsort : l.Pairwise (· ≥ ·)) :
    (Multiset.ofList (incHead l)).sort (· ≥ ·) = incHead l := by
  cases l with
  | nil => simp [incHead]
  | cons a t =>
    have hsort' : ((a + 1) :: t).Pairwise (· ≥ ·) := by
      rw [List.pairwise_cons] at hsort ⊢
      exact ⟨fun x hx => by have := hsort.1 x hx; omega, hsort.2⟩
    have hperm : ((Multiset.ofList ((a + 1) :: t)).sort (· ≥ ·)).Perm ((a + 1) :: t) :=
      Multiset.coe_eq_coe.mp ((Multiset.ofList ((a + 1) :: t)).sort_eq (· ≥ ·))
    have hsorted_lhs : ((Multiset.ofList ((a + 1) :: t)).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Multiset.pairwise_sort _ _
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted_lhs hsort'

private lemma sort_append_one_eq (l : List ℕ) (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    (Multiset.ofList (l ++ [1])).sort (· ≥ ·) = l ++ [1] := by
  have hsort' : (l ++ [1]).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hsort, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact hpos x hx
  have hperm : ((Multiset.ofList (l ++ [1])).sort (· ≥ ·)).Perm (l ++ [1]) :=
    Multiset.coe_eq_coe.mp ((Multiset.ofList (l ++ [1])).sort_eq (· ≥ ·))
  have hsorted_lhs : ((Multiset.ofList (l ++ [1])).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted_lhs hsort'

/-- Injection from `{p : Partition (2n) | revAltSum p ≥ 0}` to `{q : Partition (2n+1) | Odd q.card}`:
- If `Odd p.card`, increment the largest part by `1`.
- If `Even p.card`, append a part `1` at the end. -/
private noncomputable def mapPart (n : ℕ)
    (p : { p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·)) }) :
    { q : Nat.Partition (2 * n + 1) // Odd q.parts.card } :=
  open Classical in
  if hodd : Odd p.val.parts.card then
    ⟨{ parts := Multiset.ofList (incHead (p.val.parts.sort (· ≥ ·)))
       parts_pos := by
         set l := p.val.parts.sort (· ≥ ·)
         have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
         have hl_len : l.length = p.val.parts.card := by rw [← hl_perm, Multiset.coe_card]
         have hne : l ≠ [] := by
           intro h; rw [h] at hl_len; simp at hl_len; rw [← hl_len] at hodd; simp at hodd
         intro x hx
         cases hle : l with
         | nil => exact absurd hle hne
         | cons a t =>
           rw [hle] at hx
           simp only [incHead, Multiset.mem_coe, List.mem_cons] at hx
           rcases hx with rfl | hxt
           · omega
           · have hmem : x ∈ p.val.parts := by
               rw [← hl_perm, hle]; exact Multiset.mem_coe.mpr (List.mem_cons_of_mem a hxt)
             exact p.val.parts_pos hmem
       parts_sum := by
         set l := p.val.parts.sort (· ≥ ·)
         have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
         have hl_len : l.length = p.val.parts.card := by rw [← hl_perm, Multiset.coe_card]
         have hne : l ≠ [] := by
           intro h; rw [h] at hl_len; simp at hl_len; rw [← hl_len] at hodd; simp at hodd
         have hl_sum : l.sum = 2 * n := by
           have := p.val.parts_sum; rw [← hl_perm, Multiset.sum_coe] at this; exact this
         cases hle : l with
         | nil => exact absurd hle hne
         | cons a t =>
           simp only [incHead, Multiset.sum_coe, List.sum_cons]
           rw [hle, List.sum_cons] at hl_sum; omega },
     by
       set l := p.val.parts.sort (· ≥ ·)
       have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
       have hl_len : l.length = p.val.parts.card := by
         have := congr_arg Multiset.card hl_perm
         rw [Multiset.coe_card] at this
         exact this
       have hinc_len : (incHead l).length = l.length := by cases l <;> simp [incHead]
       show Odd (Multiset.ofList (incHead l)).card
       rw [Multiset.coe_card, hinc_len, hl_len]
       exact hodd⟩
  else
    ⟨{ parts := Multiset.ofList (p.val.parts.sort (· ≥ ·) ++ [1])
       parts_pos := by
         set l := p.val.parts.sort (· ≥ ·)
         have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
         intro x hx
         simp only [Multiset.mem_coe, List.mem_append, List.mem_singleton] at hx
         rcases hx with hxl | rfl
         · exact p.val.parts_pos (by rw [← hl_perm]; exact Multiset.mem_coe.mpr hxl)
         · omega
       parts_sum := by
         set l := p.val.parts.sort (· ≥ ·)
         have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
         have hl_sum : l.sum = 2 * n := by
           have := p.val.parts_sum; rw [← hl_perm, Multiset.sum_coe] at this; exact this
         simp only [Multiset.sum_coe, List.sum_append, List.sum_singleton, hl_sum] },
     by
       set l := p.val.parts.sort (· ≥ ·)
       have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
       have hl_len : l.length = p.val.parts.card := by
         have := congr_arg Multiset.card hl_perm
         rw [Multiset.coe_card] at this
         exact this
       have hev : Even p.val.parts.card := Nat.not_odd_iff_even.mp hodd
       show Odd (Multiset.ofList (l ++ [1])).card
       rw [Multiset.coe_card, List.length_append, List.length_singleton, hl_len]
       rcases hev with ⟨m, hm⟩
       exact ⟨m, by omega⟩⟩

private lemma mapPart_sort_odd (n : ℕ)
    (p : { p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·)) })
    (hodd : Odd p.val.parts.card) :
    (mapPart n p).val.parts.sort (· ≥ ·) = incHead (p.val.parts.sort (· ≥ ·)) := by
  unfold mapPart
  rw [dif_pos hodd]
  exact sort_incHead_eq _ (Multiset.pairwise_sort p.val.parts (· ≥ ·))

private lemma mapPart_sort_even (n : ℕ)
    (p : { p : Nat.Partition (2 * n) // 0 ≤ revAltSum (p.parts.sort (· ≥ ·)) })
    (heven : ¬ Odd p.val.parts.card) :
    (mapPart n p).val.parts.sort (· ≥ ·) = p.val.parts.sort (· ≥ ·) ++ [1] := by
  unfold mapPart
  rw [dif_neg heven]
  refine sort_append_one_eq _ (Multiset.pairwise_sort p.val.parts (· ≥ ·)) (fun x hx => ?_)
  have hmem : x ∈ p.val.parts := by
    rw [← p.val.parts.sort_eq (· ≥ ·)]; exact Multiset.mem_coe.mpr hx
  have hne := p.val.parts_pos hmem
  omega

private lemma mapPart_injective (n : ℕ) : Function.Injective (mapPart n) := by
  intro p1 p2 heq
  have hsort_eq : (mapPart n p1).val.parts.sort (· ≥ ·) = (mapPart n p2).val.parts.sort (· ≥ ·) :=
    congr_arg (fun q => q.val.parts.sort (· ≥ ·)) heq
  let l1 := p1.val.parts.sort (· ≥ ·)
  let l2 := p2.val.parts.sort (· ≥ ·)
  have h1_perm : Multiset.ofList l1 = p1.val.parts := p1.val.parts.sort_eq (· ≥ ·)
  have h2_perm : Multiset.ofList l2 = p2.val.parts := p2.val.parts.sort_eq (· ≥ ·)
  have h1_sort : l1.Pairwise (· ≥ ·) := Multiset.pairwise_sort p1.val.parts (· ≥ ·)
  have h2_sort : l2.Pairwise (· ≥ ·) := Multiset.pairwise_sort p2.val.parts (· ≥ ·)
  have hl_eq : l1 = l2 := by
    by_cases ho1 : Odd p1.val.parts.card <;> by_cases ho2 : Odd p2.val.parts.card
    · rw [mapPart_sort_odd n p1 ho1, mapPart_sort_odd n p2 ho2] at hsort_eq
      change incHead l1 = incHead l2 at hsort_eq
      cases h1 : l1 <;> cases h2 : l2
      · rfl
      · rw [h1, h2] at hsort_eq; simp [incHead] at hsort_eq
      · rw [h1, h2] at hsort_eq; simp [incHead] at hsort_eq
      · rw [h1, h2] at hsort_eq
        simp only [incHead, List.cons.injEq] at hsort_eq
        exact congr_arg₂ List.cons (by omega) hsort_eq.2
    · -- Disjointness: `incHead l1 = l2 ++ [1]` is impossible!
      rw [mapPart_sort_odd n p1 ho1, mapPart_sort_even n p2 ho2] at hsort_eq
      change incHead l1 = l2 ++ [1] at hsort_eq
      have hlen1 : l1.length = p1.val.parts.card := by rw [← h1_perm, Multiset.coe_card]
      have hlen2 : l2.length = p2.val.parts.card := by rw [← h2_perm, Multiset.coe_card]
      have hev2 : Even l2.length := by rw [hlen2]; exact Nat.not_odd_iff_even.mp ho2
      exfalso
      cases h2 : l2 with
      | nil =>
        have hsum2 : l2.sum = 2 * n := by
          have := p2.val.parts_sum; rw [← h2_perm, Multiset.sum_coe] at this; exact this
        rw [h2] at hsum2
        have hn0 : n = 0 := by simp at hsum2; omega
        have hsum1 : l1.sum = 2 * n := by
          have := p1.val.parts_sum; rw [← h1_perm, Multiset.sum_coe] at this; exact this
        rw [hn0] at hsum1
        cases h1 : l1 with
        | nil => rw [h1] at hlen1; simp at hlen1; rw [← hlen1] at ho1; simp at ho1
        | cons a t =>
          have ha_mem : a ∈ p1.val.parts := by
            rw [← h1_perm, h1]; exact Multiset.mem_coe.mpr List.mem_cons_self
          have ha_pos := p1.val.parts_pos ha_mem
          rw [h1, List.sum_cons] at hsum1
          omega
      | cons c rest2 =>
        cases hrest2 : rest2 with
        | nil => rw [h2, hrest2] at hev2; simp at hev2
        | cons d t2 =>
          have hcd : c = d := by
            rw [h2, hrest2] at hev2 h2_sort
            have hge2 : 0 ≤ revAltSum (c :: d :: t2) := by
              have := p2.property; rw [← hrest2, ← h2]; exact this
            exact head_eq_second_of_even_nonneg c d t2 hev2 h2_sort hge2
          cases h1 : l1 with
          | nil => rw [h1, h2, hrest2] at hsort_eq; simp [incHead] at hsort_eq
          | cons a rest1 =>
            cases hrest1 : rest1 with
            | nil => rw [h1, hrest1, h2, hrest2] at hsort_eq; simp [incHead] at hsort_eq
            | cons b t1 =>
              have hab : a ≥ b := by
                rw [h1, hrest1] at h1_sort
                exact (List.pairwise_cons.mp h1_sort).1 b (by simp)
              rw [h1, hrest1, h2, hrest2] at hsort_eq
              simp only [incHead, List.cons_append, List.cons.injEq] at hsort_eq
              omega
    · -- Symmetric disjointness: `l1 ++ [1] = incHead l2` is impossible!
      rw [mapPart_sort_even n p1 ho1, mapPart_sort_odd n p2 ho2] at hsort_eq
      change l1 ++ [1] = incHead l2 at hsort_eq
      have hlen1 : l1.length = p1.val.parts.card := by rw [← h1_perm, Multiset.coe_card]
      have hlen2 : l2.length = p2.val.parts.card := by rw [← h2_perm, Multiset.coe_card]
      have hev1 : Even l1.length := by rw [hlen1]; exact Nat.not_odd_iff_even.mp ho1
      exfalso
      cases h1 : l1 with
      | nil =>
        have hsum1 : l1.sum = 2 * n := by
          have := p1.val.parts_sum; rw [← h1_perm, Multiset.sum_coe] at this; exact this
        rw [h1] at hsum1
        have hn0 : n = 0 := by simp at hsum1; omega
        have hsum2 : l2.sum = 2 * n := by
          have := p2.val.parts_sum; rw [← h2_perm, Multiset.sum_coe] at this; exact this
        rw [hn0] at hsum2
        cases h2 : l2 with
        | nil => rw [h2] at hlen2; simp at hlen2; rw [← hlen2] at ho2; simp at ho2
        | cons a t =>
          have ha_mem : a ∈ p2.val.parts := by
            rw [← h2_perm, h2]; exact Multiset.mem_coe.mpr List.mem_cons_self
          have ha_pos := p2.val.parts_pos ha_mem
          rw [h2, List.sum_cons] at hsum2
          omega
      | cons c rest1 =>
        cases hrest1 : rest1 with
        | nil => rw [h1, hrest1] at hev1; simp at hev1
        | cons d t1 =>
          have hcd : c = d := by
            rw [h1, hrest1] at hev1 h1_sort
            have hge1 : 0 ≤ revAltSum (c :: d :: t1) := by
              have := p1.property; rw [← hrest1, ← h1]; exact this
            exact head_eq_second_of_even_nonneg c d t1 hev1 h1_sort hge1
          cases h2 : l2 with
          | nil => rw [h1, hrest1, h2] at hsort_eq; simp [incHead] at hsort_eq
          | cons a rest2 =>
            cases hrest2 : rest2 with
            | nil => rw [h1, hrest1, h2, hrest2] at hsort_eq; simp [incHead] at hsort_eq
            | cons b t2 =>
              have hab : a ≥ b := by
                rw [h2, hrest2] at h2_sort
                exact (List.pairwise_cons.mp h2_sort).1 b (by simp)
              rw [h1, hrest1, h2, hrest2] at hsort_eq
              simp only [incHead, List.cons_append, List.cons.injEq] at hsort_eq
              omega
    · rw [mapPart_sort_even n p1 ho1, mapPart_sort_even n p2 ho2] at hsort_eq
      exact List.append_cancel_right hsort_eq
  have hp_eq : p1.val.parts = p2.val.parts := by
    rw [← p1.val.parts.sort_eq (· ≥ ·), ← p2.val.parts.sort_eq (· ≥ ·)]
    exact congr_arg Multiset.ofList hl_eq
  exact Subtype.ext (Nat.Partition.ext hp_eq)

lemma solve_a344611 : ∀ n : ℕ, a344611 n ≤ a160786 n := by
  intro n
  unfold a344611 a160786
  exact Nat.card_le_card_of_injective (mapPart n) (mapPart_injective n)

end OMA.P_oeis_a344611

theorem OMA.solution : type_of% @OMA.S_oeis_a344611.main :=
  OMA.P_oeis_a344611.solve_a344611
