import OMAStatements.S_oeis_a344743
import Mathlib

namespace OMA.P_oeis_a344743

open OMA.S_oeis_a344743

private lemma revAltSum_cons_cons (a b : ℕ) (t : List ℕ) (he_t : Even t.length) :
    revAltSum (a :: b :: t) = (b : ℤ) - (a : ℤ) + revAltSum t := by
  have h1 : revAltSum (a :: b :: t) =
      ∑ i : Fin (t.length + 1 + 1),
        (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - i.val) * ((a :: b :: t)[i.val]'(by simpa using i.isLt) : ℤ) := by
    unfold revAltSum
    rfl
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  have h0 : (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - 0) = -1 := by
    rcases he_t with ⟨m, hm⟩
    exact Odd.neg_one_pow ⟨m, by omega⟩
  have h2 : (-1 : ℤ) ^ (t.length + 1 + 1 - 1 - 1) = 1 := by
    rcases he_t with ⟨m, hm⟩
    exact Even.neg_one_pow ⟨m, by omega⟩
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
  | nil =>
    intro _ _
    simp [revAltSum]
  | singleton a =>
    intro he _
    simp at he
  | cons_cons a b t ih =>
    intro he hsort
    have he_t : Even t.length := by
      simp only [List.length_cons] at he
      rcases he with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    have hsort_t : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
    have hab : a ≥ b := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hih := ih he_t hsort_t
    rw [revAltSum_cons_cons a b t he_t]
    omega

private lemma revAltSum_neg_of_gt (a b : ℕ) (t : List ℕ)
    (he : Even (a :: b :: t).length) (hsort : (a :: b :: t).Pairwise (· ≥ ·)) (hgt : b < a) :
    revAltSum (a :: b :: t) < 0 := by
  have he_t : Even t.length := by
    simp only [List.length_cons] at he
    rcases he with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hsort_t : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
  have ht_le : revAltSum t ≤ 0 := revAltSum_le_zero_of_even_sorted t he_t hsort_t
  rw [revAltSum_cons_cons a b t he_t]
  omega

/-- Increment the head (largest element) of a nonempty descending list `l` by `1`. -/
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

private lemma oo_len_even_and_ge2 (n : ℕ) (p : Nat.Partition n)
    (hodd : Odd (p.parts.filter (fun x => x % 2 = 1)).card)
    (heven : Odd (p.parts.filter (fun x => x % 2 = 0)).card) :
    Even (p.parts.sort (· ≥ ·)).length ∧ 2 ≤ (p.parts.sort (· ≥ ·)).length := by
  have hl_perm : (Multiset.ofList (p.parts.sort (· ≥ ·))) = p.parts :=
    p.parts.sort_eq (· ≥ ·)
  have hcard_split : p.parts.card =
      (p.parts.filter (fun x => x % 2 = 1)).card +
      (p.parts.filter (fun x => x % 2 = 0)).card := by
    have h := Multiset.filter_add_not (fun x : ℕ => x % 2 = 1) p.parts
    have hnot : p.parts.filter (fun x => ¬ x % 2 = 1) =
        p.parts.filter (fun x => x % 2 = 0) := by
      refine Multiset.filter_congr (fun x _ => ?_); omega
    rw [hnot] at h
    have hc := congr_arg Multiset.card h
    simpa [Multiset.card_add] using hc.symm
  have hl_len : (p.parts.sort (· ≥ ·)).length = p.parts.card := by
    have := congr_arg Multiset.card hl_perm
    rw [Multiset.coe_card] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [hl_len, hcard_split]
    exact hodd.add_odd heven
  · have h1 : 1 ≤ (p.parts.filter (fun x => x % 2 = 1)).card := by
      rcases hodd with ⟨m, hm⟩; omega
    have h2 : 1 ≤ (p.parts.filter (fun x => x % 2 = 0)).card := by
      rcases heven with ⟨m, hm⟩; omega
    omega

/-- Given a partition `p` of `2k + 1` of type `OO`, construct the partition `Φ(p)` of `2(k + 1)`
by adding `1` to the largest part of `p`. -/
private def addOneToMax (k : ℕ)
    (p : { p : Nat.Partition (2 * k + 1) //
      Odd (p.parts.filter (fun x => x % 2 = 1)).card ∧
      Odd (p.parts.filter (fun x => x % 2 = 0)).card }) :
    { q : Nat.Partition (2 * (k + 1)) // revAltSum (q.parts.sort (· ≥ ·)) < 0 } :=
  ⟨{ parts := Multiset.ofList (incHead (p.val.parts.sort (· ≥ ·)))
     parts_pos := by
       set l := p.val.parts.sort (· ≥ ·)
       have hl_perm : Multiset.ofList l = p.val.parts := p.val.parts.sort_eq (· ≥ ·)
       have hlen_ge2 : 2 ≤ l.length := (oo_len_even_and_ge2 _ p.val p.property.1 p.property.2).2
       intro x hx
       cases hle : l with
       | nil =>
         rw [hle] at hlen_ge2
         simp at hlen_ge2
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
       have hlen_ge2 : 2 ≤ l.length := (oo_len_even_and_ge2 _ p.val p.property.1 p.property.2).2
       have hl_sum : l.sum = 2 * k + 1 := by
         have := p.val.parts_sum
         rw [← hl_perm, Multiset.sum_coe] at this
         exact this
       cases hle : l with
       | nil =>
         rw [hle] at hlen_ge2
         simp at hlen_ge2
       | cons a t =>
         simp only [incHead, Multiset.sum_coe, List.sum_cons]
         rw [hle, List.sum_cons] at hl_sum
         omega },
   by
     set l := p.val.parts.sort (· ≥ ·)
     have hl_sort : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.val.parts (· ≥ ·)
     have hlen := oo_len_even_and_ge2 _ p.val p.property.1 p.property.2
     have heven_len : Even l.length := hlen.1
     have hlen_ge2 : 2 ≤ l.length := hlen.2
     rw [sort_incHead_eq l hl_sort]
     cases hle : l with
     | nil => simp [hle] at hlen_ge2
     | cons a t =>
       cases ht : t with
       | nil => simp [hle, ht] at hlen_ge2
       | cons b t' =>
         simp only [incHead]
         have hsort_ab : ((a + 1) :: b :: t').Pairwise (· ≥ ·) := by
           rw [hle, ht] at hl_sort
           rw [List.pairwise_cons] at hl_sort ⊢
           exact ⟨fun x hx => by have := hl_sort.1 x hx; omega, hl_sort.2⟩
         have hab : a ≥ b := by
           rw [hle, ht] at hl_sort
           exact (List.pairwise_cons.mp hl_sort).1 b (by simp)
         have he_ab : Even ((a + 1) :: b :: t').length := by
           rw [hle, ht] at heven_len
           simpa using heven_len
         exact revAltSum_neg_of_gt (a + 1) b t' he_ab hsort_ab (by omega)⟩

private lemma addOneToMax_injective (k : ℕ) :
    Function.Injective (addOneToMax k) := by
  intro p1 p2 heq
  have hparts : (addOneToMax k p1).val.parts = (addOneToMax k p2).val.parts :=
    congr_arg (fun q => q.val.parts) heq
  let l1 := p1.val.parts.sort (· ≥ ·)
  let l2 := p2.val.parts.sort (· ≥ ·)
  have h1_sort : l1.Pairwise (· ≥ ·) := Multiset.pairwise_sort p1.val.parts (· ≥ ·)
  have h2_sort : l2.Pairwise (· ≥ ·) := Multiset.pairwise_sort p2.val.parts (· ≥ ·)
  have hsort_eq : (Multiset.ofList (incHead l1)).sort (· ≥ ·) =
      (Multiset.ofList (incHead l2)).sort (· ≥ ·) := by
    have hm : Multiset.ofList (incHead l1) = Multiset.ofList (incHead l2) := by
      simpa only [addOneToMax, l1, l2] using hparts
    rw [hm]
  rw [sort_incHead_eq l1 h1_sort, sort_incHead_eq l2 h2_sort] at hsort_eq
  have hl_eq : l1 = l2 := by
    cases h1 : l1 <;> cases h2 : l2
    · rfl
    · rw [h1, h2] at hsort_eq; simp [incHead] at hsort_eq
    · rw [h1, h2] at hsort_eq; simp [incHead] at hsort_eq
    · rw [h1, h2] at hsort_eq
      simp only [incHead, List.cons.injEq] at hsort_eq
      exact congr_arg₂ List.cons (by omega) hsort_eq.2
  have hp_eq : p1.val.parts = p2.val.parts := by
    rw [← p1.val.parts.sort_eq (· ≥ ·), ← p2.val.parts.sort_eq (· ≥ ·)]
    exact congr_arg Multiset.ofList hl_eq
  exact Subtype.ext (Nat.Partition.ext hp_eq)

lemma solve_a344743 : ∀ k : ℕ, a236914 k ≤ a344743 (k + 1) := by
  intro k
  unfold a236914 a344743
  exact Nat.card_le_card_of_injective (addOneToMax k) (addOneToMax_injective k)

end OMA.P_oeis_a344743

theorem OMA.solution : type_of% @OMA.S_oeis_a344743.main :=
  OMA.P_oeis_a344743.solve_a344743
