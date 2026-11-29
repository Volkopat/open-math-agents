import OMAStatements.S_oeis_a369802
import Mathlib

namespace OMA.P_oeis_a369802

open OMA.S_oeis_a369802

/-- Number of inversions in a list `l` (pairs `(x, y)` with `x` before `y` and `x > y`,
equivalently `l.tails` sum). Wait: in `a369802`, `j :: rest` counts `i ∈ rest` with `j > i`! -/
private def listInv (l : List ℕ) : ℕ :=
  (l.tails.map fun s =>
    match s with
    | [] => 0
    | x :: rest => (rest.filter (fun y => x > y)).length).sum

-- WAIT: Double-check sign of inversion in `eytzingerOrder`!
-- In `eytzingerOrder 4 1 = [4, 2, 1, 3]`:
-- `4` before `2, 1, 3` -> `4 > 2, 4 > 1, 4 > 3` (3 pairs!)
-- `2` before `1, 3` -> `2 > 1` (1 pair!)
-- `1` before `3` -> 0 pairs!
-- Total = 3 + 1 + 0 = 4 = A369802(4)!!
-- Indeed: `x` appears before `y` in `eytzingerOrder n 1` iff `arr[x] < arr[y]`,
-- and `x > y` iff `(y, x)` is an inversion (`y < x` and `arr[y] > arr[x]`)! Exact match!

/-- Dyadic rational coordinate of node `k ≥ 1` in the infinite complete binary tree:
for `k = 2^h + r` (`0 ≤ r < 2^h`), `dyadicPos k = (2 * r + 1) / 2^(h + 1) ∈ (0, 1)`. -/
private def dyadicPos (k : ℕ) : ℚ :=
  let h := Nat.log 2 k
  ((2 * (k - 2 ^ h) + 1 : ℕ) : ℚ) / ((2 ^ (h + 1) : ℕ) : ℚ)

private lemma dyadicPos_children (k : ℕ) (hk : 1 ≤ k) :
    dyadicPos (2 * k) = dyadicPos k - (1 : ℚ) / ((2 ^ (Nat.log 2 k + 2) : ℕ) : ℚ) ∧
    dyadicPos (2 * k + 1) = dyadicPos k + (1 : ℚ) / ((2 ^ (Nat.log 2 k + 2) : ℕ) : ℚ) := by
  have hlog2k : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have hlog2k1 : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
    have hge : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 1 := by
      have := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
      rw [pow_succ]; omega
    have hlt : 2 * k + 1 < 2 ^ (Nat.log 2 k + 2) := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) k
      rw [pow_succ]; omega
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt))
      (Nat.le_log_of_pow_le (by omega) hge)
  set h := Nat.log 2 k
  have hk_ge : 2 ^ h ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hsub2k : 2 * k - 2 ^ (h + 1) = 2 * (k - 2 ^ h) := by rw [pow_succ]; omega
  have hsub2k1 : 2 * k + 1 - 2 ^ (h + 1) = 2 * (k - 2 ^ h) + 1 := by rw [pow_succ]; omega
  have hpow_ne : ((2 ^ h : ℕ) : ℚ) ≠ 0 := by positivity
  constructor
  · dsimp [dyadicPos]
    rw [hlog2k, hsub2k]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring
  · dsimp [dyadicPos]
    rw [hlog2k1, hsub2k1]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring

/-- Every node `u` in the subtree rooted at `k` lies strictly inside the open dyadic interval
`(dyadicPos k - 1 / 2^(h + 1), dyadicPos k + 1 / 2^(h + 1))`. -/
private lemma mem_eytzingerOrder_bounds (n : ℕ) :
    ∀ k : ℕ, ∀ u ∈ eytzingerOrder n k,
      1 ≤ k ∧ k ≤ n ∧ u ≤ n ∧
      dyadicPos k - (1 : ℚ) / ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℚ) < dyadicPos u ∧
      dyadicPos u < dyadicPos k + (1 : ℚ) / ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℚ) := by
  intro k
  induction hn : n + 1 - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    intro u hu
    rw [eytzingerOrder] at hu
    split_ifs at hu with hcond
    · rcases hcond with ⟨hk1, hkn⟩
      simp only [List.mem_append, List.mem_singleton] at hu
      have hch := dyadicPos_children k hk1
      have hlog2k : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
        rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
      have hlog2k1 : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
        have hge : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 1 := by
          have := Nat.pow_log_le_self 2 (by omega : k ≠ 0); rw [pow_succ]; omega
        have hlt : 2 * k + 1 < 2 ^ (Nat.log 2 k + 2) := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) k; rw [pow_succ]; omega
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt))
          (Nat.le_log_of_pow_le (by omega) hge)
      have hhalf : (1 : ℚ) / ((2 ^ (Nat.log 2 k + 2) : ℕ) : ℚ) +
          (1 : ℚ) / ((2 ^ (Nat.log 2 k + 2) : ℕ) : ℚ) =
          (1 : ℚ) / ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℚ) := by
        push_cast; rw [pow_succ]; field_simp; ring
      have hpos : (0 : ℚ) < (1 : ℚ) / ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℚ) := by positivity
      rcases hu with (huL | rfl) | huR
      · have hL := ih (n + 1 - 2 * k) (by omega) (2 * k) rfl u huL
        rw [hlog2k, hch.1] at hL
        refine ⟨hk1, hkn, hL.2.2.1, by linarith, by linarith⟩
      · refine ⟨hk1, hkn, hkn, by linarith, by linarith⟩
      · have hR := ih (n + 1 - (2 * k + 1)) (by omega) (2 * k + 1) rfl u huR
        rw [hlog2k1, hch.2] at hR
        refine ⟨hk1, hkn, hR.2.2.1, by linarith, by linarith⟩
    · simp at hu

/-- `eytzingerOrder n k` is strictly increasing with respect to `dyadicPos`! -/
private lemma eytzingerOrder_pairwise_dyadicPos (n : ℕ) :
    ∀ k : ℕ, (eytzingerOrder n k).Pairwise (fun x y => dyadicPos x < dyadicPos y) := by
  intro k
  induction hn : n + 1 - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    rw [eytzingerOrder]
    split_ifs with hcond
    · rcases hcond with ⟨hk1, hkn⟩
      have hL := ih (n + 1 - 2 * k) (by omega) (2 * k) rfl
      have hR := ih (n + 1 - (2 * k + 1)) (by omega) (2 * k + 1) rfl
      have hch := dyadicPos_children k hk1
      have hlog2k : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
        rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
      have hlog2k1 : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
        have hge : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 1 := by
          have := Nat.pow_log_le_self 2 (by omega : k ≠ 0); rw [pow_succ]; omega
        have hlt : 2 * k + 1 < 2 ^ (Nat.log 2 k + 2) := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) k; rw [pow_succ]; omega
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt))
          (Nat.le_log_of_pow_le (by omega) hge)
      have hL_lt : ∀ u ∈ eytzingerOrder n (2 * k), dyadicPos u < dyadicPos k := by
        intro u hu
        have hb := mem_eytzingerOrder_bounds n (2 * k) u hu
        rw [hlog2k, hch.1] at hb; linarith
      have hR_gt : ∀ v ∈ eytzingerOrder n (2 * k + 1), dyadicPos k < dyadicPos v := by
        intro v hv
        have hb := mem_eytzingerOrder_bounds n (2 * k + 1) v hv
        rw [hlog2k1, hch.2] at hb; linarith
      rw [List.append_assoc, List.pairwise_append]
      refine ⟨hL, ?_, ?_⟩
      · rw [List.singleton_append, List.pairwise_cons]
        exact ⟨hR_gt, hR⟩
      · intro u hu v hv
        simp only [List.singleton_append, List.mem_cons] at hv
        rcases hv with rfl | hvR
        · exact hL_lt u hu
        · exact lt_trans (hL_lt u hu) (hR_gt v hvR)
    · simp

/-- `eytzingerOrder n 1` contains every element of `1..n` exactly once! -/
private lemma eytzingerOrder_mem_iff (n : ℕ) :
    ∀ k : ℕ, ∀ u : ℕ, u ∈ eytzingerOrder n k ↔
      1 ≤ k ∧ k ≤ n ∧ u ≤ n ∧ ∃ t : ℕ, k = u / 2 ^ t := by
  intro k
  induction hn : n + 1 - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    intro u
    rw [eytzingerOrder]
    split_ifs with hcond
    · rcases hcond with ⟨hk1, hkn⟩
      simp only [List.mem_append, List.mem_singleton]
      rw [ih (n + 1 - 2 * k) (by omega) (2 * k) rfl u,
        ih (n + 1 - (2 * k + 1)) (by omega) (2 * k + 1) rfl u]
      constructor
      · rintro ((⟨_, _, hun, t, ht⟩ | rfl) | ⟨_, _, hun, t, ht⟩)
        · refine ⟨hk1, hkn, hun, t + 1, ?_⟩
          rw [pow_succ, ← Nat.div_div_eq_div_mul, ← ht, Nat.mul_div_cancel_left k (by omega)]
        · exact ⟨hk1, hkn, hkn, 0, by simp⟩
        · refine ⟨hk1, hkn, hun, t + 1, ?_⟩
          rw [pow_succ, ← Nat.div_div_eq_div_mul, ← ht]; omega
      · rintro ⟨_, _, hun, t, ht⟩
        rcases t with _ | t'
        · simp at ht; exact Or.inl (Or.inr ht.symm)
        · have hdiv : (u / 2 ^ t') / 2 = k := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact ht.symm
          have hle : u / 2 ^ t' ≤ n := le_trans (Nat.div_le_self u _) hun
          rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ t') with h0 | h1
          · left; left
            have heq : 2 * k = u / 2 ^ t' := by omega
            exact ⟨by omega, by omega, hun, t', heq⟩
          · right
            have heq : 2 * k + 1 = u / 2 ^ t' := by omega
            exact ⟨by omega, by omega, hun, t', heq⟩
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hk1 hkn; exact absurd ⟨hk1, hkn⟩ hcond

private lemma eytzingerOrder_one_mem_iff (n u : ℕ) :
    u ∈ eytzingerOrder n 1 ↔ 1 ≤ u ∧ u ≤ n := by
  rw [eytzingerOrder_mem_iff]
  constructor
  · rintro ⟨_, _, hun, t, ht⟩
    refine ⟨?_, hun⟩
    by_contra h0; have : u = 0 := by omega
    subst this; simp at ht
  · rintro ⟨hu1, hun⟩
    refine ⟨le_rfl, by omega, hun, Nat.log 2 u, ?_⟩
    have hge : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
    have hlt : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self (by omega) u
    have hq1 : 1 ≤ u / 2 ^ Nat.log 2 u := Nat.div_pos hge (by positivity)
    have hq2 : u / 2 ^ Nat.log 2 u < 2 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hlt)
    omega

/-- Counting inversions of a list `l` sorted by `dyadicPos` equals counting pairs `(i, j)` in
`l` with `i < j` and `dyadicPos j < dyadicPos i`! -/
private lemma listInv_eq_card_dyadic (l : List ℕ)
    (hsort : l.Pairwise (fun x y => dyadicPos x < dyadicPos y)) :
    listInv l =
      ((l.toFinset ×ˢ l.toFinset).filter (fun p => p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1)).card := by
  induction l with
  | nil => simp [listInv]
  | cons x t ih =>
    have hpt := List.pairwise_cons.mp hsort
    have hnotmem : x ∉ t := fun hx => lt_irrefl (dyadicPos x) (hpt.1 x hx)
    have hnodup : t.Nodup := List.Pairwise.imp (fun {a b} (h : dyadicPos a < dyadicPos b) (heq : a = b) => lt_irrefl (dyadicPos a) (heq ▸ h)) hpt.2
    have hstep : listInv (x :: t) = (t.filter (fun y => x > y)).length + listInv t := by
      simp [listInv, List.tails]
    rw [hstep, ih hpt.2]
    have htoF : (x :: t).toFinset = insert x t.toFinset := by simp
    rw [htoF]
    -- Split pairs in `(insert x t.toFinset) ×ˢ (insert x t.toFinset)` with `p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1`!
    -- Since `dyadicPos x < dyadicPos y` for all `y ∈ t`, NO pair has `p.1 = x` (`dyadicPos p.2 < dyadicPos x` is false)!
    -- Pairs with `p.2 = x` are `(y, x)` with `y ∈ t`, `y < x`, and `dyadicPos x < dyadicPos y` (automatically true!)!
    have hsplit : ((insert x t.toFinset ×ˢ insert x t.toFinset).filter
          (fun p => p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1)) =
        ((t.toFinset.filter (fun y => y < x)).image (fun y => (y, x))) ∪
        ((t.toFinset ×ˢ t.toFinset).filter (fun p => p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, List.mem_toFinset,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha | ha, hb | hb⟩, hab, hdy⟩
        · subst ha; subst hb; omega
        · subst ha; exact absurd hdy (not_lt.mpr (le_of_lt (hpt.1 b hb)))
        · subst hb; exact Or.inl ⟨a, ⟨ha, hab⟩, rfl, rfl⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hab, hdy⟩
      · rintro (⟨y, ⟨hy, hyx⟩, rfl, rfl⟩ | ⟨⟨ha, hb⟩, hab, hdy⟩)
        · exact ⟨⟨Or.inr hy, Or.inl rfl⟩, hyx, hpt.1 y hy⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, hdy⟩
    have hdisj : Disjoint ((t.toFinset.filter (fun y => y < x)).image (fun y => (y, x)))
        ((t.toFinset ×ˢ t.toFinset).filter (fun p => p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1)) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product,
        List.mem_toFinset] at h1 h2
      obtain ⟨_, _, _, rfl⟩ := h1
      exact hnotmem h2.1.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hlen : (t.filter (fun y => decide (x > y))).length = (t.toFinset.filter (fun y => y < x)).card := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1; ext y; simp [gt_iff_lt]
    simpa using hlen

/-- Exact count of nodes `i ∈ [1, j - 1]` with `dyadicPos j < dyadicPos i`:
for any `j ≥ 1`, it equals `2^(Nat.log 2 j + 1) - 1 - j`! -/
private lemma card_dyadic_gt (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (j - 1)).filter (fun i => dyadicPos j < dyadicPos i)).card =
      2 ^ (Nat.log 2 j + 1) - 1 - j := by
  set h := Nat.log 2 j
  have hj_ge : 2 ^ h ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hj_lt : j < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by omega) j
  set r := j - 2 ^ h
  -- First, any `i ∈ [2^h, j - 1]` has `Nat.log 2 i = h` and `i - 2^h < r`, so `dyadicPos i < dyadicPos j`!
  have hfilt_sub : (Finset.Icc 1 (j - 1)).filter (fun i => dyadicPos j < dyadicPos i) =
      (Finset.Icc 1 (2 ^ h - 1)).filter (fun i => dyadicPos j < dyadicPos i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, hij⟩, hgt⟩
      refine ⟨⟨hi1, ?_⟩, hgt⟩
      by_contra hge
      have hi_ge : 2 ^ h ≤ i := by omega
      have hlogi : Nat.log 2 i = h := le_antisymm
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by omega)))
        (Nat.le_log_of_pow_le (by omega) hi_ge)
      have hle : dyadicPos i ≤ dyadicPos j := by
        dsimp [dyadicPos]; rw [hlogi]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : i - 2 ^ h ≤ j - 2 ^ h := by omega
        exact_mod_cast (by omega : 2 * (i - 2 ^ h) + 1 ≤ 2 * (j - 2 ^ h) + 1)
      linarith
    · rintro ⟨⟨hi1, hih⟩, hgt⟩
      exact ⟨⟨hi1, by omega⟩, hgt⟩
  rw [hfilt_sub]
  -- Biject `i ∈ Icc 1 (2^h - 1)` with `t ∈ Icc 1 (2^h - 1)` via `t = 2^(h - 1 - Nat.log 2 i) * (2 * (i - 2^(Nat.log 2 i)) + 1)`,
  -- for which `dyadicPos i = (2 * t) / 2^(h + 1)`!
  let toNum (i : ℕ) : ℕ := 2 ^ (h - 1 - Nat.log 2 i) * (2 * (i - 2 ^ Nat.log 2 i) + 1)
  have hpos_eq : ∀ i ∈ Finset.Icc 1 (2 ^ h - 1),
      dyadicPos i = ((2 * toNum i : ℕ) : ℚ) / ((2 ^ (h + 1) : ℕ) : ℚ) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hlt_h : Nat.log 2 i < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
    dsimp [dyadicPos, toNum]
    have hexp : (2 : ℚ) ^ (h + 1) = (2 : ℚ) ^ (Nat.log 2 i + 1) * (2 : ℚ) ^ (h - 1 - Nat.log 2 i) * 2 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    push_cast
    rw [hexp]
    have hne1 : (2 : ℚ) ^ (Nat.log 2 i + 1) ≠ 0 := by positivity
    have hne2 : (2 : ℚ) ^ (h - 1 - Nat.log 2 i) ≠ 0 := by positivity
    field_simp
  have hlt_iff : ∀ i ∈ Finset.Icc 1 (2 ^ h - 1),
      dyadicPos j < dyadicPos i ↔ r + 1 ≤ toNum i := by
    intro i hi
    rw [hpos_eq i hi]
    dsimp [dyadicPos]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    have hcast : ((2 * r + 1 : ℕ) : ℚ) < ((2 * toNum i : ℕ) : ℚ) ↔ 2 * r + 1 < 2 * toNum i := by
      exact_mod_cast Iff.rfl
    rw [hcast]; omega
  -- Biject `(Icc 1 (2^h - 1)).filter (dyadicPos j < dyadicPos ·)` with `Icc (r + 1) (2^h - 1)` via `toNum`!
  have hcard : ((Finset.Icc 1 (2 ^ h - 1)).filter (fun i => dyadicPos j < dyadicPos i)).card =
      (Finset.Icc (r + 1) (2 ^ h - 1)).card := by
    refine Finset.card_bij (fun i _ => toNum i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      have hge := (hlt_iff i (Finset.mem_Icc.mpr hi.1)).mp hi.2
      have hlt_h : Nat.log 2 i < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hi_lt : i < 2 ^ (Nat.log 2 i + 1) := Nat.lt_pow_succ_log_self (by omega) i
      have hri_lt : i - 2 ^ Nat.log 2 i < 2 ^ Nat.log 2 i := by rw [pow_succ] at hi_lt; omega
      have hbound : toNum i < 2 ^ h := by
        dsimp [toNum]
        have h1 : 2 * (i - 2 ^ Nat.log 2 i) + 1 < 2 ^ (Nat.log 2 i + 1) := by rw [pow_succ]; omega
        have h2 : 2 ^ (h - 1 - Nat.log 2 i) * (2 * (i - 2 ^ Nat.log 2 i) + 1) <
            2 ^ (h - 1 - Nat.log 2 i) * 2 ^ (Nat.log 2 i + 1) :=
          Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        rw [← pow_add, show h - 1 - Nat.log 2 i + (Nat.log 2 i + 1) = h by omega] at h2
        exact h2
      exact ⟨hge, by omega⟩
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      have hlt1 : Nat.log 2 i1 < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hlt2 : Nat.log 2 i2 < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
      -- Uniqueness of `2^a * (2*b + 1)`!
      have hval := congr_arg (fun x => x.factorization 2) heq
      dsimp [toNum] at hval heq
      have hodd1 : ¬ 2 ∣ (2 * (i1 - 2 ^ Nat.log 2 i1) + 1) := by omega
      have hodd2 : ¬ 2 ∣ (2 * (i2 - 2 ^ Nat.log 2 i2) + 1) := by omega
      rw [Nat.factorization_mul (by positivity) (by omega),
        Nat.factorization_mul (by positivity) (by omega),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hodd1,
        Nat.factorization_eq_zero_of_not_dvd hodd2] at hval
      simp only [Finsupp.single_eq_same, add_zero] at hval
      have hlog_eq : Nat.log 2 i1 = Nat.log 2 i2 := by omega
      rw [hlog_eq] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (h - 1 - Nat.log 2 i2)) heq
      have hge1 : 2 ^ Nat.log 2 i1 ≤ i1 := Nat.pow_log_le_self 2 (by omega)
      have hge2 : 2 ^ Nat.log 2 i2 ≤ i2 := Nat.pow_log_le_self 2 (by omega)
      rw [hlog_eq] at hge1
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have ht_pos : 0 < t := by omega
      set a := t.factorization 2
      have ha_dvd : 2 ^ a ∣ t := Nat.ordProj_dvd t 2
      set oddPart := t / 2 ^ a
      have ht_eq : t = 2 ^ a * oddPart := (Nat.mul_div_cancel' ha_dvd).symm
      have hodd_ndvd : ¬ 2 ∣ oddPart := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      have hodd_pos : 0 < oddPart := by
        rcases eq_or_ne oddPart 0 with h0 | hne
        · rw [h0, mul_zero] at ht_eq; omega
        · exact Nat.pos_of_ne_zero hne
      have ha_lt : a < h := by
        by_contra hge
        have : 2 ^ h ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ a ≤ t := Nat.le_of_dvd ht_pos ha_dvd
        omega
      set b := (oddPart - 1) / 2
      have hmod1 : oddPart % 2 = 1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hodd_ndvd; omega
      have hodd_eq : oddPart = 2 * b + 1 := by dsimp only [b]; omega
      set hi := h - 1 - a
      set i := 2 ^ hi + b
      have hb_lt : b < 2 ^ hi := by
        by_contra hge
        have h1 : 2 ^ (hi + 1) ≤ oddPart := by rw [pow_succ]; omega
        have h2 : 2 ^ h ≤ 2 ^ a * oddPart := by
          have : 2 ^ a * 2 ^ (hi + 1) = 2 ^ h := by rw [← pow_add]; congr 1; omega
          nlinarith
        have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
        have ht_le : 2 ^ a * oddPart ≤ 2 ^ h - 1 := ht_eq ▸ ht.2
        omega
      have hlog_i : Nat.log 2 i = hi := by
        have hge : 2 ^ hi ≤ i := by omega
        have hlt : i < 2 ^ (hi + 1) := by rw [pow_succ]; omega
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt))
          (Nat.le_log_of_pow_le (by omega) hge)
      have hi_mem : i ∈ Finset.Icc 1 (2 ^ h - 1) := by
        simp only [Finset.mem_Icc]
        have h1 : 1 ≤ 2 ^ hi := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ^ (hi + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at h2
        omega
      have hto : toNum i = t := by
        dsimp [toNum]
        rw [hlog_i, show h - 1 - hi = a by omega, show i - 2 ^ hi = b by omega, ← hodd_eq, ← ht_eq]
      refine ⟨i, ?_, hto⟩
      simp only [Finset.mem_filter]
      refine ⟨hi_mem, (hlt_iff i hi_mem).mpr (by rw [hto]; exact ht.1)⟩
  rw [hcard, Nat.card_Icc]
  rw [pow_succ]
  omega

/-- Closed form for `a261693 k` (`k ≥ 1`): `2^(Nat.log 2 k + 2) - 2 * k - 1`. -/
private lemma a261693_eq : ∀ k : ℕ, 1 ≤ k → a261693 k = 2 ^ (Nat.log 2 k + 2) - 2 * k - 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hpow : ∃ e : ℕ, m + 1 = 2 ^ e
    · obtain ⟨e, he⟩ := hpow
      have hlog : Nat.log 2 (m + 1) = e := by rw [he, Nat.log_pow (by omega)]
      dsimp [a261693]
      rw [if_pos (⟨e, he⟩ : ∃ k : ℕ, m + 1 = 2 ^ k), hlog, he]
      rw [pow_succ, pow_succ]
      omega
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; exact hpow ⟨0, by simp⟩
      have hlog_eq : Nat.log 2 (m + 1) = Nat.log 2 m := by
        have hle : Nat.log 2 m ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
        have hlt : m + 1 < 2 ^ (Nat.log 2 m + 1) := by
          have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
          by_contra hge
          exact hpow ⟨Nat.log 2 m + 1, by omega⟩
        have hle2 : Nat.log 2 (m + 1) ≤ Nat.log 2 m :=
          Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
        omega
      dsimp [a261693]
      rw [if_neg hpow, ih hm1, hlog_eq]
      have hlt : m + 1 < 2 ^ (Nat.log 2 m + 1) := by
        have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
        by_contra hge; exact hpow ⟨Nat.log 2 m + 1, by omega⟩
      rw [pow_succ]
      omega

/-- Main identity: `a369802 n = ∑_{j=1}^n (2^(Nat.log 2 j + 1) - 1 - j)`. -/
private lemma a369802_eq_sum (n : ℕ) :
    a369802 n = ∑ j ∈ Finset.Icc 1 n, (2 ^ (Nat.log 2 j + 1) - 1 - j) := by
  change listInv (eytzingerOrder n 1) = _
  rw [listInv_eq_card_dyadic _ (eytzingerOrder_pairwise_dyadicPos n 1)]
  have htoF : (eytzingerOrder n 1).toFinset = Finset.Icc 1 n := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_Icc]
    exact eytzingerOrder_one_mem_iff n u
  rw [htoF]
  have hfib : ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun p => p.1 < p.2 ∧ dyadicPos p.2 < dyadicPos p.1)).card =
      ∑ j ∈ Finset.Icc 1 n,
        ((Finset.Icc 1 (j - 1)).filter (fun i => dyadicPos j < dyadicPos i)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Icc] at hj
    rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hij, hdy⟩; exact ⟨⟨hi1, by omega⟩, hdy⟩
    · rintro ⟨⟨hi1, hij⟩, hdy⟩; exact ⟨⟨hi1, by omega⟩, by omega, hdy⟩
  rw [hfib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_Icc] at hj
  exact card_dyadic_gt j hj.1

lemma prove_a369802 :
    ∀ n : ℕ, 2 * a369802 n + n = a261692 n ∧ a369802 n = (a261692 n - n) / 2 := by
  intro n
  have h1 : 2 * a369802 n + n = a261692 n := by
    rw [a369802_eq_sum, a261692, Finset.mul_sum]
    have hcomb : (∑ j ∈ Finset.Icc 1 n, 2 * (2 ^ (Nat.log 2 j + 1) - 1 - j)) + n =
        ∑ j ∈ Finset.Icc 1 n, (2 * (2 ^ (Nat.log 2 j + 1) - 1 - j) + 1) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hcomb]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_Icc] at hj
    rw [a261693_eq j hj.1]
    have hlt : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by omega) j
    rw [pow_succ (2 : ℕ) (Nat.log 2 j + 1)]
    omega
  refine ⟨h1, ?_⟩
  omega

end OMA.P_oeis_a369802

theorem OMA.solution : type_of% @OMA.S_oeis_a369802.main :=
  OMA.P_oeis_a369802.prove_a369802
