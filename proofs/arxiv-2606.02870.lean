import OMAStatements.S_arxiv_2606_02870
import Mathlib

namespace Arxiv260602870Proof

open OMA.S_arxiv_2606_02870

/-! ### Fibonacci identities -/

private lemma fib_E (n : ℕ) : Nat.fib (n + 4) + Nat.fib n = 3 * Nat.fib (n + 2) := by
  have h1 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

private lemma fibZ_add (m n : ℕ) :
    (Nat.fib (m + n + 1) : ℤ) = Nat.fib m * Nat.fib n + Nat.fib (m + 1) * Nat.fib (n + 1) := by
  exact_mod_cast Nat.fib_add m n

private lemma fibZ_two (n : ℕ) : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
  exact_mod_cast Nat.fib_add_two

private lemma cassini_sq (m : ℕ) :
    ((Nat.fib (m + 1) : ℤ) * Nat.fib (m + 1) - Nat.fib (m + 1) * Nat.fib m -
      Nat.fib m * Nat.fib m) ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := fibZ_two m
    rw [show m + 1 + 1 = m + 2 by ring, h]
    calc ((Nat.fib m + Nat.fib (m + 1) : ℤ) * (Nat.fib m + Nat.fib (m + 1)) -
          (Nat.fib m + Nat.fib (m + 1)) * Nat.fib (m + 1) - Nat.fib (m + 1) * Nat.fib (m + 1)) ^ 2
        = ((Nat.fib (m + 1) : ℤ) * Nat.fib (m + 1) - Nat.fib (m + 1) * Nat.fib m -
            Nat.fib m * Nat.fib m) ^ 2 := by ring
      _ = 1 := ih

/-- All Fibonacci values needed for the two top identities, as polynomials in
`f0 = F_M`, `p = F_{M+1}`. -/
private lemma top_identities (M : ℕ) :
    Nat.fib (2 * M + 3) * Nat.fib (2 * M + 4) =
        Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) + 1 ∧
      Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) =
        Nat.fib (2 * M + 3) ^ 2 + (Nat.fib (4 * M + 2) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M)) ∧
      Nat.fib (2 * M + 4) * Nat.fib (2 * M + 5) =
        Nat.fib (4 * M + 6) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 4) + 1 ∧
      Nat.fib (4 * M + 6) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 4) =
        Nat.fib (2 * M + 4) ^ 2 + (Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2)) := by
  have hq := fibZ_two M
  have ha1 := fibZ_add M M
  rw [show M + M + 1 = 2 * M + 1 by ring] at ha1
  have hA := fibZ_add M (M + 1)
  rw [show M + (M + 1) + 1 = 2 * M + 2 by ring, show M + 1 + 1 = M + 2 by ring] at hA
  have hB := fibZ_add (M + 1) (M + 1)
  rw [show M + 1 + (M + 1) + 1 = 2 * M + 3 by ring, show M + 1 + 1 = M + 2 by ring] at hB
  have ha0 := fibZ_two (2 * M)
  rw [show 2 * M + 2 = 2 * M + 2 by rfl] at ha0
  have hA4 := fibZ_two (2 * M + 2)
  rw [show 2 * M + 2 + 2 = 2 * M + 4 by ring, show 2 * M + 2 + 1 = 2 * M + 3 by ring] at hA4
  have hA5 := fibZ_two (2 * M + 3)
  rw [show 2 * M + 3 + 2 = 2 * M + 5 by ring, show 2 * M + 3 + 1 = 2 * M + 4 by ring] at hA5
  have h44 := fibZ_add (2 * M + 1) (2 * M + 2)
  rw [show 2 * M + 1 + (2 * M + 2) + 1 = 4 * M + 4 by ring, show 2 * M + 1 + 1 = 2 * M + 2 by ring,
    show 2 * M + 2 + 1 = 2 * M + 3 by ring] at h44
  have h42 := fibZ_add (2 * M) (2 * M + 1)
  rw [show 2 * M + (2 * M + 1) + 1 = 4 * M + 2 by ring, show 2 * M + 1 + 1 = 2 * M + 2 by ring] at h42
  have h46 := fibZ_add (2 * M + 2) (2 * M + 3)
  rw [show 2 * M + 2 + (2 * M + 3) + 1 = 4 * M + 6 by ring, show 2 * M + 2 + 1 = 2 * M + 3 by ring,
    show 2 * M + 3 + 1 = 2 * M + 4 by ring] at h46
  have hc := cassini_sq (M + 1)
  rw [show M + 1 + 1 = M + 2 by ring] at hc
  -- isolate fib (2M) from ha0
  have ha0' : (Nat.fib (2 * M) : ℤ) = Nat.fib (2 * M + 2) - Nat.fib (2 * M + 1) := by
    linear_combination -ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key : ((Nat.fib (2 * M + 3) * Nat.fib (2 * M + 4) : ℕ) : ℤ) =
        ((Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) + 1 : ℕ) : ℤ) := by
      push_cast
      rw [hA4, h44, ha1, hA, hB, hq]
      rw [hq] at hc
      linear_combination hc
    exact_mod_cast key
  · have key : ((Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) : ℕ) : ℤ) =
        ((Nat.fib (2 * M + 3) ^ 2 + (Nat.fib (4 * M + 2) +
          2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M)) : ℕ) : ℤ) := by
      push_cast
      rw [h44, h42, ha0', ha1, hA, hB, hq]
      ring
    exact_mod_cast key
  · have key : ((Nat.fib (2 * M + 4) * Nat.fib (2 * M + 5) : ℕ) : ℤ) =
        ((Nat.fib (4 * M + 6) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 4) + 1 : ℕ) : ℤ) := by
      push_cast
      rw [hA5, h46, hA4, hA, hB, hq]
      rw [hq] at hc
      linear_combination hc
    exact_mod_cast key
  · have key : ((Nat.fib (4 * M + 6) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 4) : ℕ) : ℤ) =
        ((Nat.fib (2 * M + 4) ^ 2 + (Nat.fib (4 * M + 4) +
          2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2)) : ℕ) : ℤ) := by
      push_cast
      rw [h46, h44, hA4, ha1, hA, hB, hq]
      ring
    exact_mod_cast key

/-! ### The explicit chain -/

private def jj (n : ℕ) : ℕ := (n - 2) / 2

private def zz (n k : ℕ) : ℕ :=
  Nat.fib (2 * k + 2) + 2 * Nat.fib (2 * jj n + 2) * Nat.fib (2 * (k - jj n))

private lemma zz_zero (n : ℕ) : zz n 0 = 1 := by
  simp [zz]

private lemma zz_pos (n k : ℕ) : 0 < zz n k := by
  unfold zz
  have : 0 < Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (by omega)
  omega

private lemma zz_ge (n k : ℕ) : Nat.fib (2 * k + 2) ≤ zz n k := by
  unfold zz; omega

private lemma zz_mono (n : ℕ) {k k' : ℕ} (h : k ≤ k') : zz n k ≤ zz n k' := by
  unfold zz
  apply Nat.add_le_add (Nat.fib_mono (by omega))
  exact Nat.mul_le_mul_left _ (Nat.fib_mono (by omega))

private lemma zz_chain (n k : ℕ) (hk : 1 ≤ k) :
    zz n (k + 1) + zz n (k - 1) = (if k = jj n then 5 else 3) * zz n k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hE := fib_E (2 * k + 2)
  rw [show 2 * k + 2 + 4 = 2 * (k + 1 + 1) + 2 by ring, show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by ring]
    at hE
  unfold zz
  set j := jj n with hj
  set F := Nat.fib (2 * j + 2) with hF
  rw [show k + 1 - 1 = k by omega]
  rcases lt_trichotomy (k + 1) j with hlt | heq | hgt
  · rw [if_neg (by omega), show k + 1 + 1 - j = 0 by omega, show k - j = 0 by omega,
      show k + 1 - j = 0 by omega]
    simp only [Nat.mul_zero, Nat.fib_zero, Nat.add_zero]
    omega
  · rw [if_pos heq, show k + 1 + 1 - j = 1 by omega, show k - j = 0 by omega,
      show k + 1 - j = 0 by omega]
    have hFk : F = Nat.fib (2 * (k + 1) + 2) := by rw [hF, ← heq]
    simp only [Nat.mul_zero, Nat.fib_zero, Nat.add_zero, Nat.mul_one, Nat.fib_two]
    rw [hFk]
    omega
  · obtain ⟨r, hr⟩ : ∃ r, k + 1 = j + (r + 1) := ⟨k - j, by omega⟩
    rw [if_neg (by omega), show k + 1 + 1 - j = r + 2 by omega, show k - j = r by omega,
      show k + 1 - j = r + 1 by omega]
    have hE2 := fib_E (2 * r)
    rw [show 2 * r + 4 = 2 * (r + 2) by ring, show 2 * r + 2 = 2 * (r + 1) by ring] at hE2
    have h3 : 2 * F * (Nat.fib (2 * (r + 2)) + Nat.fib (2 * r)) =
        2 * F * (3 * Nat.fib (2 * (r + 1))) := by rw [hE2]
    nlinarith [hE, h3]

private lemma jj_even (M : ℕ) : jj (2 * M + 2) = M := by
  unfold jj; omega

private lemma jj_odd (M : ℕ) : jj (2 * M + 3) = M := by
  unfold jj; omega

/-- `fib (n+1) * fib (n+2) = zz n (n-1) + 1` and `zz n (n-1) = fib (n+1)^2 + zz n (n-2)`. -/
private lemma top (n : ℕ) (hn : 3 ≤ n) :
    Nat.fib (n + 1) * Nat.fib (n + 2) = zz n (n - 1) + 1 ∧
      zz n (n - 1) = Nat.fib (n + 1) ^ 2 + zz n (n - 2) := by
  rcases Nat.even_or_odd n with ⟨M, hM⟩ | ⟨M, hM⟩
  · obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hn' : n = 2 * M + 2 := by omega
    subst hn'
    obtain ⟨t1, t2, -, -⟩ := top_identities M
    have e1 : zz (2 * M + 2) (2 * M + 2 - 1) =
        Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) := by
      unfold zz
      rw [jj_even, show 2 * M + 2 - 1 = 2 * M + 1 by omega, show 2 * (2 * M + 1) + 2 = 4 * M + 4 by ring,
        show 2 * M + 1 - M = M + 1 by omega, show 2 * (M + 1) = 2 * M + 2 by ring]
    have e2 : zz (2 * M + 2) (2 * M + 2 - 2) =
        Nat.fib (4 * M + 2) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M) := by
      unfold zz
      rw [jj_even, show 2 * M + 2 - 2 = 2 * M by omega, show 2 * (2 * M) + 2 = 4 * M + 2 by ring,
        show 2 * M - M = M by omega]
    rw [e1, e2, show 2 * M + 2 + 1 = 2 * M + 3 by ring, show 2 * M + 2 + 2 = 2 * M + 4 by ring]
    exact ⟨t1, t2⟩
  · have hn' : n = 2 * (M - 1) + 3 := by omega
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hn'
    subst hn'
    obtain ⟨-, -, t3, t4⟩ := top_identities M
    have e1 : zz (2 * M + 3) (2 * M + 3 - 1) =
        Nat.fib (4 * M + 6) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 4) := by
      unfold zz
      rw [jj_odd, show 2 * M + 3 - 1 = 2 * M + 2 by omega, show 2 * (2 * M + 2) + 2 = 4 * M + 6 by ring,
        show 2 * M + 2 - M = M + 2 by omega, show 2 * (M + 2) = 2 * M + 4 by ring]
    have e2 : zz (2 * M + 3) (2 * M + 3 - 2) =
        Nat.fib (4 * M + 4) + 2 * Nat.fib (2 * M + 2) * Nat.fib (2 * M + 2) := by
      unfold zz
      rw [jj_odd, show 2 * M + 3 - 2 = 2 * M + 1 by omega, show 2 * (2 * M + 1) + 2 = 4 * M + 4 by ring,
        show 2 * M + 1 - M = M + 1 by omega, show 2 * (M + 1) = 2 * M + 2 by ring]
    rw [e1, e2, show 2 * M + 3 + 1 = 2 * M + 4 by ring, show 2 * M + 3 + 2 = 2 * M + 5 by ring]
    exact ⟨t3, t4⟩

/-! ### The `B_n` point -/

private def XB (n i : ℕ) : ℕ := if i = 1 then Nat.fib (n + 1) else zz n (n + 1 - i)

private def YB (n i : ℕ) : ℕ :=
  if i = 1 then Nat.fib (n + 2) else if i = 2 then 1 else if n + 1 - i = jj n then 5 else 3

private lemma B_point (n : ℕ) (hn : 3 ≤ n) :
    IsBnPoint n (XB n) (YB n) ∧
      XB n 2 = Nat.fib (n + 1) * Nat.fib (n + 2) - 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → XB n i ≤ XB n 2 ∧ YB n i ≤ XB n 2 := by
  obtain ⟨t1, t2⟩ := top n hn
  have hX1 : XB n 1 = Nat.fib (n + 1) := by simp [XB]
  have hX2 : XB n 2 = zz n (n - 1) := by
    simp only [XB, show (2 : ℕ) ≠ 1 by decide, if_false]
    rw [show n + 1 - 2 = n - 1 by omega]
  have hXi : ∀ i, i ≠ 1 → XB n i = zz n (n + 1 - i) := by
    intro i hi; simp only [XB, if_neg hi]
  have hYi : ∀ i, i ≠ 1 → i ≠ 2 → YB n i = if n + 1 - i = jj n then 5 else 3 := by
    intro i h1 h2; simp only [YB, if_neg h1, if_neg h2]
  have hY1 : YB n 1 = Nat.fib (n + 2) := by simp [YB]
  have hY2 : YB n 2 = 1 := by simp [YB]
  have hfa : 2 ≤ Nat.fib (n + 1) := by
    have := Nat.fib_mono (show 3 ≤ n + 1 by omega)
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  have hfb : 2 ≤ Nat.fib (n + 2) := by
    have := Nat.fib_mono (show 3 ≤ n + 2 by omega)
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  have hZbig : 8 ≤ zz n (n - 1) := by
    have h1 := zz_ge n (n - 1)
    have h2 := Nat.fib_mono (show 6 ≤ 2 * (n - 1) + 2 by omega)
    have h6 : Nat.fib 6 = 8 := by decide
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi1 hin
    constructor
    · by_cases h : i = 1
      · subst h; rw [hX1]; omega
      · rw [hXi i h]; exact zz_pos n _
    · by_cases h1 : i = 1
      · subst h1; rw [hY1]; omega
      · by_cases h2 : i = 2
        · subst h2; rw [hY2]; omega
        · rw [hYi i h1 h2]; split_ifs <;> omega
  · rw [hX1, hY1, hX2]; exact t1
  · rw [hX2, hY2, hX1, hXi 3 (by decide), show n + 1 - 3 = n - 2 by omega, Nat.mul_one]; exact t2
  · intro i hi3 hin
    rw [hXi i (by omega), hYi i (by omega) (by omega), hXi (i - 1) (by omega), hXi (i + 1) (by omega)]
    have hc := zz_chain n (n + 1 - i) (by omega)
    rw [show n + 1 - (i - 1) = n + 1 - i + 1 by omega, show n + 1 - (i + 1) = n + 1 - i - 1 by omega,
      Nat.mul_comm]
    exact hc.symm
  · rw [hXi n (by omega), hYi n (by omega) (by omega), hXi (n - 1) (by omega),
      show n + 1 - n = 1 by omega, show n + 1 - (n - 1) = 1 + 1 by omega]
    have hc := zz_chain n 1 le_rfl
    rw [show 1 - 1 = 0 by rfl, zz_zero, Nat.mul_comm] at hc
    exact hc.symm
  · rw [hX2]; omega
  · intro i hi1 hin
    rw [hX2]
    constructor
    · by_cases h : i = 1
      · subst h
        rw [hX1]
        have : Nat.fib (n + 1) * 2 ≤ Nat.fib (n + 1) * Nat.fib (n + 2) := Nat.mul_le_mul_left _ hfb
        omega
      · rw [hXi i h]; exact zz_mono n (by omega)
    · by_cases h1 : i = 1
      · subst h1
        rw [hY1]
        have : 2 * Nat.fib (n + 2) ≤ Nat.fib (n + 1) * Nat.fib (n + 2) := Nat.mul_le_mul_right _ hfa
        omega
      · by_cases h2 : i = 2
        · subst h2; rw [hY2]; omega
        · rw [hYi i h1 h2]; split_ifs <;> omega

/-! ### From `B_{n-1}` to `D_n` -/

private lemma D_of_B (m : ℕ) (hm : 3 ≤ m) (x y : ℕ → ℕ) (hB : IsBnPoint m x y) :
    IsDnPoint (m + 1) (fun i => if i ≤ 2 then x 1 else x (i - 1))
      (fun i => if i ≤ 2 then y 1 else y (i - 1)) := by
  obtain ⟨hpos, h1, h2, h3, h4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hin
    by_cases h : i ≤ 2
    · simp only [if_pos h]; exact hpos 1 le_rfl (by omega)
    · simp only [if_neg h]; exact hpos (i - 1) (by omega) (by omega)
  · simp only [show (1 : ℕ) ≤ 2 by decide, show ¬ (3 : ℕ) ≤ 2 by decide, if_true, if_false]
    exact h1
  · simp only [show (2 : ℕ) ≤ 2 by decide, show ¬ (3 : ℕ) ≤ 2 by decide, if_true, if_false]
    exact h1
  · simp only [show ¬ (3 : ℕ) ≤ 2 by decide, show (1 : ℕ) ≤ 2 by decide, show (2 : ℕ) ≤ 2 by decide,
      show ¬ (4 : ℕ) ≤ 2 by decide, if_true, if_false]
    rw [h2, sq]
  · intro i hi4 hin
    simp only [show ¬ i ≤ 2 by omega, show ¬ (i - 1) ≤ 2 by omega, show ¬ (i + 1) ≤ 2 by omega, if_false]
    rw [h3 (i - 1) (by omega) (by omega), show i - 1 - 1 = i - 1 - 1 by rfl,
      show i + 1 - 1 = i - 1 + 1 by omega]
  · simp only [show ¬ (m + 1) ≤ 2 by omega, show ¬ (m + 1 - 1) ≤ 2 by omega, if_false]
    rw [show m + 1 - 1 = m by omega, h4]

end Arxiv260602870Proof

open Arxiv260602870Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02870.main := by
  refine ⟨fun n hn => ⟨XB n, YB n, B_point n hn⟩, ?_⟩
  intro n hn
  obtain ⟨hB, hx2, hmax⟩ := B_point (n - 1) (by omega)
  refine ⟨fun i => if i ≤ 2 then XB (n - 1) 1 else XB (n - 1) (i - 1),
    fun i => if i ≤ 2 then YB (n - 1) 1 else YB (n - 1) (i - 1), ?_, ?_, ?_⟩
  · have h := D_of_B (n - 1) (by omega) _ _ hB
    rwa [show n - 1 + 1 = n by omega] at h
  · simp only [show ¬ (3 : ℕ) ≤ 2 by decide, if_false, show 3 - 1 = 2 by rfl]
    rw [hx2, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
  · intro i hi1 hin
    simp only [show ¬ (3 : ℕ) ≤ 2 by decide, if_false, show 3 - 1 = 2 by rfl]
    by_cases h : i ≤ 2
    · simp only [if_pos h]; exact hmax 1 le_rfl (by omega)
    · simp only [if_neg h]; exact hmax (i - 1) (by omega) (by omega)
