import OMAStatements.S_oeis_a327123
import Mathlib

/-!
# Proof of OEIS A327123 Conjecture

Group `k ∈ {1..n}` by `d = gcd(k, n) ∣ n`:
1. The number of `k ∈ {1..n}` with `gcd(k, n) = d` equals `phi(n / d)`.
2. For any natural number `d`, `sin(d * pi / 2) = if d % 2 = 1 then (-1)^((d - 1) / 2) else 0`.
3. Reindexing the divisor sum via `d ↦ n / d` gives `a(n)`.
-/

namespace OeisA327123Proof

open Finset

private lemma sin_nat_mul_pi_div_two (d : ℕ) :
    Real.sin ((d : ℝ) * Real.pi / 2) =
    if d % 2 = 1 then ((-1 : ℤ) ^ ((d - 1) / 2) : ℝ) else 0 := by
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : d % 2 = 0 := by omega
    simp only [hmod, zero_ne_one, ↓reduceIte]
    have heq : (d : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi := by
      rw [hm]; push_cast; ring
    rw [heq]
    exact Real.sin_nat_mul_pi m
  · have hmod : d % 2 = 1 := by omega
    have hdiv : (d - 1) / 2 = m := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have heq : (d : ℝ) * Real.pi / 2 = Real.pi / 2 + (m : ℝ) * Real.pi := by
      rw [hm]; push_cast; ring
    rw [heq, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    push_cast
    ring

private lemma card_gcd_eq_totient {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) :
    ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = d).card = Nat.totient (n / d) := by
  set q := n / d
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hdq : d * q = n := Nat.mul_div_cancel' hd
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, mul_zero] at hdq; omega
    · exact hpos
  by_cases hq1 : q = 1
  · have hdn : d = n := by rw [← hdq, hq1, mul_one]
    subst hdn
    rw [hq1, Nat.totient_one]
    have hset : ((Finset.Icc 1 d).filter fun k => Nat.gcd k d = d) = {d} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, hkd⟩, hgcd⟩
        have hdvd : d ∣ k := hgcd ▸ Nat.gcd_dvd_left k d
        have hle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
        omega
      · rintro rfl
        exact ⟨⟨hn, le_rfl⟩, Nat.gcd_self _⟩
    rw [hset, Finset.card_singleton]
  · have hq2 : 2 ≤ q := by omega
    rw [Nat.totient_eq_card_coprime]
    apply Finset.card_bij (fun k _ => k / d)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨hk1, hkn⟩, hgcd⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hdk : d ∣ k := hgcd ▸ Nat.gcd_dvd_left k n
      have hcop_div : Nat.Coprime q (k / d) := by
        rw [Nat.coprime_comm]
        have h1 : d * Nat.gcd (k / d) q = d := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdk, hdq, hgcd]
        exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans (mul_one d).symm)
      have hlt : k / d < q := by
        have hle : k / d ≤ q := by
          have h1 := Nat.div_le_div_right (c := d) hkn
          rwa [← hdq, Nat.mul_div_cancel_left _ hd_pos] at h1
        by_contra hge
        have heq : k / d = q := by omega
        rw [heq, Nat.coprime_self] at hcop_div
        omega
      exact ⟨hlt, hcop_div⟩
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have hd1 : d ∣ k₁ := hk₁.2 ▸ Nat.gcd_dvd_left k₁ n
      have hd2 : d ∣ k₂ := hk₂.2 ▸ Nat.gcd_dvd_left k₂ n
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hmq, hcop⟩
      have hmpos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hcop; omega
        · exact hpos
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [← hdq, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]

end OeisA327123Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327123.main := by
  intro n hn
  have hgroup : ∑ k ∈ Finset.Icc 1 n, Real.sin ((Nat.gcd k n : ℝ) * Real.pi / 2) =
      ∑ d ∈ n.divisors, ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.gcd k n = d),
        Real.sin ((Nat.gcd k n : ℝ) * Real.pi / 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k n)]
    intro k hk
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, by omega⟩
  rw [hgroup]
  have hinner : ∑ d ∈ n.divisors, ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.gcd k n = d),
      Real.sin ((Nat.gcd k n : ℝ) * Real.pi / 2) =
      ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℝ) * Real.sin ((d : ℝ) * Real.pi / 2) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hconst : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.gcd k n = d),
        Real.sin ((Nat.gcd k n : ℝ) * Real.pi / 2) =
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => Nat.gcd k n = d),
          Real.sin ((d : ℝ) * Real.pi / 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
        OeisA327123Proof.card_gcd_eq_totient hn (Nat.dvd_of_mem_divisors hd)]
  rw [hinner]
  -- Reindex d ↦ n / d on n.divisors
  have hreindex : ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℝ) * Real.sin ((d : ℝ) * Real.pi / 2) =
      ∑ k ∈ n.divisors, (Nat.totient k : ℝ) * Real.sin (((n / k : ℕ) : ℝ) * Real.pi / 2) := by
    apply Finset.sum_bij (fun d _ => n / d)
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
    · intro d₁ hd₁ d₂ hd₂ h
      have h1 := Nat.dvd_of_mem_divisors hd₁
      have h2 := Nat.dvd_of_mem_divisors hd₂
      have hpos : 0 < n / d₁ := by
        have hmul := Nat.mul_div_cancel' h1
        rcases Nat.eq_zero_or_pos (n / d₁) with h0 | hp
        · rw [h0, mul_zero] at hmul; omega
        · exact hp
      have heq : d₁ * (n / d₁) = d₂ * (n / d₁) := by
        rw [Nat.mul_div_cancel' h1, h, Nat.mul_div_cancel' h2]
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    · intro k hk
      have hk_dvd := Nat.dvd_of_mem_divisors hk
      refine ⟨n / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hk_dvd, by omega⟩, ?_⟩
      exact Nat.div_div_self hk_dvd (by omega)
    · intro d hd
      have hdd := Nat.dvd_of_mem_divisors hd
      rw [Nat.div_div_self hdd (by omega)]
  rw [hreindex]
  unfold OMA.S_oeis_a327123.a
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [OeisA327123Proof.sin_nat_mul_pi_div_two]
  split_ifs <;> simp [mul_comm]
