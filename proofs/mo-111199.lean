import OMAStatements.S_mo_111199

open OMA.S_mo_111199

namespace OMA111199

lemma fe (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n hn
    apply hs (n + 1)
    push_cast
    linear_combination -hn
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs 0
    simp
    linear_combination -h
  have h := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at h
  rw [h, chi]
  have hc : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    have : (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 := by ring
    rw [this, Complex.cos_pi_div_two_sub]
  have hp : (2 : ℂ) * ((2 : ℂ) * Real.pi) ^ (-(1 - s)) = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) := by
    have e1 : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
      have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
        Real.pi_pos.le (s - 1)
      push_cast at this
      rw [show -(1 - s) = s - 1 by ring]
      exact this
    rw [e1]
    have e2 : (2 : ℂ) ^ s = 2 * (2 : ℂ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
      ring
    rw [e2]
    ring
  rw [← hc]
  linear_combination (Complex.Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s)) * hp

lemma zeta_conj_one_sub (s : ℂ) :
    riemannZeta (1 - starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta (1 - s)) := by
  rw [← riemannZeta_conj, map_sub, map_one]

lemma gPlus_eq (s : ℂ) :
    gPlus s = riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) +
      starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
  have h1 : riemannZeta (1 - starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta (1 - s)) :=
    zeta_conj_one_sub s
  have h2 : riemannZeta s = starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) := by
    rw [riemannZeta_conj, Complex.conj_conj]
  simp only [gPlus, map_div₀]
  rw [← h2, ← h1]

lemma gMinus_eq (s : ℂ) :
    gMinus s = riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) -
      starRingEnd ℂ (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)) := by
  have h1 : riemannZeta (1 - starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta (1 - s)) :=
    zeta_conj_one_sub s
  have h2 : riemannZeta s = starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) := by
    rw [riemannZeta_conj, Complex.conj_conj]
  simp only [gMinus, map_div₀]
  rw [← h2, ← h1]

lemma norm_a (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) (hz : riemannZeta (1 - s) ≠ 0) :
    ‖riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)‖ = ‖chi s‖ := by
  rw [norm_div, riemannZeta_conj, Complex.norm_conj, fe s hs, norm_mul]
  have : ‖riemannZeta (1 - s)‖ ≠ 0 := norm_ne_zero_iff.2 hz
  field_simp

lemma conj_facts (a : ℂ) :
    (a + starRingEnd ℂ a).im = 0 ∧ (a - starRingEnd ℂ a).re = 0 ∧
      ‖a + starRingEnd ℂ a‖ ^ 2 + ‖a - starRingEnd ℂ a‖ ^ 2 = 4 * ‖a‖ ^ 2 ∧
      (a - starRingEnd ℂ a = 0 ↔ ‖a + starRingEnd ℂ a‖ = 2 * ‖a‖) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  · constructor
    · intro h
      have : a = starRingEnd ℂ a := sub_eq_zero.1 h
      rw [← this, ← two_mul, norm_mul]
      simp
    · intro h
      have h2 : ‖a + starRingEnd ℂ a‖ ^ 2 = (2 * ‖a‖) ^ 2 := by rw [h]
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply] at h2
      simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] at h2
      have him : a.im = 0 := by nlinarith [h2, sq_nonneg a.im]
      apply Complex.ext <;> simp [him]

lemma sym_aux (w z : ℂ) (hw : w ≠ 0) (hz : z ≠ 0) :
    (starRingEnd ℂ z / w - z / starRingEnd ℂ w = 0 ↔
      starRingEnd ℂ w / z - w / starRingEnd ℂ z = 0) ∧
    (starRingEnd ℂ z / w + z / starRingEnd ℂ w = 0 ↔
      starRingEnd ℂ w / z + w / starRingEnd ℂ z = 0) := by
  have hw' : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).2 hw
  have hz' : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
  constructor
  · rw [sub_eq_zero, sub_eq_zero, div_eq_div_iff hw hw', div_eq_div_iff hz hz']
    constructor <;> intro h <;> linear_combination h
  · have e1 : starRingEnd ℂ z / w + z / starRingEnd ℂ w =
        (starRingEnd ℂ z * starRingEnd ℂ w + z * w) / (w * starRingEnd ℂ w) := by
      field_simp
    have e2 : starRingEnd ℂ w / z + w / starRingEnd ℂ z =
        (starRingEnd ℂ w * starRingEnd ℂ z + w * z) / (z * starRingEnd ℂ z) := by
      field_simp
    have n1 : w * starRingEnd ℂ w ≠ 0 := mul_ne_zero hw hw'
    have n2 : z * starRingEnd ℂ z ≠ 0 := mul_ne_zero hz hz'
    rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff]
    simp only [n1, n2, or_false]
    constructor <;> intro h <;> linear_combination h

lemma crit_line (s : ℂ) (hz : riemannZeta (1 - s) ≠ 0) (hre : s.re = 1 / 2) : gMinus s = 0 := by
  have hcs : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext <;> simp [hre]
    · norm_num
  have h1 : riemannZeta (1 - starRingEnd ℂ s) ≠ 0 := by
    rw [zeta_conj_one_sub]
    exact (map_ne_zero _).2 hz
  rw [hcs, sub_sub_cancel] at h1
  unfold gMinus
  rw [hcs, sub_sub_cancel, div_self hz, div_self h1, sub_self]

end OMA111199

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s hs hz
  have hconj := OMA111199.conj_facts (riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s))
  rw [← OMA111199.gPlus_eq, ← OMA111199.gMinus_eq, OMA111199.norm_a s hs hz] at hconj
  obtain ⟨h1, h2, h3, h4⟩ := hconj
  refine ⟨⟨h1, h2, h3⟩, h4, ⟨?_, ?_⟩, ?_, OMA111199.crit_line s hz⟩
  · unfold gPlus
    rw [Complex.conj_conj, add_comm]
  · unfold gMinus
    rw [Complex.conj_conj]
    ring
  · intro hw
    have key := OMA111199.sym_aux (riemannZeta s) (riemannZeta (1 - s)) hw hz
    have e1 : gMinus (1 - s) = starRingEnd ℂ (riemannZeta (1 - s)) / riemannZeta s -
        riemannZeta (1 - s) / starRingEnd ℂ (riemannZeta s) := by
      simp only [gMinus, map_sub, map_one, sub_sub_cancel, OMA111199.zeta_conj_one_sub,
        riemannZeta_conj]
    have e2 : gMinus s = starRingEnd ℂ (riemannZeta s) / riemannZeta (1 - s) -
        riemannZeta s / starRingEnd ℂ (riemannZeta (1 - s)) := by
      simp only [gMinus, OMA111199.zeta_conj_one_sub, riemannZeta_conj]
    have e3 : gPlus (1 - s) = starRingEnd ℂ (riemannZeta (1 - s)) / riemannZeta s +
        riemannZeta (1 - s) / starRingEnd ℂ (riemannZeta s) := by
      simp only [gPlus, map_sub, map_one, sub_sub_cancel, OMA111199.zeta_conj_one_sub,
        riemannZeta_conj]
    have e4 : gPlus s = starRingEnd ℂ (riemannZeta s) / riemannZeta (1 - s) +
        riemannZeta s / starRingEnd ℂ (riemannZeta (1 - s)) := by
      simp only [gPlus, OMA111199.zeta_conj_one_sub, riemannZeta_conj]
    rw [e1, e2, e3, e4]
    exact key
