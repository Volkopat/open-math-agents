import OMAStatements.S_mo_472437

open OMA.S_mo_472437

lemma sig_lt_half (x δ : ℝ) (hδ : 0 < δ)
    (h : 1 / (1 + Real.exp (-x)) < 1 / 2 - δ / 2) : δ ≤ -x := by
  by_contra hc
  push Not at hc
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hy : 1 - (-x) ≤ Real.exp (- (-x)) := by
    have := Real.add_one_le_exp (-(-x)) 
    linarith
  have hxx : Real.exp (-x) * Real.exp (- (-x)) = 1 := by
    rw [← Real.exp_add]; simp
  have he : (1 - (-x)) * Real.exp (-x) ≤ 1 := by
    calc (1 - (-x)) * Real.exp (-x) ≤ Real.exp (- (-x)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hy hpos.le
      _ = 1 := by rw [mul_comm]; exact hxx
  have hge1 : 1 ≤ Real.exp (-x) ∨ Real.exp (-x) < 1 := le_or_gt _ _
  rcases le_or_gt 0 x with hx | hx
  · have : Real.exp (-x) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have h2 : 1 / 2 ≤ 1 / (1 + Real.exp (-x)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  · have h3 : 1 / 2 - δ / 2 < 1 / (1 + Real.exp (-x)) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    linarith

lemma sig_dist (x t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hx : t ≤ |x|) :
    t / 8 ≤ |1 / (1 + Real.exp (-x)) - 1 / 2| := by
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  rcases le_abs'.mp hx with hx | hx
  · -- x ≤ -t
    have hu : 1 + t ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have : 1 / 2 - 1 / (1 + Real.exp (-x)) = (Real.exp (-x) - 1) / (2 * (1 + Real.exp (-x))) := by
      field_simp; ring
    have hge : t / 8 ≤ 1 / 2 - 1 / (1 + Real.exp (-x)) := by
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    have : 1 / 2 - 1 / (1 + Real.exp (-x)) ≤ |1 / (1 + Real.exp (-x)) - 1 / 2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · -- t ≤ x
    have hu : Real.exp (-x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hv : (1 + t) * Real.exp (-t) ≤ 1 := by
      have h1 := Real.add_one_le_exp t
      have hxx : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add]; simp
      calc (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := hxx
    have hu1 : Real.exp (-x) ≤ 1 := by
      have : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have hv2 : (1 + t) * Real.exp (-x) ≤ 1 := by
      calc (1 + t) * Real.exp (-x) ≤ (1 + t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_left hu (by linarith)
        _ ≤ 1 := hv
    have : 1 / (1 + Real.exp (-x)) - 1 / 2 = (1 - Real.exp (-x)) / (2 * (1 + Real.exp (-x))) := by
      field_simp; ring
    have hge : t / 8 ≤ 1 / (1 + Real.exp (-x)) - 1 / 2 := by
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    exact le_trans hge (le_abs_self _)

theorem OMA.solution : type_of% @OMA.S_mo_472437.main := by
  intro X _ _ P hsymm hdiag hle hinc hex δ hδ hgap a
  obtain ⟨i, j, k, hij, ⟨hik, hki⟩, ⟨hjk, hkj⟩⟩ := hex
  have hnn : ∀ p q : X, 0 ≤ |1 / (1 + Real.exp (-(a p - a q))) - P p q| := fun p q => abs_nonneg _
  have hsum : ∀ p q : X, |1 / (1 + Real.exp (-(a p - a q))) - P p q| ≤
      ∑ i, ∑ j, |1 / (1 + Real.exp (-(a i - a j))) - P i j| := by
    intro p q
    calc |1 / (1 + Real.exp (-(a p - a q))) - P p q|
        ≤ ∑ j, |1 / (1 + Real.exp (-(a p - a j))) - P p j| :=
          Finset.single_le_sum (f := fun j => |1 / (1 + Real.exp (-(a p - a j))) - P p j|)
            (fun j _ => hnn p j) (Finset.mem_univ q)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun i => ∑ j, |1 / (1 + Real.exp (-(a i - a j))) - P i j|)
            (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)) (Finset.mem_univ p)
  have hik' : P i k = 1 / 2 := (hinc i k (fun h => hik (h ▸ le_refl _))).mp ⟨hik, hki⟩
  have hjk' : P k j = 1 / 2 := by
    have := (hinc j k (fun h => hjk (h ▸ le_refl _))).mp ⟨hjk, hkj⟩
    rw [hsymm k j]; linarith
  by_cases h1 : δ / 2 ≤ |1 / (1 + Real.exp (-(a i - a j))) - P i j|
  · have := hsum i j
    linarith
  · push Not at h1
    have hP := hgap i j hij
    have hlt : 1 / (1 + Real.exp (-(a i - a j))) < 1 / 2 - δ / 2 := by
      have := (abs_lt.mp h1).2
      linarith
    have hd := sig_lt_half _ δ hδ hlt
    have hd2 : δ ≤ |a i - a k| + |a k - a j| := by
      have e1 : a i - a j = (a i - a k) + (a k - a j) := by ring
      have := abs_add_le (a i - a k) (a k - a j)
      have h3 := neg_le_abs (a i - a j)
      rw [e1] at h3
      rw [e1] at hd
      linarith
    have hδ1 : δ ≤ 1 := by
      have hpos : 0 < 1 / (1 + Real.exp (-(a i - a j))) := by positivity
      linarith
    rcases le_or_gt (δ / 2) |a i - a k| with h4 | h4
    · have := sig_dist (a i - a k) (δ / 2) (by linarith) (by linarith) h4
      have h5 := hsum i k
      rw [hik'] at h5
      linarith
    · have h4' : δ / 2 ≤ |a k - a j| := by linarith
      have := sig_dist (a k - a j) (δ / 2) (by linarith) (by linarith) h4'
      have h5 := hsum k j
      rw [hjk'] at h5
      linarith
