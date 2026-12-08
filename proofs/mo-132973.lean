import OMAStatements.S_mo_132973

open OMA.S_mo_132973 Filter Topology

lemma log_succ_small : ∀ᶠ x : ℕ in atTop, Real.log ((x : ℝ) + 1) ≤ (x : ℝ) / 10 := by
  have h1 : Tendsto (fun x : ℕ => (x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).bound (c := 1 / 20) (by norm_num)
  filter_upwards [h2, eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hl : 0 ≤ Real.log ((x : ℝ) + 1) := Real.log_nonneg (by linarith)
  simp only [Function.comp, id, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos (by linarith : (0 : ℝ) < (x : ℝ) + 1)] at hx
  have : (x : ℝ) + 1 ≤ 2 * x := by exact_mod_cast (by omega : x + 1 ≤ 2 * x)
  nlinarith

lemma pi_lower : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (3 / 4 : ℝ) / 8 ≤ (Nat.primeCounting x : ℝ) := by
  filter_upwards [log_succ_small, eventually_ge_atTop 2] with x hx hx2
  have hx0 : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hxpos : (0 : ℝ) < x := by linarith
  have hpsi := Chebyshev.psi_ge x
  have hup := Chebyshev.psi_le_primeCounting_mul_log x
  have hlog2 : (0.6 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogle : Real.log x ≤ (x : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hxpos.le (by norm_num)
  have h4 : (x : ℝ) / 2 ≤ (Nat.primeCounting x : ℝ) * Real.log x := by nlinarith
  have hq : (0 : ℝ) < (x : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hprod : (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  by_contra hcon
  push Not at hcon
  have h5 : (Nat.primeCounting x : ℝ) * Real.log x < (x : ℝ) ^ (3 / 4 : ℝ) / 8 * (4 * (x : ℝ) ^ (1 / 4 : ℝ)) := by
    have hlog' : Real.log x ≤ 4 * (x : ℝ) ^ (1 / 4 : ℝ) := by linarith
    calc (Nat.primeCounting x : ℝ) * Real.log x
        ≤ (Nat.primeCounting x : ℝ) * (4 * (x : ℝ) ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ < _ := by
          apply mul_lt_mul_of_pos_right hcon (by positivity)
  nlinarith

lemma pi_add_le (x m : ℕ) : Nat.primeCounting (x + m) ≤ Nat.primeCounting x + m := by
  unfold Nat.primeCounting Nat.primeCounting'
  have h : x + m + 1 = (x + 1) + m := by omega
  rw [h, Nat.count_add]
  have := Nat.count_le (p := fun k => Nat.Prime (x + 1 + k)) (n := m)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_132973.main := by
  intro h
  obtain ⟨C, hC⟩ := h (1 / 4) (by norm_num)
  set D : ℝ := |C| with hD
  have hD0 : 0 ≤ D := abs_nonneg C
  have hg : Tendsto (fun x : ℕ => 1 + 8 * D * (x : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℕ => (x : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have := (h1.const_mul (8 * D)).const_add 1
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
  · filter_upwards [pi_lower, eventually_ge_atTop 3] with x hx hx3
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hpos : (0 : ℝ) < Nat.primeCounting x := lt_of_lt_of_le (by positivity) hx
    rw [le_div_iff₀ hpos]
    have : Nat.primeCounting x ≤ Nat.primeCounting (x + M x) := Nat.monotone_primeCounting (by omega)
    have : (Nat.primeCounting x : ℝ) ≤ Nat.primeCounting (x + M x) := by exact_mod_cast this
    linarith
  · filter_upwards [pi_lower, eventually_ge_atTop 3] with x hx hx3
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hpos : (0 : ℝ) < Nat.primeCounting x := lt_of_lt_of_le (by positivity) hx
    rw [div_le_iff₀ hpos]
    have h1 : (Nat.primeCounting (x + M x) : ℝ) ≤ Nat.primeCounting x + M x := by exact_mod_cast pi_add_le x (M x)
    have h2 : (M x : ℝ) ≤ D * (x : ℝ) ^ (1 / 4 : ℝ) := le_trans (hC x hx3) (by
      apply mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h3 : (D * (x : ℝ) ^ (1 / 4 : ℝ)) ≤ 8 * D * (x : ℝ) ^ (-(1 / 2) : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ) / 8) := by
      have e : (x : ℝ) ^ (-(1 / 2) : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) = (x : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      calc D * (x : ℝ) ^ (1 / 4 : ℝ) = D * ((x : ℝ) ^ (-(1 / 2) : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ)) := by rw [e]
        _ = 8 * D * (x : ℝ) ^ (-(1 / 2) : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ) / 8) := by ring
        _ ≤ _ := le_refl _
    have h4 : 8 * D * (x : ℝ) ^ (-(1 / 2) : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ) / 8)
        ≤ 8 * D * (x : ℝ) ^ (-(1 / 2) : ℝ) * (Nat.primeCounting x : ℝ) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    nlinarith
