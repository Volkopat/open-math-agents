import OMAStatements.S_mo_313026

open OMA.S_mo_313026

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh
    huD huhS huhD hu huh mesh C K hmesh hC hK hdual w hwS hwD lift hlift
  have horth : ∀ v ∈ S, D v = 0 →
      inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hvS hvD
    have hgradsub : grad (u - uh) = grad u - grad uh := map_sub grad u uh
    rw [hgradsub, inner_sub_left, hu v hvD, huh v hvS hvD, sub_self]
  have henergy : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    have hs_mem : w - uh ∈ S := S.sub_mem hwS huhS
    have hs_D : D (w - uh) = 0 := by
      rw [map_sub, hwD, huhD, sub_self]
    have ho := horth (w - uh) hs_mem hs_D
    have hdecomp : u - w = (u - uh) - (w - uh) := by
      abel
    have hgrad : grad (u - w) = grad (u - uh) - grad (w - uh) := by
      rw [hdecomp]
      exact map_sub grad _ _
    have hid : inner ℝ (grad (u - uh)) (grad (u - w)) =
        inner ℝ (grad (u - uh)) (grad (u - uh)) := by
      rw [hgrad, inner_sub_right, ho, sub_zero]
    have hc : inner ℝ (grad (u - uh)) (grad (u - uh)) ≤
        ‖grad (u - uh)‖ * ‖grad (u - w)‖ := by
      calc
        inner ℝ (grad (u - uh)) (grad (u - uh)) =
            inner ℝ (grad (u - uh)) (grad (u - w)) := hid.symm
        _ ≤ ‖grad (u - uh)‖ * ‖grad (u - w)‖ := real_inner_le_norm _ _
    rw [real_inner_self_eq_norm_sq] at hc
    by_cases he : ‖grad (u - uh)‖ = 0
    · rw [he]
      exact norm_nonneg _
    · have hepos : 0 < ‖grad (u - uh)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
      nlinarith [hc]
  refine ⟨henergy, ?_⟩
  obtain ⟨z, _, hzweak, hzreg, zh, hzhS, hzhD, hzh⟩ :=
    hdual (val (u - uh))
  have hvD : D ((u - uh) - lift) = 0 := by
    have hD : D (u - uh) = g - gh := by
      rw [map_sub, huD, huhD]
    rw [map_sub, hD, hlift]
    abel
  have hd := hzweak ((u - uh) - lift) hvD
  have hzz : inner ℝ (grad (u - uh)) (grad z) =
      inner ℝ (grad (u - uh)) (grad (z - zh)) := by
    have hgradz : grad (z - zh) = grad z - grad zh := map_sub grad z zh
    rw [hgradz, inner_sub_right, horth zh hzhS hzhD, sub_zero]
  have hmaster : inner ℝ (val (u - uh)) (val (u - uh)) =
      inner ℝ (grad (u - uh)) (grad (z - zh)) +
        inner ℝ (val lift) (val (u - uh)) -
        inner ℝ (grad lift) (grad z) := by
    simp only [map_sub, inner_sub_left, inner_sub_right] at hd hzz ⊢
    linear_combination hzz - hd
  have hA : inner ℝ (grad (u - uh)) (grad (z - zh)) ≤
      C * mesh * ‖grad (u - w)‖ * ‖val (u - uh)‖ := by
    calc
      inner ℝ (grad (u - uh)) (grad (z - zh)) ≤
          ‖grad (u - uh)‖ * ‖grad (z - zh)‖ := real_inner_le_norm _ _
      _ ≤ ‖grad (u - uh)‖ * (C * mesh * ‖val (u - uh)‖) :=
        mul_le_mul_of_nonneg_left hzh (norm_nonneg _)
      _ ≤ ‖grad (u - w)‖ * (C * mesh * ‖val (u - uh)‖) :=
        mul_le_mul_of_nonneg_right henergy
          (mul_nonneg (mul_nonneg hC hmesh.le) (norm_nonneg _))
      _ = C * mesh * ‖grad (u - w)‖ * ‖val (u - uh)‖ := by
        ring
  have hY : inner ℝ (val lift) (val (u - uh)) ≤
      ‖val lift‖ * ‖val (u - uh)‖ := real_inner_le_norm _ _
  have hL : -inner ℝ (grad lift) (grad z) ≤
      K * ‖grad lift‖ * ‖val (u - uh)‖ := by
    calc
      -inner ℝ (grad lift) (grad z) ≤ |inner ℝ (grad lift) (grad z)| :=
        neg_le_abs _
      _ ≤ ‖grad lift‖ * ‖grad z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖grad lift‖ * (K * ‖val (u - uh)‖) :=
        mul_le_mul_of_nonneg_left hzreg (norm_nonneg _)
      _ = K * ‖grad lift‖ * ‖val (u - uh)‖ := by
        ring
  have hsq : ‖val (u - uh)‖ ^ 2 ≤
      (C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖) *
        ‖val (u - uh)‖ := by
    calc
      ‖val (u - uh)‖ ^ 2 =
          inner ℝ (val (u - uh)) (val (u - uh)) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (grad (u - uh)) (grad (z - zh)) +
          inner ℝ (val lift) (val (u - uh)) -
          inner ℝ (grad lift) (grad z) := hmaster
      _ ≤ C * mesh * ‖grad (u - w)‖ * ‖val (u - uh)‖ +
          ‖val lift‖ * ‖val (u - uh)‖ +
          K * ‖grad lift‖ * ‖val (u - uh)‖ := by
        linarith [hA, hY, hL]
      _ = (C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖) *
          ‖val (u - uh)‖ := by
        ring
  by_cases hq : ‖val (u - uh)‖ = 0
  · have hR : 0 ≤ C * mesh * ‖grad (u - w)‖ + ‖val lift‖ +
        K * ‖grad lift‖ :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg hC hmesh.le) (norm_nonneg _))
          (norm_nonneg _))
        (mul_nonneg hK (norm_nonneg _))
    rw [hq]
    exact hR
  · have hqpos : 0 < ‖val (u - uh)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
    nlinarith [hsq]
