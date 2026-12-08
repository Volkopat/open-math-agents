import OMAStatements.S_mo_282435

open OMA.S_mo_282435

lemma oma_isBounded_range_of_periods (f : ℂ → ℂ)
    (hper1 : Function.Periodic f (1 : ℂ))
    (hper2 : Function.Periodic f (2 * Complex.I)) (hcont : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  have hper_int (w : ℂ) (m n : ℤ) :
      f (w + (m : ℂ) + (n : ℂ) * (2 * Complex.I)) = f w := by
    calc
      f (w + (m : ℂ) + (n : ℂ) * (2 * Complex.I)) = f (w + (m : ℂ)) := by
        simpa using (hper2.int_mul n) (w + (m : ℂ))
      _ = f w := by
        simpa using (hper1.int_mul m) w
  let g : ℝ × ℝ → ℂ := fun u => f ((u.1 : ℂ) + (u.2 : ℂ) * Complex.I)
  have hcoords : Continuous
      (fun u : ℝ × ℝ => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I) := by
    fun_prop
  have hg : Continuous g := hcont.comp hcoords
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ C := by
    intro z
    let m : ℤ := ⌊z.re⌋
    let n : ℤ := ⌊z.im / 2⌋
    let a : ℝ := z.re - (m : ℝ)
    let b : ℝ := z.im - 2 * (n : ℝ)
    have ha0 : 0 ≤ a := by
      dsimp [a, m]
      exact sub_nonneg.mpr (Int.floor_le z.re)
    have ha1 : a ≤ 1 := by
      have hm : z.re ≤ (m : ℝ) + 1 := by
        dsimp [m]
        exact (Int.lt_floor_add_one z.re).le
      dsimp [a]
      linarith
    have hb0 : 0 ≤ b := by
      have hn := Int.floor_le (z.im / 2)
      dsimp [b, n]
      linarith
    have hb2 : b ≤ 2 := by
      have hn : z.im / 2 ≤ (n : ℝ) + 1 := by
        dsimp [n]
        exact (Int.lt_floor_add_one (z.im / 2)).le
      dsimp [b]
      linarith
    have hu : (a, b) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2 :=
      ⟨⟨ha0, ha1⟩, ⟨hb0, hb2⟩⟩
    have hz : z =
        ((a : ℂ) + (b : ℂ) * Complex.I) + (m : ℂ) +
          (n : ℂ) * (2 * Complex.I) := by
      apply Complex.ext <;> simp [a, b] <;> ring
    calc
      ‖f z‖ = ‖f ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
        rw [hz, hper_int]
      _ = ‖g (a, b)‖ := rfl
      _ ≤ C := hC (a, b) hu
  have hsub : Set.range f ⊆ Metric.closedBall (0 : ℂ) C := by
    intro u hu
    obtain ⟨z, rfl⟩ := hu
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hbound z
  exact Metric.isBounded_closedBall.subset hsub

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro h
  obtain ⟨f, hfdiff, hfne, hf⟩ := h 0 (1 / 2 : ℂ)
  have hper1 : Function.Periodic f (1 : ℂ) := by
    intro w
    have hw := hf false w
    dsimp [mult] at hw
    simpa using hw
  have hpi : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ))) = -1 := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hanti : ∀ w : ℂ, f (w + Complex.I) = -f w := by
    intro w
    have hw := hf true w
    dsimp [mult] at hw
    simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hw
    rw [hpi] at hw
    simpa using hw
  have hper2 : Function.Periodic f (2 * Complex.I) := by
    intro w
    calc
      f (w + 2 * Complex.I) = f ((w + Complex.I) + Complex.I) := by
        congr 1
        ring
      _ = -f (w + Complex.I) := hanti (w + Complex.I)
      _ = f w := by rw [hanti w]; simp
  have hb : Bornology.IsBounded (Set.range f) :=
    oma_isBounded_range_of_periods f hper1 hper2 hfdiff.continuous
  have hconst : f Complex.I = f 0 :=
    hfdiff.apply_eq_apply_of_bounded hb Complex.I 0
  have hAI : f Complex.I = -f 0 := by
    simpa using hanti 0
  have hval : f 0 = -f 0 := hconst.symm.trans hAI
  have hsum : f 0 + f 0 = 0 := add_eq_zero_iff_eq_neg.mpr hval
  have hzero : f 0 = 0 := by
    have htwo : (2 : ℂ) * f 0 = 0 := by
      simpa [two_mul] using hsum
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact hfne 0 hzero
