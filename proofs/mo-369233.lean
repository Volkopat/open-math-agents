import OMAStatements.S_mo_369233

open OMA.S_mo_369233

theorem OMA.solution : type_of% @OMA.S_mo_369233.main := by
  intro p q _ _ a b hab φ ψ hcont hder hsys
  have hφcont : ContinuousOn φ (Set.Icc a b) := by
    intro t ht
    exact (hder t ht).1.continuousAt.continuousWithinAt
  have hψcont : ContinuousOn ψ (Set.Icc a b) := by
    intro t ht
    exact (hder t ht).2.1.continuousAt.continuousWithinAt
  have hφ'cont : ContinuousOn (deriv φ) (Set.Icc a b) := by
    intro t ht
    exact (hder t ht).2.2.continuousAt.continuousWithinAt
  have hsqrtcont : Continuous (fun u : ℝ => Real.sqrt (1 - u ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hwcont : Continuous (weight p q) := by
    unfold weight
    exact (continuous_id.pow (q - 1)).mul (hsqrtcont.pow (p - 2))
  have hψeq : ∀ t ∈ Set.Icc a b,
      deriv ψ t = Real.sqrt (1 - (deriv φ t) ^ 2) := by
    intro t ht
    have hn := (hsys t ht).2.2.2
    have hs : (deriv ψ t) ^ 2 = 1 - (deriv φ t) ^ 2 := by
      nlinarith
    calc
      deriv ψ t = Real.sqrt ((deriv ψ t) ^ 2) :=
        (Real.sqrt_sq (le_of_lt (hsys t ht).2.1)).symm
      _ = Real.sqrt (1 - (deriv φ t) ^ 2) := by rw [hs]
  have hφ'mem : ∀ t ∈ Set.Icc a b,
      deriv φ t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have hn := (hsys t ht).2.2.2
    have hs : (deriv φ t) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (deriv ψ t)]
    constructor <;> nlinarith
  have hgcont : ContinuousOn
      (fun t => weight p q (deriv φ t) * deriv (deriv φ) t) (Set.Icc a b) :=
    (hwcont.comp_continuousOn hφ'cont).mul hcont
  have hgint : IntervalIntegrable
      (fun t => weight p q (deriv φ t) * deriv (deriv φ) t)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hab.le] using hgcont
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, weight p q v
  have hG (u : ℝ) : HasDerivAt G (weight p q u) u := by
    dsimp [G]
    exact intervalIntegral.integral_hasDerivAt_right
      (hwcont.intervalIntegrable 0 u)
      hwcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hwcont.continuousAt
  have hcomp : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => G (deriv φ x))
        (weight p q (deriv φ t) * deriv (deriv φ) t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc a b := by
      simpa only [Set.uIcc_of_le hab.le] using ht
    simpa only [Function.comp_def] using
      (hG (deriv φ t)).comp t (hder t ht').2.2
  have hInt :
      (∫ t in a..b, weight p q (deriv φ t) * deriv (deriv φ) t) =
        G (deriv φ b) - G (deriv φ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hgint
  have hW :
      (∫ u in deriv φ a..deriv φ b, weight p q u) =
        G (deriv φ b) - G (deriv φ a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      exact hG u
    · exact hwcont.intervalIntegrable _ _
  have hfg : ∀ t ∈ Set.Icc a b,
      (φ t) ^ (p - 1) * (ψ t) ^ (q - 1) =
        weight p q (deriv φ t) * deriv (deriv φ) t := by
    intro t ht
    calc
      (φ t) ^ (p - 1) * (ψ t) ^ (q - 1) =
          deriv (deriv φ) t * (deriv φ t) ^ (q - 1) * (deriv ψ t) ^ (p - 2) :=
        (hsys t ht).2.2.1.symm
      _ = weight p q (deriv φ t) * deriv (deriv φ) t := by
        rw [hψeq t ht]
        simp only [weight]
        ring
  have hbalance :
      (∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)) =
        ∫ u in deriv φ a..deriv φ b, weight p q u := by
    calc
      (∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)) =
          ∫ t in a..b, weight p q (deriv φ t) * deriv (deriv φ) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc a b := by
          simpa only [Set.uIcc_of_le hab.le] using ht
        exact hfg t ht'
      _ = G (deriv φ b) - G (deriv φ a) := hInt
      _ = ∫ u in deriv φ a..deriv φ b, weight p q u := hW.symm
  have hUa : deriv φ a ∈ Set.Icc (-1 : ℝ) 1 :=
    hφ'mem a (Set.left_mem_Icc.mpr hab.le)
  have hUb : deriv φ b ∈ Set.Icc (-1 : ℝ) 1 :=
    hφ'mem b (Set.right_mem_Icc.mpr hab.le)
  have huabs : ∀ u ∈ Set.uIcc (deriv φ a) (deriv φ b), |u| ≤ 1 := by
    intro u hu
    rcases le_total (deriv φ a) (deriv φ b) with h | h
    · rw [Set.uIcc_of_le h] at hu
      exact abs_le.mpr ⟨hUa.1.trans hu.1, hu.2.trans hUb.2⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le h] at hu
      exact abs_le.mpr ⟨hUb.1.trans hu.1, hu.2.trans hUa.2⟩
  have hweight : ∀ u : ℝ, |u| ≤ 1 → |weight p q u| ≤ 1 := by
    intro u hu
    have hs : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      have h := Real.sqrt_le_sqrt
        (show 1 - u ^ 2 ≤ (1 : ℝ) by nlinarith [sq_nonneg u])
      simpa using h
    have hpu : |u| ^ (q - 1) ≤ (1 : ℝ) :=
      pow_le_one₀ (abs_nonneg u) hu
    have hps : (Real.sqrt (1 - u ^ 2)) ^ (p - 2) ≤ (1 : ℝ) :=
      pow_le_one₀ (Real.sqrt_nonneg _) hs
    simp only [weight, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul hpu hps (by positivity) (by positivity)
    simpa using hmul
  have hJnorm :
      ‖∫ u in deriv φ a..deriv φ b, weight p q u‖ ≤
        (1 : ℝ) * |deriv φ b - deriv φ a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [Real.norm_eq_abs]
    exact hweight u (huabs u (Set.uIoc_subset_uIcc hu))
  have hdist : |deriv φ b - deriv φ a| ≤ (2 : ℝ) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hUa.1, hUa.2, hUb.1, hUb.2]
  have hJ : |∫ u in deriv φ a..deriv φ b, weight p q u| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ u in deriv φ a..deriv φ b, weight p q u‖ ≤
          (1 : ℝ) * |deriv φ b - deriv φ a| := hJnorm
      _ ≤ 2 := by simpa only [one_mul] using hdist
  have hFcont : ContinuousOn
      (fun t => (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)) (Set.Icc a b) :=
    (hφcont.pow (p - 1)).mul (hψcont.pow (q - 1))
  have hFint : IntervalIntegrable
      (fun t => (φ t) ^ (p - 1) * (ψ t) ^ (q - 1))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hab.le] using hFcont
  refine ⟨hbalance, ?_, ?_⟩
  · rw [hbalance]
    exact hJ
  · intro c hcpos hle
    have hcint : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume a b :=
      intervalIntegrable_const
    have hmono :
        (∫ _t in a..b, c) ≤
          ∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1) :=
      intervalIntegral.integral_mono_on hab.le hcint hFint hle
    have hIle : (∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)) ≤ 2 := by
      have habs : |∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1)| ≤ 2 := by
        rw [hbalance]
        exact hJ
      exact (le_abs_self _).trans habs
    apply (le_div_iff₀ hcpos).2
    calc
      (b - a) * c = ∫ _t in a..b, c := by simp
      _ ≤ ∫ t in a..b, (φ t) ^ (p - 1) * (ψ t) ^ (q - 1) := hmono
      _ ≤ 2 := hIle
