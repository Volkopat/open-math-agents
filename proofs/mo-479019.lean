import OMAStatements.S_mo_479019

open OMA.S_mo_479019 Complex Real ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped UpperHalfPlane MatrixGroups Manifold

noncomputable section

def T3 (τ : ℂ) : ℂ := jacobiTheta τ
def T4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
def T2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

lemma exp_even_int (m : ℤ) (hm : Even m) : cexp ((m : ℂ) * (π * I)) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have := Complex.exp_int_mul_two_pi_mul_I k
  rw [← this]
  congr 1
  push_cast
  ring

lemma exp_eq_of (A B : ℂ) (m : ℤ) (hm : Even m) (h : A = B + (m : ℂ) * (π * I)) :
    cexp A = cexp B := by
  rw [h, Complex.exp_add, exp_even_int m hm, mul_one]

lemma T3_add_one (τ : ℂ) : T3 (τ + 1) = T4 τ := by
  unfold T3 T4
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine tsum_congr (fun n => ?_)
  simp only [jacobiTheta₂_term]
  exact exp_eq_of _ _ (n * (n - 1)) (Int.even_mul_pred_self n) (by push_cast; ring)

lemma T4_add_one (τ : ℂ) : T4 (τ + 1) = T3 τ := by
  unfold T3 T4
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine tsum_congr (fun n => ?_)
  simp only [jacobiTheta₂_term]
  exact exp_eq_of _ _ (n * (n + 1)) (Int.even_mul_succ_self n) (by push_cast; ring)

lemma T2_add_one (τ : ℂ) : T2 (τ + 1) = cexp (π * I / 4) * T2 τ := by
  unfold T2 jacobiTheta₂
  rw [← mul_assoc, mul_comm (cexp (π * I / 4)), mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  have : ∀ n : ℤ, jacobiTheta₂_term n ((τ + 1) / 2) (τ + 1) =
      jacobiTheta₂_term n (τ / 2) τ := by
    intro n
    simp only [jacobiTheta₂_term]
    exact exp_eq_of _ _ (n * (n + 1)) (Int.even_mul_succ_self n) (by push_cast; ring)
  simp_rw [this]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 3
  ring_nf

lemma T2_add_one_pow4 (τ : ℂ) : T2 (τ + 1) ^ 4 = - T2 τ ^ 4 := by
  rw [T2_add_one, mul_pow, ← Complex.exp_nat_mul]
  have : cexp (((4 : ℕ) : ℂ) * (π * I / 4)) = -1 := by
    rw [show ((4 : ℕ) : ℂ) * (π * I / 4) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [this]; ring

def sq2 (τ : ℂ) : ℂ := (-I * τ) ^ (1 / 2 : ℂ)

lemma sq2_ne (τ : ℂ) (hτ : 0 < τ.im) : sq2 τ ≠ 0 := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  unfold sq2
  rw [Ne, cpow_eq_zero_iff, not_and_or]
  exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0

lemma sq2_pow4 (τ : ℂ) : sq2 τ ^ 4 = - τ ^ 2 := by
  have h : sq2 τ ^ 2 = -I * τ := by
    unfold sq2
    rw [← Complex.cpow_nat_mul]
    norm_num
  calc sq2 τ ^ 4 = (sq2 τ ^ 2) ^ 2 := by ring
    _ = - τ ^ 2 := by rw [h]; ring_nf; rw [I_sq]; ring

lemma T3_S (τ : ℂ) (hτ : 0 < τ.im) : T3 (-1 / τ) = sq2 τ * T3 τ := by
  have h := jacobiTheta₂_functional_equation 0 τ
  have hs := sq2_ne τ hτ
  unfold T3
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]
  simp only [zero_div, mul_zero, zero_pow two_ne_zero, Complex.exp_zero, mul_one] at h
  unfold sq2 at hs ⊢
  rw [h, ← mul_assoc, mul_one_div_cancel hs, one_mul]

lemma T4_S (τ : ℂ) (hτ : 0 < τ.im) : T4 (-1 / τ) = sq2 τ * T2 τ := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have h := jacobiTheta₂_functional_equation (τ / 2) τ
  have hs := sq2_ne τ hτ
  have e1 : τ / 2 / τ = 1 / 2 := by field_simp
  have e2 : cexp (-π * I * (τ / 2) ^ 2 / τ) = cexp (-(π * I * τ / 4)) := by
    congr 1; field_simp; ring
  rw [e1, e2, Complex.exp_neg] at h
  change jacobiTheta₂ (τ / 2) τ = 1 / sq2 τ * _ * _ at h
  unfold T4 T2
  rw [h]
  have : cexp (π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
  field_simp

lemma T2_S (τ : ℂ) (hτ : 0 < τ.im) : T2 (-1 / τ) = sq2 τ * T4 τ := by
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have h := jacobiTheta₂_functional_equation (1 / 2) τ
  have hs := sq2_ne τ hτ
  have e2 : cexp (-π * I * (1 / 2) ^ 2 / τ) = cexp (π * I * (-1 / τ) / 4) := by
    congr 1; field_simp; norm_num
  have e3 : (-1 / τ) / 2 = -(1 / 2 / τ) := by field_simp
  rw [e2] at h
  change jacobiTheta₂ (1 / 2) τ = 1 / sq2 τ * _ * _ at h
  unfold T4 T2
  rw [h, e3, jacobiTheta₂_neg_left]
  have : cexp (π * I * (-1 / τ) / 4) ≠ 0 := Complex.exp_ne_zero _
  field_simp

lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div, inv_neg]

lemma coe_T_smul (z : ℍ) : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul]
  simp [add_comm]

lemma slash_inv_of (f : ℍ → ℂ) (hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z : ℂ) ^ 4 * f z)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z) (γ : SL(2, ℤ)) : f ∣[(4 : ℤ)] γ = f := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
  · ext z
    rw [SL_slash_apply, hS]
    rw [ModularGroup.denom_S]
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    simp only [zpow_neg]
    field_simp
  · ext z
    have hd : denom ModularGroup.T z = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.T]
    rw [SL_slash_apply, hT, hd]
    simp

def mkMF (f : ℍ → ℂ) (hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z : ℂ) ^ 4 * f z)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z) (hH : MDiff f) (hB : IsBoundedAtImInfty f) :
    ModularForm 𝒮ℒ 4 where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact slash_inv_of f hS hT γ
  holo' := hH
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_inv_of f hS hT γ]
    exact hB

lemma weight4_const (f : ModularForm 𝒮ℒ 4) (L : ℂ) (hL : Tendsto f atImInfty (𝓝 L)) (z : ℍ) :
    f z = L * E₄ z := by
  obtain ⟨c, hc⟩ : ∃ c, c • E₄ = f :=
    (finrank_eq_one_iff_of_nonzero' E₄ (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) _
  have h1 : (qExpansion 1 (f : ℍ → ℂ)).coeff 0 = L := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)]
    exact hL.limUnder_eq
  have h2 : qExpansion 1 (f : ℍ → ℂ) = c • qExpansion 1 (E₄ : ℍ → ℂ) := by
    rw [← hc]
    exact (ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E₄)
  rw [h2] at h1
  have h3 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at h1
  rw [h3, mul_one] at h1
  rw [← hc, h1]
  rfl

def F1 (τ : ℂ) : ℂ := (T2 τ ^ 4) ^ 2 + (T4 τ ^ 4) ^ 2 + (T3 τ ^ 4) ^ 2
def F2 (τ : ℂ) : ℂ := (T3 τ ^ 4 - T2 τ ^ 4 - T4 τ ^ 4) ^ 2

lemma T3_S4 (z : ℍ) : T3 (-1 / z) ^ 4 = -(z : ℂ) ^ 2 * T3 z ^ 4 := by
  rw [T3_S z z.im_pos, mul_pow, sq2_pow4]

lemma T4_S4 (z : ℍ) : T4 (-1 / z) ^ 4 = -(z : ℂ) ^ 2 * T2 z ^ 4 := by
  rw [T4_S z z.im_pos, mul_pow, sq2_pow4]

lemma T2_S4 (z : ℍ) : T2 (-1 / z) ^ 4 = -(z : ℂ) ^ 2 * T4 z ^ 4 := by
  rw [T2_S z z.im_pos, mul_pow, sq2_pow4]

lemma F1_S (z : ℍ) : F1 ((ModularGroup.S • z : ℍ) : ℂ) = (z : ℂ) ^ 4 * F1 z := by
  rw [coe_S_smul]
  unfold F1
  rw [T3_S4, T4_S4, T2_S4]; ring

lemma F2_S (z : ℍ) : F2 ((ModularGroup.S • z : ℍ) : ℂ) = (z : ℂ) ^ 4 * F2 z := by
  rw [coe_S_smul]
  unfold F2
  rw [T3_S4, T4_S4, T2_S4]; ring

lemma F1_T (z : ℍ) : F1 ((ModularGroup.T • z : ℍ) : ℂ) = F1 z := by
  rw [coe_T_smul]
  unfold F1
  rw [T3_add_one, T4_add_one, T2_add_one_pow4]; ring

lemma F2_T (z : ℍ) : F2 ((ModularGroup.T • z : ℍ) : ℂ) = F2 z := by
  rw [coe_T_smul]
  unfold F2
  rw [T3_add_one, T4_add_one, T2_add_one_pow4]; ring

lemma T3_diff (τ : ℂ) (h : 0 < τ.im) : DifferentiableAt ℂ T3 τ := differentiableAt_jacobiTheta h

lemma T4_diff (τ : ℂ) (h : 0 < τ.im) : DifferentiableAt ℂ T4 τ :=
  differentiableAt_jacobiTheta₂_snd (1 / 2) h

lemma T2_diff (τ : ℂ) (h : 0 < τ.im) : DifferentiableAt ℂ T2 τ := by
  have hF : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (τ / 2, τ) :=
    (hasFDerivAt_jacobiTheta₂ (τ / 2) h).differentiableAt
  have hc : DifferentiableAt ℂ (fun w : ℂ => (w / 2, w)) τ := by fun_prop
  have hF' : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
      ((fun w : ℂ => (w / 2, w)) τ) := hF
  have := DifferentiableAt.comp (f := fun w : ℂ => (w / 2, w)) τ hF' hc
  unfold T2
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => cexp (π * I * w / 4)) τ).mul this

lemma tendsto_im : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap

lemma tendsto_T3 : Tendsto (fun z : ℍ => T3 z) atImInfty (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => 2 / (1 - rexp (-π * y)) * rexp (-π * y)) atTop (𝓝 0) := by
    have he : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [pi_pos]))
    have := (tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_const_nhds.sub he) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using this.mul he
  have h2 := h1.comp tendsto_im
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h2
  filter_upwards with z
  exact norm_jacobiTheta_sub_one_le z.im_pos

lemma tendsto_T4 : Tendsto (fun z : ℍ => T4 z) atImInfty (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => 2 / (1 - rexp (-π * y)) * rexp (-π * y)) atTop (𝓝 0) := by
    have he : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [pi_pos]))
    have := (tendsto_const_nhds (x := (2 : ℝ))).div (tendsto_const_nhds.sub he)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using this.mul he
  have h2 := h1.comp tendsto_im
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h2
  filter_upwards with z
  have := norm_jacobiTheta_sub_one_le (τ := (z : ℂ) + 1) (by simpa using z.im_pos)
  rw [← T3_add_one] at *
  simpa [T3] using this

lemma summable_u : Summable (fun n : ℤ => rexp (-π * ((n : ℝ) ^ 2 + n))) := by
  have h := ((summable_jacobiTheta₂_term_iff (I / 2) I).mpr (by simp)).norm
  convert h using 2 with n
  rw [norm_jacobiTheta₂_term]
  simp
  ring_nf

lemma nsq_nonneg (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    positivity
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith

lemma norm_T2_le (z : ℍ) (hz : 1 ≤ z.im) :
    ‖T2 z‖ ≤ rexp (-π / 4 * z.im) * ∑' n : ℤ, rexp (-π * ((n : ℝ) ^ 2 + n)) := by
  unfold T2
  rw [norm_mul]
  have e1 : ‖cexp (π * I * z / 4)‖ = rexp (-π / 4 * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [e1]
  gcongr
  have hn : ∀ n : ℤ, ‖jacobiTheta₂_term n ((z : ℂ) / 2) z‖ ≤ rexp (-π * ((n : ℝ) ^ 2 + n)) := by
    intro n
    rw [norm_jacobiTheta₂_term, Real.exp_le_exp]
    simp
    have := nsq_nonneg n
    nlinarith [pi_pos, mul_nonneg pi_pos.le this]
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂_term n ((z : ℂ) / 2) z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn summable_u
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hn summable_u)

lemma tendsto_T2 : Tendsto (fun z : ℍ => T2 z) atImInfty (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => rexp (-π / 4 * y) * ∑' n : ℤ, rexp (-π * ((n : ℝ) ^ 2 + n)))
      atTop (𝓝 0) := by
    have he : Tendsto (fun y : ℝ => rexp (-π / 4 * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith [pi_pos]))
    have := he.mul_const (∑' n : ℤ, rexp (-π * ((n : ℝ) ^ 2 + n)))
    rwa [zero_mul] at this
  have h2 := h1.comp tendsto_im
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [(atImInfty_mem _).mpr ⟨1, fun z hz => hz⟩] with z hz
  exact norm_T2_le z hz

lemma F1_diff (τ : ℂ) (h : 0 < τ.im) : DifferentiableAt ℂ F1 τ := by
  have h2 := T2_diff τ h
  have h3 := T3_diff τ h
  have h4 := T4_diff τ h
  unfold F1
  exact (((h2.pow 4).pow 2).add ((h4.pow 4).pow 2)).add ((h3.pow 4).pow 2)

lemma F2_diff (τ : ℂ) (h : 0 < τ.im) : DifferentiableAt ℂ F2 τ := by
  have h2 := T2_diff τ h
  have h3 := T3_diff τ h
  have h4 := T4_diff τ h
  unfold F2
  exact (((h3.pow 4).sub (h2.pow 4)).sub (h4.pow 4)).pow 2

lemma F1_mdiff : MDiff (fun z : ℍ => F1 z) :=
  fun τ => (F1_diff τ τ.2).mdifferentiableAt.comp τ τ.mdifferentiable_coe

lemma F2_mdiff : MDiff (fun z : ℍ => F2 z) :=
  fun τ => (F2_diff τ τ.2).mdifferentiableAt.comp τ τ.mdifferentiable_coe

lemma tendsto_F1 : Tendsto (fun z : ℍ => F1 z) atImInfty (𝓝 2) := by
  have := (((tendsto_T2.pow 4).pow 2).add ((tendsto_T4.pow 4).pow 2)).add
    ((tendsto_T3.pow 4).pow 2)
  simpa [F1, one_add_one_eq_two] using this

lemma tendsto_F2 : Tendsto (fun z : ℍ => F2 z) atImInfty (𝓝 0) := by
  have := (((tendsto_T3.pow 4).sub (tendsto_T2.pow 4)).sub (tendsto_T4.pow 4)).pow 2
  simpa [F2] using this

def F1MF : ModularForm 𝒮ℒ 4 :=
  mkMF (fun z : ℍ => F1 z) F1_S F1_T F1_mdiff (tendsto_F1.isBigO_one ℝ)

def F2MF : ModularForm 𝒮ℒ 4 :=
  mkMF (fun z : ℍ => F2 z) F2_S F2_T F2_mdiff (tendsto_F2.isBigO_one ℝ)

lemma F1_eq (z : ℍ) : F1 z = 2 * E₄ z :=
  weight4_const F1MF 2 tendsto_F1 z

lemma F2_eq (z : ℍ) : F2 z = 0 := by
  have h := weight4_const F2MF 0 tendsto_F2 z
  rw [zero_mul] at h
  exact h

lemma jacobi_identity (z : ℍ) : T3 z ^ 4 = T2 z ^ 4 + T4 z ^ 4 := by
  have h := F2_eq z
  unfold F2 at h
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h
  linear_combination this

lemma E4_theta (z : ℍ) : E₄ z = T3 z ^ 8 - T3 z ^ 4 * T2 z ^ 4 + T2 z ^ 8 := by
  have h1 := F1_eq z
  have h2 := jacobi_identity z
  unfold F1 at h1
  have h3 : T4 z ^ 4 = T3 z ^ 4 - T2 z ^ 4 := by linear_combination -h2
  rw [h3] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma E4_lambert (z : ℍ) : E₄ z = 1 + 240 * ∑' n : ℕ+,
    (n : ℂ) ^ 3 * cexp (2 * π * I * z) ^ (n : ℕ) / (1 - cexp (2 * π * I * z) ^ (n : ℕ)) := by
  have h := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ z
  have hb : (bernoulli 4 : ℚ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  have hr : ‖cexp (2 * π * I * z)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  rw [tsum_pow_div_one_sub_eq_tsum_sigma hr 3]
  simp only [zpow_natCast] at h
  rw [show E₄ z = ModularForm.E (by norm_num : 3 ≤ 4) z from rfl, h, hb]
  norm_num

lemma T3_real (q : ℝ) (hq : 0 < q) (τ : ℂ) (hτ : τ = I * ((-Real.log q / π : ℝ) : ℂ)) :
    T3 τ = ((theta3 q : ℝ) : ℂ) := by
  unfold T3 jacobiTheta theta3
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq, Complex.ofReal_exp, hτ]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  linear_combination (-(n : ℂ) ^ 2 * (Real.log q : ℂ)) * Complex.I_sq

lemma T2_real (q : ℝ) (hq : 0 < q) (τ : ℂ) (hτ : τ = I * ((-Real.log q / π : ℝ) : ℂ)) :
    T2 τ = ((theta2 q : ℝ) : ℂ) := by
  unfold T2 jacobiTheta₂ theta2
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [jacobiTheta₂_term, ← Complex.exp_add, Real.rpow_def_of_pos hq, Complex.ofReal_exp, hτ]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  linear_combination (-(((n : ℂ) + 1 / 2) ^ 2) * (Real.log q : ℂ) * 16) * Complex.I_sq

lemma term_eq (q : ℝ) (hq : 0 < q) (τ : ℂ) (hτ : τ = I * ((-Real.log q / π : ℝ) : ℂ)) (n : ℤ) :
    jacobiTheta₂_term n 0 τ = ((q ^ (n ^ 2) : ℝ) : ℂ) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq, Complex.ofReal_exp, hτ, jacobiTheta₂_term]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  linear_combination (-(n : ℂ) ^ 2 * (Real.log q : ℂ)) * Complex.I_sq

lemma summable_theta3 (q : ℝ) (hq : 0 < q) (τ : ℂ) (hτ : τ = I * ((-Real.log q / π : ℝ) : ℂ))
    (him : 0 < τ.im) : Summable (fun n : ℤ => q ^ (n ^ 2)) := by
  have h := (summable_jacobiTheta₂_term_iff 0 τ).mpr him
  simp_rw [term_eq q hq τ hτ] at h
  exact Complex.summable_ofReal.mp h

lemma E4_real (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    theta3 q ^ 8 - theta3 q ^ 4 * theta2 q ^ 4 + theta2 q ^ 8 =
      1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) := by
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hy : 0 < -Real.log q / π := div_pos (by linarith) pi_pos
  let z : ℍ := ⟨I * ((-Real.log q / π : ℝ) : ℂ), by simpa using hy⟩
  have hz : (z : ℂ) = I * ((-Real.log q / π : ℝ) : ℂ) := rfl
  have h3 := T3_real q hq0 z hz
  have h2 := T2_real q hq0 z hz
  have hE := E4_theta z
  rw [E4_lambert z] at hE
  have hr : cexp (2 * π * I * z) = ((q ^ 2 : ℝ) : ℂ) := by
    rw [hz]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have : 2 * (π : ℂ) * I * (I * ((-Real.log q / π : ℝ) : ℂ)) = ((2 * Real.log q : ℝ) : ℂ) := by
      push_cast
      field_simp
      linear_combination (-(Real.log q : ℂ)) * Complex.I_sq
    rw [this, ← Complex.ofReal_exp, show 2 * Real.log q = Real.log q + Real.log q by ring,
      Real.exp_add, Real.exp_log hq0]
    push_cast
    ring
  have hs : ∑' n : ℕ+, (n : ℂ) ^ 3 * ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ) /
      (1 - ((q ^ 2 : ℝ) : ℂ) ^ (n : ℕ)) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 3 * ((q ^ 2 : ℝ) : ℂ) ^ (n + 1) /
        (1 - ((q ^ 2 : ℝ) : ℂ) ^ (n + 1)) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ 3 * ((q ^ 2 : ℝ) : ℂ) ^ n /
      (1 - ((q ^ 2 : ℝ) : ℂ) ^ n))
  rw [hr, h3, h2, hs] at hE
  have hterm : ∀ n : ℕ, ((((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) : ℝ) :
      ℂ) = ((n + 1 : ℕ) : ℂ) ^ 3 * ((q ^ 2 : ℝ) : ℂ) ^ (n + 1) /
        (1 - ((q ^ 2 : ℝ) : ℂ) ^ (n + 1)) := by
    intro n
    push_cast
    rw [pow_mul]
  have hcast : ((1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) /
      (1 - q ^ (2 * (n + 1))) : ℝ) : ℂ) = 1 + 240 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 3 *
        ((q ^ 2 : ℝ) : ℂ) ^ (n + 1) / (1 - ((q ^ 2 : ℝ) : ℂ) ^ (n + 1)) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_tsum]
    simp_rw [hterm]
    norm_num
  have hE' : ((theta3 q ^ 8 - theta3 q ^ 4 * theta2 q ^ 4 + theta2 q ^ 8 : ℝ) : ℂ) =
      ((1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) :
        ℝ) : ℂ) := by
    rw [hcast, hE]
    push_cast
    ring
  exact_mod_cast hE'

lemma theta3_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < theta3 q := by
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hy : 0 < -Real.log q / π := div_pos (by linarith) pi_pos
  have hs := summable_theta3 q hq0 (I * ((-Real.log q / π : ℝ) : ℂ)) rfl (by simpa using hy)
  have := hs.le_tsum 0 (fun j _ => zpow_nonneg hq0.le _)
  unfold theta3
  simp at this
  linarith

end

theorem OMA.solution : type_of% @OMA.S_mo_479019.main := by
  intro q hq0 hq1
  have h := E4_real q hq0 hq1
  have hne : theta3 q ≠ 0 := (theta3_pos q hq0 hq1).ne'
  have : theta3 q ^ 8 * (1 - kSq q + kSq q ^ 2) =
      theta3 q ^ 8 - theta3 q ^ 4 * theta2 q ^ 4 + theta2 q ^ 8 := by
    unfold kSq
    field_simp
  rw [this]
  exact h
