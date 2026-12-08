import OMAStatements.S_mo_294677

open OMA.S_mo_294677
open scoped Matrix.Norms.Frobenius

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

lemma p294677_fro_sq (M : Mat3) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma p294677_sum_mul_le (δ E : Mat3) :
    ∑ i, ∑ j, δ i j * E i j ≤ ‖δ‖ * ‖E‖ := by
  have h1 : (∑ i, ∑ j, δ i j * E i j) ^ 2 ≤ (∑ i, ∑ j, δ i j ^ 2) * (∑ i, ∑ j, E i j ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => δ p.1 p.2) (fun p => E p.1 p.2)
    simpa [Fintype.sum_prod_type] using this
  rw [← p294677_fro_sq, ← p294677_fro_sq, ← mul_pow] at h1
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

noncomputable def Dm (γ : ℝ → Mat3) (t : ℝ) : Mat3 :=
  Matrix.of fun i j => deriv (fun s => γ s i j) t

lemma p294677_inv_eq (M : Mat3) (h : M.det = 1) : M⁻¹ = M.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

lemma p294677_cont_A (γ : ℝ → Mat3) (hγ : ∀ i j, ContDiff ℝ 1 (fun t => γ t i j))
    (hdet : ∀ t, (γ t).det = 1) : Continuous fun t => (γ t)⁻¹ * Dm γ t := by
  have hc : Continuous γ := continuous_pi fun i => continuous_pi fun j => (hγ i j).continuous
  have hD : Continuous (Dm γ) := continuous_pi fun i => continuous_pi fun j =>
    (hγ i j).continuous_deriv le_rfl
  rw [show (fun t => (γ t)⁻¹ * Dm γ t) = fun t => (γ t).adjugate * Dm γ t from by
    funext t; rw [p294677_inv_eq _ (hdet t)]]
  exact (hc.matrix_adjugate).matrix_mul hD

lemma p294677_hasDeriv (Y : Mat3) (γ : ℝ → Mat3) (hγ : ∀ i j, ContDiff ℝ 1 (fun t => γ t i j))
    (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => (Y * γ s) i j) ((Y * Dm γ t) i j) t := by
  have h : ∀ k, HasDerivAt (fun s => γ s k j) (Dm γ t k j) t := fun k =>
    ((hγ k j).differentiable one_ne_zero t).hasDerivAt
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (h k).const_mul (Y i k)

lemma p294677_log_growth (σ : ℝ) (hσ : |σ| = 1) (Y : Mat3) (hY : Y.det ≠ 0) (γ : ℝ → Mat3)
    (hγ : ∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) (hdet : ∀ t, (γ t).det = 1) :
    σ * (Real.log ‖Y * γ 1‖ - Real.log ‖Y * γ 0‖) ≤ ∫ t in (0 : ℝ)..1, ‖(γ t)⁻¹ * Dm γ t‖ := by
  have hnorm : ∀ t, 0 < ‖Y * γ t‖ := by
    intro t
    apply norm_pos_iff.2
    intro h0
    have : (Y * γ t).det = 0 := by rw [h0]; simp
    rw [Matrix.det_mul, hdet t, mul_one] at this
    exact hY this
  have hlog : ∀ t, Real.log ‖Y * γ t‖ = (1 / 2) * Real.log (∑ i, ∑ j, (Y * γ t) i j ^ 2) := by
    intro t
    rw [← p294677_fro_sq, Real.log_pow]
    push_cast
    ring
  have hSpos : ∀ t, 0 < ∑ i, ∑ j, (Y * γ t) i j ^ 2 := by
    intro t
    rw [← p294677_fro_sq]
    exact pow_pos (hnorm t) 2
  have hS : ∀ t, HasDerivAt (fun s => ∑ i, ∑ j, (Y * γ s) i j ^ 2)
      (∑ i, ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j) t := by
    intro t
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun i s => ∑ j, (Y * γ s) i j ^ 2)
      (A' := fun i => ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j) fun i _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
        (A := fun j s => (Y * γ s) i j ^ 2)
        (A' := fun j => 2 * (Y * γ t) i j * (Y * Dm γ t) i j) fun j _ => by
          have h2 := (p294677_hasDeriv Y γ hγ t i j).mul (p294677_hasDeriv Y γ hγ t i j)
          exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s => by simp [sq])
    exact this
  have hg : ∀ t, HasDerivAt (fun s => σ * ((1 / 2) * Real.log (∑ i, ∑ j, (Y * γ s) i j ^ 2)))
      (σ * ((1 / 2) * ((∑ i, ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j) /
        ∑ i, ∑ j, (Y * γ t) i j ^ 2))) t := fun t =>
    (((hS t).log (hSpos t).ne').const_mul (1 / 2)).const_mul σ
  have hA := p294677_cont_A γ hγ hdet
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (a := (0 : ℝ)) (b := 1) (g := fun s => σ * ((1 / 2) * Real.log (∑ i, ∑ j, (Y * γ s) i j ^ 2)))
    (g' := fun t => σ * ((1 / 2) * ((∑ i, ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j) /
        ∑ i, ∑ j, (Y * γ t) i j ^ 2)))
    (φ := fun t => ‖(γ t)⁻¹ * Dm γ t‖) zero_le_one
    (continuous_iff_continuousAt.2 (fun t => (hg t).continuousAt)).continuousOn
    (fun t _ => (hg t).hasDerivWithinAt)
    (hA.norm.integrableOn_Icc) (by
      intro t _
      have hd : Y * Dm γ t = (Y * γ t) * ((γ t)⁻¹ * Dm γ t) := by
        have hu : IsUnit (γ t).det := by rw [hdet t]; exact isUnit_one
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Y, Matrix.mul_nonsing_inv _ hu]
        simp
      have h1 := p294677_sum_mul_le (Y * γ t) (σ • (Y * Dm γ t))
      have h1' : σ * ∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j ≤
          ‖Y * γ t‖ * ‖Y * Dm γ t‖ := by
        have e1 : ∑ i, ∑ j, (Y * γ t) i j * (σ • (Y * Dm γ t)) i j =
            σ * ∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring
        rw [e1, norm_smul, Real.norm_eq_abs, hσ, one_mul] at h1
        exact h1
      have h2 : ‖Y * Dm γ t‖ ≤ ‖Y * γ t‖ * ‖(γ t)⁻¹ * Dm γ t‖ := by
        rw [hd]; exact Matrix.frobenius_norm_mul _ _
      have hpos := hnorm t
      have hsq : ∑ i, ∑ j, (Y * γ t) i j ^ 2 = ‖Y * γ t‖ ^ 2 := (p294677_fro_sq _).symm
      have hsum : ∑ i, ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j =
          2 * ∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      show σ * ((1 / 2) * ((∑ i, ∑ j, 2 * (Y * γ t) i j * (Y * Dm γ t) i j) /
        ∑ i, ∑ j, (Y * γ t) i j ^ 2)) ≤ ‖(γ t)⁻¹ * Dm γ t‖
      rw [hsum, hsq]
      have h3 : σ * ∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j ≤
          ‖Y * γ t‖ ^ 2 * ‖(γ t)⁻¹ * Dm γ t‖ := by
        calc _ ≤ ‖Y * γ t‖ * ‖Y * Dm γ t‖ := h1'
          _ ≤ ‖Y * γ t‖ * (‖Y * γ t‖ * ‖(γ t)⁻¹ * Dm γ t‖) := by gcongr
          _ = _ := by ring
      have h4 : 0 < ‖Y * γ t‖ ^ 2 := by positivity
      rw [show σ * ((1 / 2 : ℝ) * (2 * (∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j) /
          ‖Y * γ t‖ ^ 2)) =
        (σ * ∑ i, ∑ j, (Y * γ t) i j * (Y * Dm γ t) i j) / ‖Y * γ t‖ ^ 2 by ring]
      rw [div_le_iff₀ h4]
      exact h3.trans (le_of_eq (mul_comm _ _)))
  simp only [hlog 1, hlog 0]
  linarith [key]

lemma p294677_K (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 9))
    (hT : Function.Injective T) : ∃ K : ℝ, 0 < K ∧ ∀ M : Mat3, ‖M‖ ≤ K * ‖T M‖ := by
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
  refine ⟨K, by exact_mod_cast hK0, fun M => ?_⟩
  have := hK.le_mul_dist M 0
  simpa using this

lemma p294677_len_lower (σ : ℝ) (hσ : |σ| = 1) (T : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 9)) (K : ℝ)
    (hK : ∀ M : Mat3, ‖M‖ ≤ K * ‖T M‖) (Y : Mat3) (hY : Y.det ≠ 0) (γ : ℝ → Mat3)
    (hγ : ∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) (hdet : ∀ t, (γ t).det = 1) :
    σ * (Real.log ‖Y * γ 1‖ - Real.log ‖Y * γ 0‖) ≤ K * curveLength T γ := by
  refine (p294677_log_growth σ hσ Y hY γ hγ hdet).trans ?_
  have hA := p294677_cont_A γ hγ hdet
  have hTc : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hc : Continuous fun t => ‖T ((γ t)⁻¹ * Dm γ t)‖ := (hTc.comp hA).norm
  unfold curveLength
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (hA.norm.intervalIntegrable _ _)
    ((hc.const_smul K).intervalIntegrable _ _) fun t _ => ?_
  exact hK _

lemma p294677_entry_le (M : Mat3) (i j : Fin 3) : M i j ≤ ‖M‖ := by
  have h : M i j ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [p294677_fro_sq]
    calc M i j ^ 2 ≤ ∑ j', M i j' ^ 2 :=
          Finset.single_le_sum (f := fun j' => M i j' ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', M i' j' ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j', M i' j' ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' h (norm_nonneg _)).2

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro T hT ε hε C
  obtain ⟨K, hK0, hK⟩ := p294677_K T hT
  set E : Mat3 := !![0, 1, 0; 0, 0, 0; 0, 0, 0] with hE
  set n : ℝ := ‖T E‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set e' : ℝ := ε / (2 * (n + 1)) with he'
  have he'0 : 0 < e' := by positivity
  set r : ℝ := ‖(1 : Mat3)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 one_ne_zero
  set m : ℝ := r * Real.exp (K * |C| * ε) / e' with hm
  have hm0 : 0 < m := by positivity
  have hme : m * e' = r * Real.exp (K * |C| * ε) := by rw [hm]; field_simp
  have hxdet : (!![1, e', 0; 0, 1, 0; 0, 0, 1] : Mat3).det = 1 := by
    simp [Matrix.det_fin_three]
  have hydet : (!![1 / m, 0, 0; 0, 1, 0; 0, 0, m] : Mat3).det = 1 := by
    simp [Matrix.det_fin_three]
    field_simp
  refine ⟨⟨_, hxdet⟩, ⟨_, hydet⟩, ?_, ?_⟩
  · -- upper bound
    set γ0 : ℝ → Mat3 := fun t => !![1, (1 - t) * e', 0; 0, 1, 0; 0, 0, 1] with hγ0
    have hcd : ∀ i j, ContDiff ℝ 1 (fun t => γ0 t i j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hγ0] <;> fun_prop
    have hd0 : ∀ t, (γ0 t).det = 1 := by
      intro t; simp [hγ0, Matrix.det_fin_three]
    have hlen : curveLength T γ0 = e' * n := by
      have h1 : ∀ t, (γ0 t)⁻¹ * Matrix.of (fun i j => deriv (fun s => γ0 s i j) t) =
          (-e') • E := by
        intro t
        have hinv : (γ0 t)⁻¹ = !![1, -((1 - t) * e'), 0; 0, 1, 0; 0, 0, 1] := by
          apply Matrix.inv_eq_right_inv
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hγ0, Matrix.mul_apply, Fin.sum_univ_three]
        rw [hinv]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hγ0, hE, Matrix.mul_apply, Fin.sum_univ_three]
      unfold curveLength
      simp only [h1, map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos he'0]
      simp [hn]
    have hle : riemEDist T ⟨_, hxdet⟩ 1 ≤ ENNReal.ofReal (curveLength T γ0) := by
      refine iInf₂_le (f := fun (γ : ℝ → Mat3) (_ : (∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) ∧
        γ 0 = _ ∧ γ 1 = _ ∧ ∀ t, (γ t).det = 1) => ENNReal.ofReal (curveLength T γ))
        γ0 ⟨hcd, ?_, ?_, hd0⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hγ0]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hγ0]
    refine lt_of_le_of_lt hle ?_
    rw [hlen, ENNReal.ofReal_lt_ofReal_iff hε]
    have : e' * n < ε := by
      rw [he', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact this
  · -- lower bound
    refine le_iInf₂ fun γ hγ => ?_
    obtain ⟨hcd, h0, h1, hd⟩ := hγ
    refine ENNReal.ofReal_le_ofReal ?_
    set Y : Mat3 := !![m, 0, 0; 0, 1, 0; 0, 0, 1 / m] with hY
    have hYdet : Y.det ≠ 0 := by
      simp [hY, Matrix.det_fin_three, hm0.ne']
    have key := p294677_len_lower (-1) (by norm_num) T K hK Y hYdet γ hcd hd
    have h0' : γ 0 = !![1, e', 0; 0, 1, 0; 0, 0, 1] * !![1 / m, 0, 0; 0, 1, 0; 0, 0, m] := by
      rw [h0]; rfl
    have h1' : γ 1 = !![1 / m, 0, 0; 0, 1, 0; 0, 0, m] := by
      rw [h1]
    have e0 : Y * γ 1 = 1 := by
      rw [h1']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hY, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp
    have e1 : (Y * γ 0) 0 1 = m * e' := by
      rw [h0']
      simp [hY, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : m * e' ≤ ‖Y * γ 0‖ := e1 ▸ p294677_entry_le _ 0 1
    have h3 : Real.log (m * e') ≤ Real.log ‖Y * γ 0‖ :=
      Real.log_le_log (by positivity) h2
    rw [e0, ← hr] at key
    rw [hme, Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    have h5 : |C| * ε ≤ curveLength T γ := by
      have : K * (|C| * ε) ≤ K * curveLength T γ := by linarith
      exact le_of_mul_le_mul_left this hK0
    nlinarith [le_abs_self C, hε]
