import OMAStatements.S_mo_221602

open MeasureTheory Complex OMA.S_mo_221602
open scoped FourierTransform

lemma mo221602_inner (a x : ℝ) (ha : 0 ≤ a) (hx : x ≠ 0) :
    ∫ w in Set.Icc (-a) a, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))
      = ((Real.sin (2 * Real.pi * a * x) / (Real.pi * x) : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hc : (-(2 * (Real.pi : ℂ) * Complex.I * x)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    simp [Complex.I_ne_zero, *]
  have h1 : ∀ w : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x))
      = Complex.exp ((-(2 * (Real.pi : ℂ) * Complex.I * x)) * w) := by
    intro w; congr 1; ring
  simp_rw [h1]
  rw [integral_exp_mul_complex hc]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have e1 : Complex.exp ((-(2 * (Real.pi : ℂ) * Complex.I * x)) * a)
      = Complex.exp (-((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have e2 : Complex.exp ((-(2 * (Real.pi : ℂ) * Complex.I * x)) * (-a))
      = Complex.exp (((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [Complex.ofReal_neg, e1, e2, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hc hf hF T hT
  set a : ℝ := T / (2 * Real.pi) with ha_def
  have ha : 0 ≤ a := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hTa : 2 * Real.pi * a = T := by rw [ha_def]; field_simp
  set F : ℝ → ℂ := fun w => ∫ x : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x
    with hFdef
  have hint : Integrable (Function.uncurry fun (w x : ℝ) =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x)
      ((volume.restrict (Set.Icc (-a) a)).prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Set.Icc (-a) a)) :=
      integrable_const _
    have hb := h1.norm.mul_prod hf.norm
    refine hb.mono ?_ ?_
    · have hcont : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2)) := by fun_prop
      exact hcont.aestronglyMeasurable.mul hf.1.comp_snd
    · filter_upwards with p
      have h2 : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      show ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2)) * f p.2‖
        ≤ ‖‖(1:ℝ)‖ * ‖f p.2‖‖
      rw [norm_mul, h2]
      simp
  have swap := integral_integral_swap hint
  have hae : ∀ x : ℝ, x ≠ 0 →
      (∫ w in Set.Icc (-a) a, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x)
        = (1 / (Real.pi : ℂ)) * (((Real.sin (T * x) / x : ℝ) : ℂ) * f x) := by
    intro x hx
    rw [integral_mul_const, mo221602_inner a x ha hx, hTa]
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    push_cast
    field_simp
  have hne : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by
    have := Set.Countable.ae_notMem (Set.countable_singleton (0:ℝ)) (volume : Measure ℝ)
    filter_upwards [this] with x hx
    simpa using hx
  have hL : ∫ x : ℝ, ∫ w in Set.Icc (-a) a,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x
      = (1 / (Real.pi : ℂ)) * ∫ x : ℝ, ((Real.sin (T * x) / x : ℝ) : ℂ) * f x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hne] with x hx
    exact hae x hx
  have hFT : 𝓕 f = F := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [hFdef, smul_eq_mul]
    congr 1
    funext x
    congr 2
    push_cast
    ring
  have hinv : f 0 = ∫ w, F w := by
    have h := hf.fourierInv_fourier_eq (by rw [hFT]; exact hF) hc.continuousAt (v := 0)
    rw [Real.fourierInv_eq, hFT] at h
    simpa using h.symm
  have hset : {w : ℝ | a < |w|} = (Set.Icc (-a) a)ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, lt_abs]
    constructor
    · rintro (h | h)
      · right; exact h
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; exact h
  have hsplit := integral_add_compl (measurableSet_Icc (a := -a) (b := a)) hF
  rw [← hL, hset]
  change _ = f 0 - ∫ w in (Set.Icc (-a) a)ᶜ, F w
  rw [← swap, hinv]
  linear_combination hsplit
