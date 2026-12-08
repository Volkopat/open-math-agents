import OMAStatements.S_mo_167476

open OMA.S_mo_167476
open MeasureTheory ProbabilityTheory
open scoped NNReal Real

lemma prod_gauss (s v : ℝ≥0) (hs : 0 < s) (hv : 0 < v) (x w : ℝ) :
    gaussianPDFReal 0 s x * gaussianPDFReal 0 v (w - x) =
      gaussianPDFReal 0 (s + v) w * gaussianPDFReal (s * w / (s + v)) (s * v / (s + v)) x := by
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have hV : (0 : ℝ) < v := by exact_mod_cast hv
  simp only [gaussianPDFReal]
  push_cast
  have hc : (√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹ =
      (√(2 * π * ((s : ℝ) + v)))⁻¹ * (√(2 * π * ((s : ℝ) * v / (s + v))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have he : Real.exp (-(x - 0) ^ 2 / (2 * (s : ℝ))) * Real.exp (-(w - x - 0) ^ 2 / (2 * (v : ℝ))) =
      Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + v))) *
        Real.exp (-(x - (s : ℝ) * w / (s + v)) ^ 2 / (2 * ((s : ℝ) * v / (s + v)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc _ = ((√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹) *
        (Real.exp (-(x - 0) ^ 2 / (2 * (s : ℝ))) * Real.exp (-(w - x - 0) ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = ((√(2 * π * ((s : ℝ) + v)))⁻¹ * (√(2 * π * ((s : ℝ) * v / (s + v))))⁻¹) *
        (Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + v))) *
        Real.exp (-(x - (s : ℝ) * w / (s + v)) ^ 2 / (2 * ((s : ℝ) * v / (s + v))))) := by
      rw [hc, he]
    _ = _ := by ring

lemma fW_eq (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) :
    fW s u = gaussianPDFReal 0 (s + u) := by
  funext w
  unfold fW
  have h : ∀ x, gaussianPDFReal 0 s x * gaussianPDFReal 0 u (w - x) =
      gaussianPDFReal 0 (s + u) w * gaussianPDFReal (s * w / (s + u)) (s * u / (s + u)) x :=
    fun x => prod_gauss s u hs hu x w
  simp_rw [h]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity)]
  simp

lemma sq_gauss (u : ℝ≥0) (hu : 0 < u) (t : ℝ) :
    gaussianPDFReal 0 u t ^ 2 = (2 * √(π * u))⁻¹ * gaussianPDFReal 0 (u / 2) t := by
  have hU : (0 : ℝ) < u := by exact_mod_cast hu
  simp only [gaussianPDFReal]
  push_cast
  have h1 : √(2 * π * ((u : ℝ) / 2)) = √(π * u) := by
    congr 1; ring
  rw [h1, mul_pow, ← Real.exp_nat_mul]
  have h2 : (√(2 * π * (u : ℝ)))⁻¹ ^ 2 = (2 * √(π * u))⁻¹ * (√(π * u))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity), ← mul_inv]
    congr 1
    have : √(π * u) * √(π * u) = π * u := Real.mul_self_sqrt (by positivity)
    nlinarith [this]
  rw [h2]
  have h3 : ((2 : ℕ) : ℝ) * (-(t - 0) ^ 2 / (2 * (u : ℝ))) = -(t - 0) ^ 2 / (2 * ((u : ℝ) / 2)) := by
    push_cast
    field_simp
  rw [h3]
  ring

lemma T_eq (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) (x w : ℝ) :
    kern s u x w ^ 2 * gaussianPDFReal 0 s x * fW s u w =
      (2 * √(π * u))⁻¹ * (gaussianPDFReal 0 (s + u / 2) w / gaussianPDFReal 0 (s + u) w) *
        gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x := by
  have hW := fW_eq s u hs hu
  have hpos : 0 < gaussianPDFReal 0 (s + u) w := gaussianPDFReal_pos _ _ _ (by positivity)
  have hp := prod_gauss s (u / 2) hs (by positivity) x w
  unfold kern
  rw [hW, div_pow, sq_gauss u hu]
  calc _ = (2 * √(π * u))⁻¹ *
        (gaussianPDFReal 0 s x * gaussianPDFReal 0 (u / 2) (w - x)) / gaussianPDFReal 0 (s + u) w := by
        field_simp
    _ = _ := by rw [hp]; push_cast; ring

lemma R_eq (s u : ℝ≥0) (hs : 0 < s) (hu : 0 < u) (w : ℝ) :
    (2 * √(π * u))⁻¹ * (gaussianPDFReal 0 (s + u / 2) w / gaussianPDFReal 0 (s + u) w) =
      (1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w := by
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have hU : (0 : ℝ) < u := by exact_mod_cast hu
  simp only [gaussianPDFReal]
  push_cast
  have hcst : (2 * √(π * (u : ℝ)))⁻¹ * (√(2 * π * ((s : ℝ) + u / 2)))⁻¹ *
      √(2 * π * ((s : ℝ) + u)) =
      (1 + (s : ℝ) / u) * (√(2 * π * (((2 * (s : ℝ) + u) * (s + u)) / u)))⁻¹ := by
    have hl : 0 ≤ (2 * √(π * (u : ℝ)))⁻¹ * (√(2 * π * ((s : ℝ) + u / 2)))⁻¹ *
      √(2 * π * ((s : ℝ) + u)) := by positivity
    have hr : 0 ≤ (1 + (s : ℝ) / u) * (√(2 * π * (((2 * (s : ℝ) + u) * (s + u)) / u)))⁻¹ := by
      positivity
    refine (sq_eq_sq₀ hl hr).mp ?_
    simp only [mul_pow, inv_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hexp : -(w - 0) ^ 2 / (2 * ((s : ℝ) + u / 2)) - -(w - 0) ^ 2 / (2 * ((s : ℝ) + u)) =
      -(w - 0) ^ 2 / (2 * (((2 * (s : ℝ) + u) * (s + u)) / u)) := by
    field_simp
    ring
  have hE : Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + u / 2))) /
      Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + u))) =
      Real.exp (-(w - 0) ^ 2 / (2 * (((2 * (s : ℝ) + u) * (s + u)) / u))) := by
    rw [← Real.exp_sub, hexp]
  have hq : √(2 * π * ((s : ℝ) + u)) ≠ 0 := by positivity
  calc _ = ((2 * √(π * (u : ℝ)))⁻¹ * (√(2 * π * ((s : ℝ) + u / 2)))⁻¹ *
        √(2 * π * ((s : ℝ) + u))) * (Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + u / 2))) /
      Real.exp (-(w - 0) ^ 2 / (2 * ((s : ℝ) + u)))) := by
        field_simp
    _ = _ := by rw [hcst, hE]; ring

theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro s u hs hu
  have hfun : (fun p : ℝ × ℝ => kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 * fW s u p.2) =
      fun p : ℝ × ℝ => ((1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) p.2) *
        gaussianPDFReal (s * p.2 / (s + u / 2)) (s * (u / 2) / (s + u / 2)) p.1 := by
    funext p
    rw [T_eq s u hs hu, R_eq s u hs hu]
  rw [hfun]
  have hm : Measurable (fun p : ℝ × ℝ => ((1 + (s : ℝ) / u) *
      gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) p.2) *
        gaussianPDFReal (s * p.2 / (s + u / 2)) (s * (u / 2) / (s + u / 2)) p.1) := by
    simp only [gaussianPDFReal]
    fun_prop
  have hne : (s * (u / 2) / (s + u / 2) : ℝ≥0) ≠ 0 := by positivity
  have key : ∀ w : ℝ, ∫ x : ℝ, ((1 + (s : ℝ) / u) *
      gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w) *
        gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x =
      (1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w := by
    intro w
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hne, mul_one]
  have key2 : ∀ w : ℝ, ∫ x : ℝ, ‖((1 + (s : ℝ) / u) *
      gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w) *
        gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x‖ =
      (1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w := by
    intro w
    have h0 : ∀ x : ℝ, ‖((1 + (s : ℝ) / u) *
      gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w) *
        gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x‖ =
        ((1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w) *
        gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x := by
      intro x
      apply Real.norm_of_nonneg
      have := gaussianPDFReal_nonneg 0 ((2 * s + u) * (s + u) / u) w
      have := gaussianPDFReal_nonneg (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2)) x
      positivity
    simp_rw [h0]
    exact key w
  have hint : Integrable (fun p : ℝ × ℝ => ((1 + (s : ℝ) / u) *
      gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) p.2) *
        gaussianPDFReal (s * p.2 / (s + u / 2)) (s * (u / 2) / (s + u / 2)) p.1) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff' (by rw [← Measure.volume_eq_prod]; exact hm.aestronglyMeasurable)]
    refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · exact (integrable_gaussianPDFReal (s * w / (s + u / 2)) (s * (u / 2) / (s + u / 2))).const_mul
        ((1 + (s : ℝ) / u) * gaussianPDFReal 0 ((2 * s + u) * (s + u) / u) w)
    · simp_rw [key2]
      exact (integrable_gaussianPDFReal _ _).const_mul _
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  simp_rw [key]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]
