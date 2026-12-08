import OMAStatements.S_mo_451877

open OMA.S_mo_451877 MeasureTheory

section aux

variable {d : ℕ}

lemma kernel_pos (m σ : ℝ) (hσ : 0 < σ) (x0 y : EuclideanSpace ℝ (Fin d)) :
    0 < kernel d m σ x0 y := by
  unfold kernel
  have : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  positivity

lemma kernel_continuous (m σ : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    Continuous (kernel d m σ x0) := by
  unfold kernel
  fun_prop

lemma kernel_continuous' (m σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x0 => kernel d m σ x0 y) := by
  unfold kernel
  fun_prop

lemma kernel_hasFDerivAt (m σ : ℝ) (x0 y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kernel d m σ x0)
      ((-(kernel d m σ x0 y) / σ ^ 2) • innerSL ℝ (y - m • x0)) y := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y - m • x0‖ ^ 2)
      (2 • (innerSL ℝ (y - m • x0)).comp (ContinuousLinearMap.id ℝ _)) y :=
    ((hasFDerivAt_id y).sub_const (m • x0)).norm_sq
  have hfun : kernel d m σ x0 = fun y => (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp ((-1 / (2 * σ ^ 2)) * ‖y - m • x0‖ ^ 2) := by
    funext y
    unfold kernel
    congr 2
    ring
  have h3 := (h1.const_mul (-1 / (2 * σ ^ 2))).exp.const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))
  rw [hfun]
  refine h3.congr_fderiv ?_
  ext z
  simp
  ring

lemma r_exp_le (σ : ℝ) (hσ : 0 < σ) (r : ℝ) (_hr : 0 ≤ r) :
    r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) ≤ σ := by
  have h1 := Real.add_one_le_exp (r ^ 2 / (2 * σ ^ 2))
  have h2 : r ≤ σ * Real.exp (r ^ 2 / (2 * σ ^ 2)) := by
    have : r ≤ σ * (r ^ 2 / (2 * σ ^ 2) + 1) := by
      have e : σ * (r ^ 2 / (2 * σ ^ 2) + 1) = (r ^ 2 + 2 * σ ^ 2) / (2 * σ) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r - σ)]
    exact this.trans (mul_le_mul_of_nonneg_left h1 hσ.le)
  have e2 : Real.exp (-r ^ 2 / (2 * σ ^ 2)) = (Real.exp (r ^ 2 / (2 * σ ^ 2)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2

lemma kernel_deriv_bound (m σ : ℝ) (hσ : 0 < σ) (x0 y : EuclideanSpace ℝ (Fin d)) :
    ‖(-(kernel d m σ x0 y) / σ ^ 2) • innerSL ℝ (y - m • x0)‖ ≤
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * σ / σ ^ 2 := by
  have hk := kernel_pos m σ hσ x0 y
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hk,
    abs_of_pos (by positivity : (0:ℝ) < σ ^ 2)]
  have := r_exp_le σ hσ ‖y - m • x0‖ (norm_nonneg _)
  have hc : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by positivity
  unfold kernel
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  calc (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2)) *
        ‖y - m • x0‖
      = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        (‖y - m • x0‖ * Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le

lemma kernel_integrable (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (m σ : ℝ) (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x0 => kernel d m σ x0 y) μ := by
  refine Integrable.of_bound (kernel_continuous' m σ y).aestronglyMeasurable
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun x0 => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos m σ hσ x0 y)]
  unfold kernel
  have hc : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by positivity
  have : Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖y - m • x0‖ ^ 2 / (2 * σ ^ 2) := by positivity
    rw [neg_div]; linarith
  nlinarith

lemma marginal_hasFDerivAt (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (m σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (marginal d μ m σ)
      (∫ x0, (-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0) ∂μ) x := by
  unfold marginal
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (Filter.univ_mem)
    (Filter.Eventually.of_forall fun y => (kernel_continuous' m σ y).aestronglyMeasurable)
    (kernel_integrable μ m σ hσ x) ?_
    (ae_of_all _ fun x0 y _ => kernel_deriv_bound m σ hσ x0 y)
    (integrable_const _) (ae_of_all _ fun x0 y _ => kernel_hasFDerivAt m σ x0 y)
  have : Continuous (fun x0 : EuclideanSpace ℝ (Fin d) =>
      (-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0)) := by
    have hk : Continuous (fun x0 : EuclideanSpace ℝ (Fin d) => kernel d m σ x0 x) :=
      kernel_continuous' m σ x
    have : Continuous (fun x0 : EuclideanSpace ℝ (Fin d) => innerSL ℝ (x - m • x0)) := by
      fun_prop
    exact (hk.neg.div_const _).smul this
  exact this.aestronglyMeasurable

lemma marginal_pos (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (m σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < marginal d μ m σ x := by
  unfold marginal
  rw [integral_pos_iff_support_of_nonneg (fun x0 => (kernel_pos m σ hσ x0 x).le)
    (kernel_integrable μ m σ hσ x)]
  have : Function.support (fun x0 => kernel d m σ x0 x) = Set.univ := by
    ext x0
    simp [(kernel_pos m σ hσ x0 x).ne']
  rw [this]
  simp

end aux

theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro d μ _ m σ hσ x
  refine ⟨marginal_pos μ m σ hσ x, ?_⟩
  have hp := marginal_pos μ m σ hσ x
  have hD := (marginal_hasFDerivAt μ m σ hσ x).log hp.ne'
  have hDk : ∀ x0, HasFDerivAt (fun y => Real.log (kernel d m σ x0 y))
      ((kernel d m σ x0 x)⁻¹ • ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0))) x :=
    fun x0 => (kernel_hasFDerivAt m σ x0 x).log (kernel_pos m σ hσ x0 x).ne'
  simp only [gradient, hD.fderiv, (hDk _).fderiv]
  set L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm with hLdef
  have key : ∀ x0, (kernel d m σ x0 x / marginal d μ m σ x) •
      L ((kernel d m σ x0 x)⁻¹ • ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0)))
      = L ((marginal d μ m σ x)⁻¹ • ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0))) := by
    intro x0
    have hk := (kernel_pos m σ hσ x0 x).ne'
    simp only [map_smul, smul_smul]
    congr 1
    field_simp
  simp only [key]
  have hc := ContinuousLinearEquiv.integral_comp_comm
    (μ := μ) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
    (fun x0 => (marginal d μ m σ x)⁻¹ • ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0)))
  have hc' : ∫ x0, L ((marginal d μ m σ x)⁻¹ •
      ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0))) ∂μ
      = L (∫ x0, (marginal d μ m σ x)⁻¹ •
      ((-(kernel d m σ x0 x) / σ ^ 2) • innerSL ℝ (x - m • x0)) ∂μ) := hc
  rw [hc', integral_smul]
