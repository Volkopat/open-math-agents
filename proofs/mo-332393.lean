import OMAStatements.S_mo_332393

open MeasureTheory Matrix ComplexConjugate ComplexOrder

namespace OMA.H332393

lemma gauss_int_E (N : ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin N), Real.exp (-(∑ k, ‖z k‖ ^ 2)) = Real.pi ^ N := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := EuclideanSpace ℂ (Fin N)) (b := 1) (by simp)
  have hr : Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]; simp
  have h2 : ∀ z : EuclideanSpace ℂ (Fin N), ‖z‖ ^ 2 = ∑ k, ‖z k‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq]
  have h3 : ((∫ z : EuclideanSpace ℂ (Fin N), Real.exp (-(∑ k, ‖z k‖ ^ 2)) : ℝ) : ℂ) = ((Real.pi ^ N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have e1 : ∀ v : EuclideanSpace ℂ (Fin N), ((Real.exp (-(∑ k, ‖v k‖ ^ 2)) : ℝ) : ℂ) = Complex.exp (-1 * (‖v‖ : ℂ) ^ 2) := by
      intro v
      rw [← h2 v]; push_cast; ring_nf
    simp_rw [e1]
    rw [h, hr]
    have : ((↑(2 * N) : ℂ) / 2) = (N : ℂ) := by push_cast; ring
    rw [this, div_one, Complex.cpow_natCast]; push_cast; rfl
  exact_mod_cast h3

lemma c_int0 {d : ℝ} (hd : 0 < d) :
    ∫ u : ℂ, Real.exp (-d * ‖u‖ ^ 2) = Real.pi / d := by
  have h := Complex.integral_exp_neg_mul_rpow (p := 2) (b := d) (by norm_num) hd
  simp only [Real.rpow_two] at h
  rw [h]
  have : Real.Gamma (2 / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [this]
  have h2 : d ^ (-2 / 2 : ℝ) = d⁻¹ := by
    rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [h2]; ring

lemma c_int2 {d : ℝ} (hd : 0 < d) :
    ∫ u : ℂ, ‖u‖ ^ 2 * Real.exp (-d * ‖u‖ ^ 2) = Real.pi / d ^ 2 := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := d) (by norm_num) (by norm_num) hd
  simp only [Real.rpow_two] at h
  rw [h]
  have : Real.Gamma ((2 + 2) / 2) = 1 := by norm_num [Real.Gamma_two]
  rw [this]
  have h2 : d ^ (-(2 + 2) / 2 : ℝ) = (d ^ 2)⁻¹ := by
    rw [show (-(2 + 2) / 2 : ℝ) = -2 by norm_num, Real.rpow_neg hd.le]; norm_cast
  rw [h2]; ring

lemma c_int0_ig {d : ℝ} (hd : 0 < d) : Integrable (fun u : ℂ => Real.exp (-d * ‖u‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [c_int0 hd]; positivity

lemma c_int2_ig {d : ℝ} (hd : 0 < d) :
    Integrable (fun u : ℂ => ‖u‖ ^ 2 * Real.exp (-d * ‖u‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [c_int2 hd]; positivity

noncomputable def phi (d : ℝ) (a b : Bool) (u : ℂ) : ℂ :=
  (if a then u else 1) * (if b then conj u else 1) * (Real.exp (-d * ‖u‖ ^ 2) : ℂ)

lemma phi_ig {d : ℝ} (hd : 0 < d) (a b : Bool) : Integrable (phi d a b) := by
  have hm : AEStronglyMeasurable (phi d a b) volume := by
    unfold phi
    refine Continuous.aestronglyMeasurable ?_
    cases a <;> cases b <;> simp <;> fun_prop
  refine Integrable.mono' ((c_int0_ig hd).add (c_int2_ig hd)) hm (Filter.Eventually.of_forall fun u => ?_)
  have h1 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  have h0 := Real.exp_pos (-d * ‖u‖ ^ 2)
  unfold phi
  rw [norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, Pi.add_apply]
  generalize Real.exp (-d * ‖u‖ ^ 2) = E at h0 ⊢
  have hn := norm_nonneg u
  have hh := mul_le_mul_of_nonneg_right h1 h0.le
  have h3 : 0 ≤ ‖u‖ ^ 2 * E := by positivity
  cases a <;> cases b <;> simp <;> nlinarith

lemma phi_odd {d : ℝ} (a b : Bool) (hab : a ≠ b) (u : ℂ) : phi d a b (-u) = - phi d a b u := by
  unfold phi
  cases a <;> cases b <;> simp at hab ⊢

lemma phi_int_zero {d : ℝ} (a b : Bool) (hab : a ≠ b) : ∫ u, phi d a b u = 0 := by
  have h := integral_neg_eq_self (fun u => phi d a b u) volume
  simp only [phi_odd a b hab, integral_neg] at h
  exact self_eq_neg.mp h.symm

lemma phi_int {d : ℝ} (hd : 0 < d) (a b : Bool) :
    ∫ u, phi d a b u =
      if a = b then (if a then ((Real.pi / d ^ 2 : ℝ) : ℂ) else ((Real.pi / d : ℝ) : ℂ)) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    cases a
    · simp only [phi]
      simp only [Bool.false_eq_true, if_false, one_mul]
      rw [integral_complex_ofReal, c_int0 hd]
    · simp only [phi, if_true]
      have : ∀ u : ℂ, u * conj u * (Real.exp (-d * ‖u‖ ^ 2) : ℂ) =
          ((‖u‖ ^ 2 * Real.exp (-d * ‖u‖ ^ 2) : ℝ) : ℂ) := by
        intro u
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      simp_rw [this]
      rw [integral_complex_ofReal, c_int2 hd]
  · rw [if_neg hab]
    exact phi_int_zero a b hab

noncomputable def Pw {N : ℕ} (d : Fin N → ℝ) (k l : Fin N) (w : Fin N → ℂ) : ℂ :=
  ∏ m, phi (d m) (decide (m = k)) (decide (m = l)) (w m)

lemma Pw_eq {N : ℕ} (d : Fin N → ℝ) (k l : Fin N) (w : Fin N → ℂ) :
    Pw d k l w = w k * conj (w l) * ∏ m, (Real.exp (-d m * ‖w m‖ ^ 2) : ℂ) := by
  unfold Pw phi
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 2
  · simp
  · simp

lemma Pw_ig {N : ℕ} {d : Fin N → ℝ} (hd : ∀ m, 0 < d m) (k l : Fin N) :
    Integrable (Pw d k l) (volume : Measure (Fin N → ℂ)) := by
  unfold Pw
  exact Integrable.fintype_prod (fun m => phi_ig (hd m) _ _)

lemma Pw_int {N : ℕ} {d : Fin N → ℝ} (hd : ∀ m, 0 < d m) (k l : Fin N) :
    ∫ w : Fin N → ℂ, Pw d k l w =
      if k = l then (∏ m, ((Real.pi / d m : ℝ) : ℂ)) / (d k : ℂ) else 0 := by
  unfold Pw
  rw [integral_fintype_prod_volume_eq_prod (fun m u => phi (d m) (decide (m = k)) (decide (m = l)) u)]
  simp_rw [phi_int (hd _)]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true]
    have h1 : ∀ x : Fin N, (if decide (x = k) = true then (((Real.pi / d x ^ 2 : ℝ)) : ℂ)
        else ((Real.pi / d x : ℝ) : ℂ)) =
        ((Real.pi / d x : ℝ) : ℂ) * (if x = k then ((d x : ℂ))⁻¹ else 1) := by
      intro x
      by_cases hx : x = k
      · have : (d x : ℂ) ≠ 0 := by exact_mod_cast (hd x).ne'
        simp [hx]
        field_simp
      · simp [hx]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k (fun x => ((d x : ℂ))⁻¹)]
    simp [div_eq_mul_inv]
  · rw [if_neg hkl]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    have hne : ¬ (decide (k = k) = decide (k = l)) := by simp [hkl]
    rw [if_neg hne]

lemma gauss_int_pi (N : ℕ) :
    ∫ w : Fin N → ℂ, Real.exp (-(∑ k, ‖w k‖ ^ 2)) = Real.pi ^ N := by
  have h1 : ∀ w : Fin N → ℂ, Real.exp (-(∑ k, ‖w k‖ ^ 2)) = ∏ k, Real.exp (-1 * ‖w k‖ ^ 2) := by
    intro w
    rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]; simp
  simp_rw [h1]
  rw [integral_fintype_prod_volume_eq_pow (fun u : ℂ => Real.exp (-1 * ‖u‖ ^ 2)), c_int0 one_pos]
  simp

lemma link (N : ℕ) :
    MeasurePreserving (fun z : EuclideanSpace ℂ (Fin N) => (fun k => z k))
      (volume : Measure (EuclideanSpace ℂ (Fin N))) (volume : Measure (Fin N → ℂ)) := by
  let e : EuclideanSpace ℂ (Fin N) ≃L[ℝ] (Fin N → ℂ) :=
    ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).restrictScalars ℝ).toContinuousLinearEquiv
  have he : (fun z : EuclideanSpace ℂ (Fin N) => (fun k => z k)) = e := rfl
  rw [he]
  have hmeas : Measurable e := e.continuous.measurable
  have : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have h2 : Measure.map e volume = Measure.addHaarScalarFactor (Measure.map e volume) (volume : Measure (Fin N → ℂ)) • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set c := Measure.addHaarScalarFactor (Measure.map e volume) (volume : Measure (Fin N → ℂ)) with hc
  have h3 : ∫ w : Fin N → ℂ, Real.exp (-(∑ k, ‖w k‖ ^ 2)) ∂(Measure.map e volume) = Real.pi ^ N := by
    rw [integral_map hmeas.aemeasurable]
    · exact gauss_int_E N
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
  rw [h2] at h3
  simp only [integral_smul_nnreal_measure, gauss_int_pi] at h3
  have hpi : 0 < Real.pi ^ N := by positivity
  have hc1 : c = 1 := by
    have : (c : ℝ) = 1 := by
      have h4 : (c : ℝ) * Real.pi ^ N = 1 * Real.pi ^ N := by simpa [NNReal.smul_def] using h3
      exact mul_right_cancel₀ hpi.ne' h4
    exact_mod_cast this
  refine ⟨hmeas, ?_⟩
  rw [h2, hc1, one_smul]

noncomputable def Sk {N : ℕ} (a a' : Fin N → ℂ) (v : Fin N → ℂ) : ℂ :=
  (∑ k, v k * a k) * conj (∑ l, v l * a' l)

lemma Sk_eq {N : ℕ} (a a' : Fin N → ℂ) (v : Fin N → ℂ) :
    Sk a a' v = ∑ k, ∑ l, (a k * conj (a' l)) * (v k * conj (v l)) := by
  unfold Sk
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]; ring

lemma gm {N : ℕ} {d : Fin N → ℝ} (hd : ∀ m, 0 < d m) (a a' : Fin N → ℂ) :
    ∫ v : Fin N → ℂ, Sk a a' v * ∏ m, (Real.exp (-d m * ‖v m‖ ^ 2) : ℂ) =
      (∏ m, ((Real.pi / d m : ℝ) : ℂ)) * ∑ k, a k * conj (a' k) / (d k : ℂ) := by
  have h1 : ∀ v : Fin N → ℂ, Sk a a' v * ∏ m, (Real.exp (-d m * ‖v m‖ ^ 2) : ℂ) =
      ∑ k, ∑ l, (a k * conj (a' l)) * Pw d k l v := by
    intro v
    rw [Sk_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pw_eq]; ring
  have hint : ∀ k l, Integrable (fun v : Fin N → ℂ => (a k * conj (a' l)) * Pw d k l v) volume :=
    fun k l => (Pw_ig hd k l).const_mul _
  simp_rw [h1]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hint k l))]
  have h2 : ∀ k, ∫ v : Fin N → ℂ, ∑ l, (a k * conj (a' l)) * Pw d k l v =
      a k * conj (a' k) * ((∏ m, ((Real.pi / d m : ℝ) : ℂ)) / (d k : ℂ)) := by
    intro k
    rw [integral_finsetSum _ (fun l _ => hint k l)]
    simp_rw [integral_const_mul, Pw_int hd k]
    simp
  simp_rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

noncomputable def Kt {N : ℕ} (a a' : Fin N → ℂ) (ev : Fin N → ℝ) (t : ℝ) (v : Fin N → ℂ) : ℂ :=
  Sk a a' v * ∏ m, (Real.exp (-(1 + t * ev m) * ‖v m‖ ^ 2) : ℂ)

noncomputable def qf {N : ℕ} (ev : Fin N → ℝ) (v : Fin N → ℂ) : ℝ := ∑ m, ev m * ‖v m‖ ^ 2

lemma qf_nonneg {N : ℕ} {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) (v : Fin N → ℂ) : 0 ≤ qf ev v :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hev m) (by positivity)

lemma Kt_exp {N : ℕ} (a a' : Fin N → ℂ) (ev : Fin N → ℝ) (t : ℝ) (v : Fin N → ℂ) :
    (Real.exp (-t) : ℂ) * Kt a a' ev t v =
      Sk a a' v * (Real.exp (-(∑ m, ‖v m‖ ^ 2)) : ℂ) * (Real.exp (-(1 + qf ev v) * t) : ℂ) := by
  unfold Kt
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  have : ∑ m, -(1 + t * ev m) * ‖v m‖ ^ 2 = -(∑ m, ‖v m‖ ^ 2) - t * qf ev v := by
    unfold qf
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [this]
  have h2 : Real.exp (-t) * Real.exp (-(∑ m, ‖v m‖ ^ 2) - t * qf ev v) =
      Real.exp (-(∑ m, ‖v m‖ ^ 2)) * Real.exp (-(1 + qf ev v) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_left_comm, ← Complex.ofReal_mul, h2]
  push_cast; ring

lemma pointwise_t {N : ℕ} (a a' : Fin N → ℂ) {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) (v : Fin N → ℂ) :
    Sk a a' v / (1 + (qf ev v : ℂ)) * (Real.exp (-(∑ m, ‖v m‖ ^ 2)) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * Kt a a' ev t v := by
  have hq := qf_nonneg hev v
  simp_rw [Kt_exp]
  rw [integral_const_mul, integral_complex_ofReal]
  have hneg : -(1 + qf ev v) < 0 := by linarith
  have h1 := integral_exp_mul_Ioi hneg 0
  simp only [mul_zero, Real.exp_zero] at h1
  rw [h1]
  have hne : (1 + (qf ev v : ℂ)) ≠ 0 := by
    have : (1 + qf ev v : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  push_cast
  field_simp

noncomputable def gb {N : ℕ} (a a' : Fin N → ℂ) (v : Fin N → ℂ) : ℝ :=
  ∑ k, ∑ l, ‖a k * conj (a' l)‖ * ‖Pw (fun _ => (1 : ℝ)) k l v‖

lemma prod_exp_le {N : ℕ} {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) {t : ℝ} (ht : 0 ≤ t)
    (v : Fin N → ℂ) :
    ‖∏ m, (Real.exp (-(1 + t * ev m) * ‖v m‖ ^ 2) : ℂ)‖ ≤
      ‖∏ m, (Real.exp (-(fun _ => (1 : ℝ)) m * ‖v m‖ ^ 2) : ℂ)‖ := by
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun m _ => (Real.exp_pos _).le),
    Real.norm_of_nonneg (Finset.prod_nonneg fun m _ => (Real.exp_pos _).le)]
  refine Finset.prod_le_prod (fun m _ => (Real.exp_pos _).le) fun m _ => ?_
  apply Real.exp_le_exp.2
  have := mul_nonneg (mul_nonneg ht (hev m)) (sq_nonneg ‖v m‖)
  nlinarith

lemma nb (c x P P1 : ℂ) (h : ‖P‖ ≤ ‖P1‖) : ‖c * x * P‖ ≤ ‖c‖ * ‖x * P1‖ := by
  calc ‖c * x * P‖ = ‖c‖ * (‖x‖ * ‖P‖) := by rw [norm_mul, norm_mul, mul_assoc]
    _ ≤ ‖c‖ * (‖x‖ * ‖P1‖) := by gcongr
    _ = ‖c‖ * ‖x * P1‖ := by rw [norm_mul]

lemma Kt_bound {N : ℕ} (a a' : Fin N → ℂ) {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) {t : ℝ}
    (ht : 0 ≤ t) (v : Fin N → ℂ) : ‖Kt a a' ev t v‖ ≤ gb a a' v := by
  unfold Kt gb
  rw [Sk_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Pw_eq]
  exact nb _ _ _ _ (prod_exp_le hev ht v)

lemma gb_ig {N : ℕ} (a a' : Fin N → ℂ) : Integrable (gb a a') (volume : Measure (Fin N → ℂ)) := by
  unfold gb
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact ((Pw_ig (fun _ => one_pos) k l).norm).const_mul _

lemma J_cont {N : ℕ} (a a' : Fin N → ℂ) (ev : Fin N → ℝ) :
    Continuous (fun p : (Fin N → ℂ) × ℝ => (Real.exp (-p.2) : ℂ) * Kt a a' ev p.2 p.1) := by
  unfold Kt Sk
  fun_prop

lemma J_ig {N : ℕ} (a a' : Fin N → ℂ) {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) :
    Integrable (fun p : (Fin N → ℂ) × ℝ => (Real.exp (-p.2) : ℂ) * Kt a a' ev p.2 p.1)
      ((volume : Measure (Fin N → ℂ)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hg : Integrable (fun p : (Fin N → ℂ) × ℝ => gb a a' p.1 * Real.exp (-p.2))
      ((volume : Measure (Fin N → ℂ)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (gb_ig a a').mul_prod (integrableOn_exp_neg_Ioi 0)
  refine Integrable.mono' hg (J_cont a a' ev).aestronglyMeasurable ?_
  rw [← Measure.restrict_univ (μ := (volume : Measure (Fin N → ℂ))), Measure.prod_restrict]
  refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).2
    (Filter.Eventually.of_forall fun p hp => ?_)
  have ht : 0 ≤ p.2 := (Set.mem_Ioi.1 (Set.mem_prod.1 hp).2).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (Kt_bound a a' hev ht p.1) (Real.exp_pos _).le

lemma main_pi {N : ℕ} (a a' : Fin N → ℂ) {ev : Fin N → ℝ} (hev : ∀ m, 0 ≤ ev m) :
    ∫ v : Fin N → ℂ, Sk a a' v / (1 + (qf ev v : ℂ)) * (Real.exp (-(∑ m, ‖v m‖ ^ 2)) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) *
        ((∏ m, ((Real.pi / (1 + t * ev m) : ℝ) : ℂ)) *
          ∑ k, a k * conj (a' k) / ((1 + t * ev k : ℝ) : ℂ)) := by
  simp_rw [pointwise_t a a' hev]
  rw [integral_integral_swap (J_ig a a' hev)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hd : ∀ m, 0 < 1 + t * ev m := fun m => by
    have := mul_nonneg ht0.le (hev m); linarith
  simp only [Kt]
  rw [integral_const_mul, gm hd a a']

lemma z_expand {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian)
    (z : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    z i = ∑ k, (hH.eigenvectorBasis.repr z k) * (hH.eigenvectorBasis k) i := by
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin N) => x i) (hH.eigenvectorBasis.sum_repr z)
  rw [← h]
  simp [WithLp.ofLp_sum]

lemma norm_eq' {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian)
    (z : EuclideanSpace ℂ (Fin N)) :
    ∑ k, ‖z k‖ ^ 2 = ∑ k, ‖hH.eigenvectorBasis.repr z k‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

lemma quad_eq {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian)
    (z : EuclideanSpace ℂ (Fin N)) :
    star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k) =
      ((∑ k, hH.eigenvalues k * ‖hH.eigenvectorBasis.repr z k‖ ^ 2 : ℝ) : ℂ) := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have h1 : inner ℂ z (Matrix.toEuclideanLin Q z) = star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [← h1, ← hH.eigenvectorBasis.sum_inner_mul_inner z (Matrix.toEuclideanLin Q z)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanLin Q z) =
      (hH.eigenvalues k : ℂ) * inner ℂ (hH.eigenvectorBasis k) z := by
    rw [← hsym (hH.eigenvectorBasis k) z]
    have : Matrix.toEuclideanLin Q (hH.eigenvectorBasis k) =
        (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k := by
      ext j
      have := congrFun (hH.mulVec_eigenvectorBasis k) j
      simpa using this
    rw [this, inner_smul_left]
    simp
  rw [h2, ← inner_conj_symm z (hH.eigenvectorBasis k), ← hH.eigenvectorBasis.repr_apply_apply z k]
  rw [mul_left_comm, Complex.conj_mul']

lemma link_emb (N : ℕ) :
    MeasurableEmbedding (fun z : EuclideanSpace ℂ (Fin N) => (fun k => z k)) := by
  let e : EuclideanSpace ℂ (Fin N) ≃L[ℝ] (Fin N → ℂ) :=
    ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).restrictScalars ℝ).toContinuousLinearEquiv
  exact e.toHomeomorph.measurableEmbedding

lemma cov {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian) (i j : Fin N) :
    ∫ z : EuclideanSpace ℂ (Fin N),
        z i * conj (z j) / (1 + (star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k))) *
          (Real.exp (-(∑ k, ‖z k‖ ^ 2)) : ℂ) =
      ∫ v : Fin N → ℂ, Sk (fun k => hH.eigenvectorBasis k i) (fun k => hH.eigenvectorBasis k j) v /
        (1 + (qf hH.eigenvalues v : ℂ)) * (Real.exp (-(∑ m, ‖v m‖ ^ 2)) : ℂ) := by
  set Φ : (Fin N → ℂ) → ℂ := fun v =>
    Sk (fun k => hH.eigenvectorBasis k i) (fun k => hH.eigenvectorBasis k j) v /
        (1 + (qf hH.eigenvalues v : ℂ)) * (Real.exp (-(∑ m, ‖v m‖ ^ 2)) : ℂ) with hΦ
  have hA : ∀ z : EuclideanSpace ℂ (Fin N),
      z i * conj (z j) / (1 + (star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k))) *
          (Real.exp (-(∑ k, ‖z k‖ ^ 2)) : ℂ) =
      Φ (fun k => (hH.eigenvectorBasis.repr z) k) := by
    intro z
    rw [hΦ]
    simp only [Sk, qf]
    rw [quad_eq hH z, norm_eq' hH z, z_expand hH z i, z_expand hH z j]
  simp_rw [hA]
  let f : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin N) :=
    ⟨hH.eigenvectorBasis.repr.toLinearEquiv.restrictScalars ℝ,
      fun x => hH.eigenvectorBasis.repr.norm_map x⟩
  have hmp : MeasurePreserving f volume volume := LinearIsometryEquiv.measurePreserving f
  have hemb : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  have h1 := hmp.integral_comp hemb (fun w : EuclideanSpace ℂ (Fin N) => Φ (fun k => w k))
  have hf : ∀ z, f z = hH.eigenvectorBasis.repr z := fun z => rfl
  simp only [hf] at h1
  have h2 := (link N).integral_comp (link_emb N) Φ
  exact h1.trans h2

lemma mat_decomp {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian) (t : ℝ) :
    (1 + (t : ℂ) • Q) =
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun k => ((1 + t * hH.eigenvalues k : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hU
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ : Q = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    have e : (fun k => (hH.eigenvalues k : ℂ)) = Complex.ofReal ∘ hH.eigenvalues := rfl
    rw [e]; exact this
  have hD : Matrix.diagonal (fun k => ((1 + t * hH.eigenvalues k : ℝ) : ℂ)) =
      1 + (t : ℂ) • Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU1, Matrix.mul_smul, Matrix.smul_mul]
  conv_lhs => rw [hQ]

lemma mat_det {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian) (t : ℝ) :
    Matrix.det (1 + (t : ℂ) • Q) = ∏ k, ((1 + t * hH.eigenvalues k : ℝ) : ℂ) := by
  have hU2 : star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [mat_decomp hH t, Matrix.det_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
    Matrix.det_diagonal]

lemma mat_inv {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (hH : Q.IsHermitian) (t : ℝ)
    (ht : ∀ k, 1 + t * hH.eigenvalues k ≠ 0) (i j : Fin N) :
    (1 + (t : ℂ) • Q)⁻¹ i j =
      ∑ k, hH.eigenvectorBasis k i * conj (hH.eigenvectorBasis k j) /
        ((1 + t * hH.eigenvalues k : ℝ) : ℂ) := by
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hU
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hd : ∀ k, ((1 + t * hH.eigenvalues k : ℝ) : ℂ) ≠ 0 := fun k => by exact_mod_cast ht k
  have hR : (1 + (t : ℂ) • Q) *
      (U * Matrix.diagonal (fun k => (((1 + t * hH.eigenvalues k : ℝ) : ℂ))⁻¹) * star U) = 1 := by
    rw [mat_decomp hH t]
    calc U * Matrix.diagonal (fun k => ((1 + t * hH.eigenvalues k : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun k => (((1 + t * hH.eigenvalues k : ℝ) : ℂ))⁻¹) * star U)
        = U * (Matrix.diagonal (fun k => ((1 + t * hH.eigenvalues k : ℝ) : ℂ)) * (star U * U) *
            Matrix.diagonal (fun k => (((1 + t * hH.eigenvalues k : ℝ) : ℂ))⁻¹)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have : (fun k => ((1 + t * hH.eigenvalues k : ℝ) : ℂ) *
              (((1 + t * hH.eigenvalues k : ℝ) : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
            funext k; exact mul_inv_cancel₀ (hd k)
          rw [this, Matrix.diagonal_one, Matrix.mul_one, hU1]
  rw [Matrix.inv_eq_right_inv hR]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, hU, div_eq_mul_inv, Matrix.star_apply, mul_comm]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma final_thm : ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℂ), Q.PosSemidef → ∀ i j : Fin N,
    ((Real.pi : ℂ) ^ N)⁻¹ *
      ∫ z : EuclideanSpace ℂ (Fin N),
        z i * conj (z j) / (1 + (star (fun k => z k) ⬝ᵥ Q.mulVec (fun k => z k))) *
          (Real.exp (-(∑ k, ‖z k‖ ^ 2)) : ℂ)
    = ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (Matrix.det (1 + (t : ℂ) • Q))⁻¹ * ((1 + (t : ℂ) • Q)⁻¹ i j) := by
  intro N Q hQ i j
  have hH := hQ.1
  have hev : ∀ m, 0 ≤ hH.eigenvalues m := fun m => hQ.eigenvalues_nonneg m
  rw [cov hH i j, main_pi _ _ hev, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hd : ∀ m, 0 < 1 + t * hH.eigenvalues m := fun m => by
    have := mul_nonneg ht0.le (hev m); linarith
  simp only
  rw [mat_det hH t, mat_inv hH t (fun m => (hd m).ne')]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hprod : (∏ m, (((Real.pi / (1 + t * hH.eigenvalues m) : ℝ)) : ℂ)) =
      (Real.pi : ℂ) ^ N / ∏ m, ((1 + t * hH.eigenvalues m : ℝ) : ℂ) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  field_simp


end OMA.H332393

theorem OMA.solution : type_of% @OMA.S_mo_332393.main := OMA.H332393.final_thm
