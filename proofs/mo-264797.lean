import OMAStatements.S_mo_264797

open OMA.S_mo_264797 MeasureTheory Set Filter Topology

noncomputable def cv264 (g F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioc (0 : ℝ) x, F (x - y) * g y

lemma step264_eq (η : ℝ) (g F : ℝ → ℝ) (x : ℝ) :
    step η g F x = Real.exp (-η * (1 - cv264 g F x)) := rfl

lemma cv_int264 (g : ℝ → ℝ) (hgi : Integrable g) (F : ℝ → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ t, 0 ≤ t → |F t| ≤ C) (x : ℝ) :
    IntegrableOn (fun y => F (x - y) * g y) (Ioc (0 : ℝ) x) := by
  have h1 : Integrable (fun y => C * ‖g y‖) (volume.restrict (Ioc (0 : ℝ) x)) :=
    (hgi.norm.const_mul C).integrableOn
  refine h1.mono' ?_ ?_
  · exact ((hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      (hgi.integrableOn (s := Ioc (0 : ℝ) x)).1)
  · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (x - y) (by linarith [hy.2])) (norm_nonneg _)

lemma cv_int01 (g : ℝ → ℝ) (hgi : Integrable g) (F : ℝ → ℝ) (hF : Measurable F)
    (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1) (x : ℝ) :
    IntegrableOn (fun y => F (x - y) * g y) (Ioc (0 : ℝ) x) :=
  cv_int264 g hgi F hF 1 (fun t _ => by rw [abs_of_nonneg (hF0 t)]; exact hF1 t) x

lemma cv_nonneg264 (g F : ℝ → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hF0 : ∀ t, 0 ≤ F t) (x : ℝ) :
    0 ≤ cv264 g F x :=
  setIntegral_nonneg measurableSet_Ioc (fun y _ => mul_nonneg (hF0 _) (hg0 y))

lemma cv_le_one264 (g F : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (hF : Measurable F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1) (x : ℝ) :
    cv264 g F x ≤ 1 := by
  have hint := cv_int01 g hgi F hF hF0 hF1 x
  calc cv264 g F x ≤ ∫ y in Ioc (0 : ℝ) x, g y := by
        apply setIntegral_mono_on hint hgi.integrableOn measurableSet_Ioc
        intro y _
        exact mul_le_of_le_one_left (hg0 y) (hF1 _)
    _ ≤ ∫ y, g y := setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
    _ = 1 := hg1

lemma cv_mono_F264 (g F H : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hF : Measurable F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hH : Measurable H) (hH0 : ∀ t, 0 ≤ H t) (hH1 : ∀ t, H t ≤ 1)
    (hFH : ∀ t, F t ≤ H t) (x : ℝ) : cv264 g F x ≤ cv264 g H x :=
  setIntegral_mono_on (cv_int01 g hgi F hF hF0 hF1 x) (cv_int01 g hgi H hH hH0 hH1 x)
    measurableSet_Ioc (fun y _ => mul_le_mul_of_nonneg_right (hFH _) (hg0 y))

lemma cv_mono_x264 (g F : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hFm : Monotone F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1) :
    Monotone (cv264 g F) := by
  intro x x' hxx
  have hF : Measurable F := hFm.measurable
  unfold cv264
  calc ∫ y in Ioc (0 : ℝ) x, F (x - y) * g y
      ≤ ∫ y in Ioc (0 : ℝ) x, F (x' - y) * g y := by
        apply setIntegral_mono_on (cv_int01 g hgi F hF hF0 hF1 x)
          ((cv_int01 g hgi F hF hF0 hF1 x').mono_set (Ioc_subset_Ioc_right hxx))
          measurableSet_Ioc
        intro y _
        exact mul_le_mul_of_nonneg_right (hFm (by linarith)) (hg0 y)
    _ ≤ ∫ y in Ioc (0 : ℝ) x', F (x' - y) * g y := by
        apply setIntegral_mono_set (cv_int01 g hgi F hF hF0 hF1 x')
        · exact Filter.Eventually.of_forall (fun y => mul_nonneg (hF0 _) (hg0 y))
        · exact (Ioc_subset_Ioc_right hxx).eventuallyLE

lemma step_inv264 (η : ℝ) (hη : 0 < η) (g F : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (hFm : Monotone F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1) :
    Monotone (step η g F) ∧ (∀ t, 0 ≤ step η g F t) ∧ (∀ t, step η g F t ≤ 1) := by
  refine ⟨?_, fun t => (Real.exp_pos _).le, ?_⟩
  · intro x x' hxx
    rw [step264_eq, step264_eq]
    apply Real.exp_le_exp.mpr
    have := cv_mono_x264 g F hgi hg0 hFm hF0 hF1 hxx
    nlinarith
  · intro t
    rw [step264_eq]
    apply Real.exp_le_one_iff.mpr
    have := cv_le_one264 g F hgi hg0 hg1 hFm.measurable hF0 hF1 t
    nlinarith

noncomputable def Fk264 (η : ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := (step η g)^[k] (fun _ => (0 : ℝ))

lemma Fk264_succ (η : ℝ) (g : ℝ → ℝ) (k : ℕ) : Fk264 η g (k + 1) = step η g (Fk264 η g k) :=
  Function.iterate_succ_apply' _ _ _

lemma Fk264_inv (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (k : ℕ) :
    Monotone (Fk264 η g k) ∧ (∀ t, 0 ≤ Fk264 η g k t) ∧ (∀ t, Fk264 η g k t ≤ 1) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ _ => le_rfl, fun t => ?_, fun t => ?_⟩ <;> simp [Fk264]
  | succ k ih =>
    rw [Fk264_succ]
    exact step_inv264 η hη g _ hgi hg0 hg1 ih.1 ih.2.1 ih.2.2

lemma Fk264_mono_k (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (k : ℕ) (t : ℝ) : Fk264 η g k t ≤ Fk264 η g (k + 1) t := by
  induction k generalizing t with
  | zero =>
    have h0 : Fk264 η g 0 t = 0 := by simp [Fk264]
    rw [h0]
    exact (Fk264_inv η hη g hgi hg0 hg1 1).2.1 t
  | succ k ih =>
    have e1 := congrFun (Fk264_succ η g k) t
    have e2 := congrFun (Fk264_succ η g (k + 1)) t
    rw [e2, e1, step264_eq, step264_eq]
    apply Real.exp_le_exp.mpr
    have hk := Fk264_inv η hη g hgi hg0 hg1 k
    have hk1 := Fk264_inv η hη g hgi hg0 hg1 (k + 1)
    have := cv_mono_F264 g _ _ hgi hg0 hk.1.measurable hk.2.1 hk.2.2 hk1.1.measurable hk1.2.1
      hk1.2.2 ih t
    nlinarith

noncomputable def Fl264 (η : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ k : ℕ, Fk264 η g k t

lemma Fl264_tendsto (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (t : ℝ) :
    Tendsto (fun k : ℕ => Fk264 η g k t) atTop (𝓝 (Fl264 η g t)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun k => Fk264_mono_k η hη g hgi hg0 hg1 k t))
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (Fk264_inv η hη g hgi hg0 hg1 k).2.2 t⟩

lemma Fl264_props (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) :
    Monotone (Fl264 η g) ∧ (∀ t, 0 < Fl264 η g t) ∧ (∀ t, Fl264 η g t ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' htt
    exact le_of_tendsto_of_tendsto' (Fl264_tendsto η hη g hgi hg0 hg1 t)
      (Fl264_tendsto η hη g hgi hg0 hg1 t') (fun k => (Fk264_inv η hη g hgi hg0 hg1 k).1 htt)
  · intro t
    have h1 : Fk264 η g 1 t ≤ Fl264 η g t :=
      le_ciSup (f := fun k : ℕ => Fk264 η g k t)
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (Fk264_inv η hη g hgi hg0 hg1 k).2.2 t⟩ 1
    have h2 : 0 < Fk264 η g 1 t := by
      rw [Fk264_succ, step264_eq]; exact Real.exp_pos _
    linarith
  · intro t
    exact le_of_tendsto (Fl264_tendsto η hη g hgi hg0 hg1 t)
      (Filter.Eventually.of_forall (fun k => (Fk264_inv η hη g hgi hg0 hg1 k).2.2 t))

lemma cv_tendsto264 (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (x : ℝ) :
    Tendsto (fun k : ℕ => cv264 g (Fk264 η g k) x) atTop (𝓝 (cv264 g (Fl264 η g) x)) := by
  unfold cv264
  refine tendsto_integral_of_dominated_convergence (fun y => g y) ?_ ?_ ?_ ?_
  · intro k
    have hk := Fk264_inv η hη g hgi hg0 hg1 k
    exact (cv_int01 g hgi _ hk.1.measurable hk.2.1 hk.2.2 x).1
  · exact hgi.integrableOn
  · intro k
    have hk := Fk264_inv η hη g hgi hg0 hg1 k
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk.2.1 _),
      abs_of_nonneg (hg0 y)]
    exact mul_le_of_le_one_left (hg0 y) (hk.2.2 _)
  · exact Filter.Eventually.of_forall
      (fun y => (Fl264_tendsto η hη g hgi hg0 hg1 (x - y)).mul_const (g y))

lemma Fl264_eq (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (x : ℝ) : Fl264 η g x = step η g (Fl264 η g) x := by
  have h1 : Tendsto (fun k : ℕ => Fk264 η g (k + 1) x) atTop (𝓝 (Fl264 η g x)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (Fl264_tendsto η hη g hgi hg0 hg1 x)
  have h2 : Tendsto (fun k : ℕ => Fk264 η g (k + 1) x) atTop
      (𝓝 (Real.exp (-η * (1 - cv264 g (Fl264 η g) x)))) := by
    have : (fun k : ℕ => Fk264 η g (k + 1) x) =
        fun k : ℕ => Real.exp (-η * (1 - cv264 g (Fk264 η g k) x)) := by
      funext k; rw [Fk264_succ, step264_eq]
    rw [this]
    exact (Real.continuous_exp.tendsto _).comp
      (((cv_tendsto264 η hη g hgi hg0 hg1 x).const_sub 1).const_mul (-η))
  rw [step264_eq]
  exact tendsto_nhds_unique h1 h2

lemma exp_lip264 (u v M : ℝ) (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have h1 : ∀ a b : ℝ, a ≤ M → Real.exp a - Real.exp b ≤ Real.exp M * |a - b| := by
    intro a b ha
    have h := Real.add_one_le_exp (b - a)
    have e : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
      rw [e]; nlinarith [mul_nonneg (Real.exp_pos a).le (sub_nonneg.2 h)]
    calc Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := h2
      _ ≤ Real.exp a * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos a).le
      _ ≤ Real.exp M * |a - b| :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := h1 v u hv
    rw [abs_sub_comm] at this
    linarith
  · exact h1 u v hu

lemma small_mass264 (g : ℝ → ℝ) (hgi : Integrable g) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∫ y in Ioc (0 : ℝ) δ, g y ≤ ε := by
  have hanti : Antitone (fun n : ℕ => Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) := by
    intro m n hmn
    apply Ioc_subset_Ioc_right
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
    (s := fun n : ℕ => Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_Ioc) hanti ⟨0, hgi.integrableOn⟩
  have hI : (⋂ n : ℕ, Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) = ∅ := by
    ext y
    simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
    by_cases hy : 0 < y
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hy
      exact ⟨n, fun h => absurd h.2 (not_le.mpr hn)⟩
    · exact ⟨0, fun h => hy h.1⟩
  rw [hI, Measure.restrict_empty, integral_zero_measure] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

lemma cv_sub264 (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y) (F G : ℝ → ℝ)
    (hFm : Measurable F) (hGm : Measurable G) (C : ℝ)
    (hFC : ∀ t, 0 ≤ t → |F t| ≤ C) (hGC : ∀ t, 0 ≤ t → |G t| ≤ C) (x : ℝ) :
    |cv264 g F x - cv264 g G x| ≤ ∫ y in Ioc (0 : ℝ) x, |F (x - y) - G (x - y)| * g y := by
  unfold cv264
  rw [← integral_sub (cv_int264 g hgi F hFm C hFC x) (cv_int264 g hgi G hGm C hGC x),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (le_of_eq (setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)))
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]

lemma uniq264 (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hgi : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∫ y, g y = 1) (F G : ℝ → ℝ) (hFm : Measurable F) (hGm : Measurable G) (C : ℝ)
    (hFC : ∀ t, 0 ≤ t → |F t| ≤ C) (hGC : ∀ t, 0 ≤ t → |G t| ≤ C)
    (hF : ∀ x, 0 ≤ x → F x = step η g F x) (hG : ∀ x, 0 ≤ x → G x = step η g G x) :
    ∀ x, 0 ≤ x → F x = G x := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hFC 0 le_rfl)
  have hcvle : ∀ H : ℝ → ℝ, Measurable H → (∀ t, 0 ≤ t → |H t| ≤ C) →
      ∀ x, cv264 g H x ≤ C := by
    intro H hHm hHC x
    have hint := cv_int264 g hgi H hHm C hHC x
    calc cv264 g H x ≤ ∫ y in Ioc (0 : ℝ) x, C * g y := by
          apply setIntegral_mono_on hint (hgi.const_mul C).integrableOn measurableSet_Ioc
          intro y hy
          have := (le_abs_self _).trans (hHC (x - y) (by linarith [hy.2]))
          exact mul_le_mul_of_nonneg_right this (hg0 y)
      _ ≤ ∫ y, C * g y := setIntegral_le_integral (hgi.const_mul C)
          (Filter.Eventually.of_forall (fun y => mul_nonneg hC0 (hg0 y)))
      _ = C := by rw [integral_const_mul, hg1, mul_one]
  set L : ℝ := Real.exp (η * (C - 1)) * η with hL
  have hLpos : 0 < L := mul_pos (Real.exp_pos _) hη
  have hlip : ∀ x, 0 ≤ x →
      |F x - G x| ≤ L * ∫ y in Ioc (0 : ℝ) x, |F (x - y) - G (x - y)| * g y := by
    intro x hx
    rw [hF x hx, hG x hx, step264_eq, step264_eq]
    have h1 := exp_lip264 (-η * (1 - cv264 g F x)) (-η * (1 - cv264 g G x)) (η * (C - 1))
      (by nlinarith [hcvle F hFm hFC x]) (by nlinarith [hcvle G hGm hGC x])
    have h2 := cv_sub264 g hgi hg0 F G hFm hGm C hFC hGC x
    have h3 : |-η * (1 - cv264 g F x) - -η * (1 - cv264 g G x)|
        = η * |cv264 g F x - cv264 g G x| := by
      rw [show -η * (1 - cv264 g F x) - -η * (1 - cv264 g G x)
        = η * (cv264 g F x - cv264 g G x) by ring, abs_mul, abs_of_pos hη]
    rw [h3] at h1
    calc _ ≤ _ := h1
      _ = L * |cv264 g F x - cv264 g G x| := by rw [hL]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hLpos.le
  have hd : ∀ t, 0 ≤ t → |F t - G t| ≤ 2 * C := fun t ht => by
    calc |F t - G t| ≤ |F t| + |G t| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hFC t ht, hGC t ht]
  obtain ⟨δ, hδ, hmass⟩ := small_mass264 g hgi (1 / (2 * L)) (by positivity)
  have hLm : L * ∫ y in Ioc (0 : ℝ) δ, g y ≤ 1 / 2 := by
    calc _ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hmass hLpos.le
      _ = 1 / 2 := by field_simp
  have hdmeas : Measurable (fun t => |F t - G t|) :=
    continuous_abs.measurable.comp (hFm.sub hGm)
  have hind : ∀ n : ℕ, ∀ x, 0 ≤ x → x < n * δ → F x = G x := by
    intro n
    induction n with
    | zero => intro x hx hx'; simp at hx'; linarith
    | succ n ih =>
      intro x0 hx0 hx0'
      rw [Nat.cast_succ] at hx0'
      have hbdd : BddAbove (range fun x : Ico (0 : ℝ) (((n : ℝ) + 1) * δ) => |F x - G x|) :=
        ⟨2 * C, by rintro _ ⟨x, rfl⟩; exact hd x x.2.1⟩
      have : Nonempty (Ico (0 : ℝ) (((n : ℝ) + 1) * δ)) := ⟨⟨0, le_rfl, by positivity⟩⟩
      set M : ℝ := ⨆ x : Ico (0 : ℝ) (((n : ℝ) + 1) * δ), |F x - G x| with hMdef
      have hdM : ∀ x, 0 ≤ x → x < ((n : ℝ) + 1) * δ → |F x - G x| ≤ M :=
        fun x hx hx' => le_ciSup hbdd ⟨x, hx, hx'⟩
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hdM 0 le_rfl (by positivity))
      have hindint : Integrable ((Ioc (0 : ℝ) δ).indicator (fun y => M * g y)) :=
        (hgi.const_mul M).indicator measurableSet_Ioc
      have hkey : ∀ x, 0 ≤ x → x < ((n : ℝ) + 1) * δ → |F x - G x| ≤ M / 2 := by
        intro x hx hx'
        refine (hlip x hx).trans ?_
        have hint : IntegrableOn (fun y => |F (x - y) - G (x - y)| * g y) (Ioc (0 : ℝ) x) :=
          cv_int264 g hgi (fun t => |F t - G t|) hdmeas (2 * C)
            (fun t ht => by rw [abs_abs]; exact hd t ht) x
        have hpt : ∀ y ∈ Ioc (0 : ℝ) x, |F (x - y) - G (x - y)| * g y
            ≤ (Ioc (0 : ℝ) δ).indicator (fun y => M * g y) y := by
          intro y hy
          by_cases hyd : y ≤ δ
          · rw [indicator_of_mem (show y ∈ Ioc (0 : ℝ) δ from ⟨hy.1, hyd⟩)]
            exact mul_le_mul_of_nonneg_right
              (hdM _ (by linarith [hy.2]) (by linarith [hy.1])) (hg0 y)
          · rw [indicator_of_notMem (fun h => hyd h.2)]
            have : F (x - y) = G (x - y) :=
              ih (x - y) (by linarith [hy.2]) (by push Not at hyd; linarith)
            rw [this, sub_self, abs_zero, zero_mul]
        calc L * ∫ y in Ioc (0 : ℝ) x, |F (x - y) - G (x - y)| * g y
            ≤ L * ∫ y in Ioc (0 : ℝ) x, (Ioc (0 : ℝ) δ).indicator (fun y => M * g y) y :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_on hint hindint.integrableOn measurableSet_Ioc hpt) hLpos.le
          _ ≤ L * ∫ y, (Ioc (0 : ℝ) δ).indicator (fun y => M * g y) y :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hindint (Filter.Eventually.of_forall
                  (fun y => indicator_nonneg (fun y _ => mul_nonneg hM0 (hg0 y)) y))) hLpos.le
          _ = L * (M * ∫ y in Ioc (0 : ℝ) δ, g y) := by
              rw [integral_indicator measurableSet_Ioc, integral_const_mul]
          _ ≤ M / 2 := by nlinarith [mul_le_mul_of_nonneg_left hLm hM0]
      have hM : M ≤ M / 2 := ciSup_le (fun x => hkey x x.2.1 x.2.2)
      have hMz : M ≤ 0 := by linarith
      have := hdM x0 hx0 hx0'
      have h0 : |F x0 - G x0| ≤ 0 := this.trans hMz
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x / δ)
  exact hind n x hx ((div_lt_iff₀ hδ).mp hn)

theorem OMA.solution : type_of% @OMA.S_mo_264797.main := by
  intro η hη g hg0 _ hgi hg1
  have hp := Fl264_props η hη g hgi hg0 hg1
  refine ⟨Fl264 η g, fun x _ y _ hxy => hp.1 hxy, fun x _ => ⟨hp.2.1 x, hp.2.2 x⟩,
    fun x _ => Fl264_eq η hη g hgi hg0 hg1 x, fun x _ => Fl264_tendsto η hη g hgi hg0 hg1 x, ?_⟩
  rintro G hGm ⟨C, hC⟩ hG x hx
  refine (uniq264 η hη g hgi hg0 hg1 (Fl264 η g) G hp.1.measurable hGm (max C 1) ?_
    (fun t ht => (hC t ht).trans (le_max_left _ _)) (fun x _ => Fl264_eq η hη g hgi hg0 hg1 x)
    hG x hx).symm
  intro t _
  rw [abs_of_pos (hp.2.1 t)]
  exact (hp.2.2 t).trans (le_max_right _ _)
