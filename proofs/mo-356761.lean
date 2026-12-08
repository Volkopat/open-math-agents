import OMAStatements.S_mo_356761

open OMA.S_mo_356761
open MeasureTheory Set Filter Topology
open scoped ENNReal

lemma integral_sub_swap {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (a b : Y → ℝ≥0∞)
    (ha : Measurable a) (hb : Measurable b) (hai : ∫⁻ y, a y ∂μ = 1) (hbi : ∫⁻ y, b y ∂μ = 1) :
    ∫⁻ y, (a y - b y) ∂μ = ∫⁻ y, (b y - a y) ∂μ := by
  have h1 : ∫⁻ y, (b y + (a y - b y)) ∂μ = ∫⁻ y, (a y + (b y - a y)) ∂μ := by
    apply lintegral_congr
    intro y
    rw [add_tsub_eq_max, add_tsub_eq_max, max_comm]
  rw [lintegral_add_left hb, lintegral_add_left ha, hai, hbi] at h1
  have h1' : (1 : ℝ≥0∞) + ∫⁻ y, (a y - b y) ∂μ = 1 + ∫⁻ y, (b y - a y) ∂μ := by
    rw [add_comm, ← h1, add_comm]
  exact (ENNReal.add_right_inj (by norm_num)).1 h1'

lemma pos_part (X Y : Type) [PseudoMetricSpace X] [MeasurableSpace Y] (μ : Measure Y)
    (f : X → Y → ℝ≥0∞) (hm : ∀ x, Measurable (f x)) (hi : ∀ x, ∫⁻ y, f x y ∂μ = 1)
    (x : X) (hc : ∀ᵐ y ∂μ, ContinuousAt (fun x' => f x' y) x) :
    Tendsto (fun x' => ∫⁻ y, (f x y - f x' y) ∂μ) (𝓝 x) (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro u hu
  have hfin : ∀ᵐ y ∂μ, f x y < ∞ := by
    apply ae_lt_top (hm x)
    rw [hi x]; exact ENNReal.one_ne_top
  have := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n y => f x y - f (u n) y) (f := fun _ => 0) (bound := f x)
    (fun n => (hm x).sub (hm (u n)))
    (fun n => Filter.Eventually.of_forall (fun y => tsub_le_self))
    (by rw [hi x]; exact ENNReal.one_ne_top)
    (by
      filter_upwards [hc, hfin] with y hy hy2
      have h2 : Tendsto (fun n => f (u n) y) atTop (𝓝 (f x y)) := hy.tendsto.comp hu
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := f x y)) h2 (Or.inl hy2.ne)
      simpa using this)
  rw [lintegral_zero] at this
  exact this

lemma part1' (X Y : Type) [PseudoMetricSpace X] [MeasurableSpace Y] (μ : Measure Y)
    (g : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (g x)) (f : X → Y → ℝ≥0∞)
    (hm : ∀ x, Measurable (f x)) (hg : ∀ x, g x = μ.withDensity (f x)) (x : X)
    (hc : ∀ᵐ y ∂μ, ContinuousAt (fun x' => f x' y) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ → ∀ A, MeasurableSet A →
      |(g x' A).toReal - (g x A).toReal| ≤ ε := by
  have hi : ∀ x, ∫⁻ y, f x y ∂μ = 1 := by
    intro x
    have := (hp x).measure_univ
    rw [hg x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this
  intro ε hε
  have ht := pos_part X Y μ f hm hi x hc
  have ht' : Tendsto (fun x' => (∫⁻ y, (f x y - f x' y) ∂μ).toReal) (𝓝 x) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    exact this
  have hev := (ht'.eventually (Iio_mem_nhds hε))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  refine ⟨δ, hδ, fun x' hx' A hA => ?_⟩
  have hd := hδ' (y := x') (by simpa [dist_comm] using hx')
  set d := ∫⁻ y, (f x y - f x' y) ∂μ with hd_def
  have hswap : ∫⁻ y, (f x' y - f x y) ∂μ = d :=
    (integral_sub_swap μ _ _ (hm x) (hm x') (hi x) (hi x')).symm
  have hdfin : d ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.one_lt_top))
    calc d ≤ ∫⁻ y, f x y ∂μ := lintegral_mono (fun y => tsub_le_self)
      _ = 1 := hi x
  have hA1 : g x' A ≤ g x A + d := by
    rw [hg x', hg x, withDensity_apply _ hA, withDensity_apply _ hA, ← hswap]
    calc ∫⁻ y in A, f x' y ∂μ ≤ ∫⁻ y in A, (f x y + (f x' y - f x y)) ∂μ :=
          lintegral_mono (fun y => le_add_tsub)
      _ = ∫⁻ y in A, f x y ∂μ + ∫⁻ y in A, (f x' y - f x y) ∂μ :=
          lintegral_add_left (hm x) _
      _ ≤ _ := add_le_add le_rfl (setLIntegral_le_lintegral _ _)
  have hA2 : g x A ≤ g x' A + d := by
    rw [hg x', hg x, withDensity_apply _ hA, withDensity_apply _ hA]
    calc ∫⁻ y in A, f x y ∂μ ≤ ∫⁻ y in A, (f x' y + (f x y - f x' y)) ∂μ :=
          lintegral_mono (fun y => le_add_tsub)
      _ = ∫⁻ y in A, f x' y ∂μ + ∫⁻ y in A, (f x y - f x' y) ∂μ :=
          lintegral_add_left (hm x') _
      _ ≤ _ := add_le_add le_rfl (setLIntegral_le_lintegral _ _)
  have hf1 : g x A ≠ ∞ := measure_ne_top _ _
  have hf2 : g x' A ≠ ∞ := measure_ne_top _ _
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hdfin⟩) hA1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf2, hdfin⟩) hA2
  rw [ENNReal.toReal_add hf1 hdfin] at r1
  rw [ENNReal.toReal_add hf2 hdfin] at r2
  rw [abs_le]
  constructor <;> linarith

lemma part1 (X Y : Type) [PseudoMetricSpace X] [MeasurableSpace Y] (μ : Measure Y)
    (g : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (g x)) (h : HasContDensity μ g) :
    TVContinuous g := by
  obtain ⟨f, hm, hg, hc⟩ := h
  intro x
  exact part1' X Y μ g hp f hm hg x (hc.mono (fun y hy => hy.continuousAt))

noncomputable def phi (x : Icc (0:ℝ) 1) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - (x:ℝ)) + (Iic (x:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) y

lemma phi_meas (x : Icc (0:ℝ) 1) : Measurable (phi x) := by
  unfold phi
  exact measurable_const.add ((measurable_const (a := (1:ℝ≥0∞))).indicator (measurableSet_Iic (a := (x:ℝ))))

lemma phi_int (x : Icc (0:ℝ) 1) :
    ∫⁻ y, phi x y ∂(volume.restrict (Icc (0:ℝ) 1)) = 1 := by
  obtain ⟨x, hx0, hx1⟩ := x
  unfold phi
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_indicator_const (measurableSet_Iic (a := x))]
  rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply (measurableSet_Iic (a := x))]
  have : Iic x ∩ Icc (0:ℝ) 1 = Icc 0 x := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic]; constructor
    · rintro ⟨c, a, _⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨c, a, c.trans hx1⟩
  simp only [univ_inter, Real.volume_Icc, this, sub_zero, ENNReal.ofReal_one, mul_one, one_mul]
  rw [← ENNReal.ofReal_add (by linarith) hx0]
  simp

lemma phi_cont (x : Icc (0:ℝ) 1) (y : ℝ) (hy : y ≠ (x:ℝ)) :
    ContinuousAt (fun x' : Icc (0:ℝ) 1 => phi x' y) x := by
  have hc : Continuous fun x' : Icc (0:ℝ) 1 => ENNReal.ofReal (1 - (x':ℝ)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
  rcases lt_or_gt_of_ne hy with h | h
  · have : ∀ᶠ x' : Icc (0:ℝ) 1 in 𝓝 x, y < (x':ℝ) :=
      (continuous_subtype_val.continuousAt).eventually (lt_mem_nhds h)
    refine ((hc.add continuous_const (g := fun _ => (1:ℝ≥0∞))).continuousAt).congr ?_
    filter_upwards [this] with x' hx'
    unfold phi
    rw [indicator_of_mem (by simpa using hx'.le)]
    rfl
  · have : ∀ᶠ x' : Icc (0:ℝ) 1 in 𝓝 x, (x':ℝ) < y :=
      (continuous_subtype_val.continuousAt).eventually (gt_mem_nhds h)
    refine ((hc.add continuous_const (g := fun _ => (0:ℝ≥0∞))).continuousAt).congr ?_
    filter_upwards [this] with x' hx'
    unfold phi
    rw [indicator_of_notMem (by simpa using hx')]
    rfl

lemma side (F G : Icc (0:ℝ) 1 → ℝ≥0∞) (hF : Continuous F) (hG : Continuous G)
    (D : Set (Icc (0:ℝ) 1)) (hD : Dense D) (S : Set (Icc (0:ℝ) 1)) (hS : IsOpen S)
    (hFG : ∀ d ∈ D, d ∈ S → F d = G d) (e : Icc (0:ℝ) 1) (he : e ∈ closure S) :
    F e = G e := by
  have hcl : IsClosed {x | F x = G x} := isClosed_eq hF hG
  have h1 : S ∩ D ⊆ {x | F x = G x} := fun d hd => hFG d hd.2 hd.1
  have h2 : closure (S ∩ D) ⊆ {x | F x = G x} := closure_minimal h1 hcl
  have h3 : S ⊆ closure (S ∩ D) := hD.open_subset_closure_inter hS
  have h4 : closure S ⊆ closure (S ∩ D) := closure_minimal h3 isClosed_closure
  exact h2 (h4 he)

lemma no_density : ¬ HasContDensity (volume.restrict (Icc (0:ℝ) 1))
    (fun x : Icc (0:ℝ) 1 => (volume.restrict (Icc (0:ℝ) 1)).withDensity (phi x)) := by
  rintro ⟨f, hm, hg, hc⟩
  set μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1) with hμ
  have hae : ∀ x, f x =ᵐ[μ] phi x := by
    intro x
    have h1 : μ.withDensity (f x) = μ.withDensity (phi x) := (hg x).symm
    refine (withDensity_eq_iff (hm x).aemeasurable (phi_meas x).aemeasurable ?_).1 h1
    have : ∫⁻ y, f x y ∂μ = 1 := by
      have := congrArg (fun m => m univ) h1
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      rw [this]; exact phi_int x
    rw [this]; exact ENNReal.one_ne_top
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) 1)
  have hall : ∀ᵐ y ∂μ, ∀ d ∈ D, f d y = phi d y := by
    rw [ae_ball_iff hD.1]
    intro d _
    exact hae d
  have hIoo : ∀ᵐ y ∂μ, y ∈ Ioo (0:ℝ) 1 := by
    show ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) 1)), y ∈ Ioo (0:ℝ) 1
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume)).symm.mem_iff] with y hy hmem
    exact hy.1 hmem
  have : (ae μ).NeBot := by
    rw [ae_neBot]
    intro h
    have := congrArg (fun m => m univ) h
    simp [hμ] at this
  obtain ⟨y, hyD, hy01, hyc⟩ := (hall.and (hIoo.and hc)).exists
  set e : Icc (0:ℝ) 1 := ⟨y, hy01.1.le, hy01.2.le⟩ with he
  have hleft : e ∈ closure {x : Icc (0:ℝ) 1 | (x:ℝ) < y} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm0 : 0 < min ε y / 2 := by have := lt_min hε hy01.1; linarith
    have hm1 : min ε y / 2 ≤ y / 2 := by have := min_le_right ε y; linarith
    refine ⟨⟨y - min ε y / 2, by linarith [hy01.1], by linarith [hy01.2]⟩, ?_, ?_⟩
    · show y - min ε y / 2 < y
      linarith
    · rw [Subtype.dist_eq, Real.dist_eq]
      simp only [he, sub_sub_cancel, abs_of_pos hm0]
      have := min_le_left ε y
      linarith
  have hright : e ∈ closure {x : Icc (0:ℝ) 1 | y < (x:ℝ)} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm0 : 0 < min ε (1 - y) / 2 := by have := lt_min hε (sub_pos.2 hy01.2); linarith
    have hm1 : min ε (1 - y) / 2 ≤ (1 - y) / 2 := by have := min_le_right ε (1 - y); linarith
    refine ⟨⟨y + min ε (1 - y) / 2, by linarith [hy01.1], by linarith [hy01.2]⟩, ?_, ?_⟩
    · show y < y + min ε (1 - y) / 2
      linarith
    · rw [Subtype.dist_eq, Real.dist_eq]
      simp only [he, sub_add_cancel_left, abs_neg, abs_of_pos hm0]
      have := min_le_left ε (1 - y)
      linarith
  have hF : Continuous fun x : Icc (0:ℝ) 1 => f x y := hyc
  have hG1 : Continuous fun x : Icc (0:ℝ) 1 => ENNReal.ofReal (1 - (x:ℝ)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
  have hl := side (fun x => f x y) (fun x => ENNReal.ofReal (1 - (x:ℝ))) hF hG1 D hD.2
    {x | (x:ℝ) < y} (isOpen_lt continuous_subtype_val continuous_const)
    (fun d hd hds => by
      have h1 := hyD d hd
      have hds' : (d:ℝ) < y := hds
      simp only [h1, phi]
      rw [indicator_of_notMem (by simpa using hds'), add_zero]) e hleft
  have hr := side (fun x => f x y) (fun x => ENNReal.ofReal (1 - (x:ℝ)) + 1) hF
    (hG1.add continuous_const) D hD.2
    {x | y < (x:ℝ)} (isOpen_lt continuous_const continuous_subtype_val)
    (fun d hd hds => by
      have h1 := hyD d hd
      have hds' : y < (d:ℝ) := hds
      simp only [h1, phi]
      rw [indicator_of_mem (by simpa using hds'.le)]) e hright
  have h2 : ENNReal.ofReal (1 - (e:ℝ)) + 0 = ENNReal.ofReal (1 - (e:ℝ)) + 1 := by
    rw [add_zero]; exact hl.symm.trans hr
  exact zero_ne_one ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h2)

theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  refine ⟨fun X Y _ _ μ g hp h => part1 X Y μ g hp h, ?_⟩
  refine ⟨fun x => (volume.restrict (Icc (0:ℝ) 1)).withDensity (phi x), ?_, ?_, ?_, no_density⟩
  · intro x
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact phi_int x
  · intro x
    exact withDensity_absolutelyContinuous _ _
  · intro x
    have hp : ∀ x : Icc (0:ℝ) 1, IsProbabilityMeasure
        ((volume.restrict (Icc (0:ℝ) 1)).withDensity (phi x)) := by
      intro x
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact phi_int x
    refine part1' (Icc (0:ℝ) 1) ℝ (volume.restrict (Icc (0:ℝ) 1))
      (fun x => (volume.restrict (Icc (0:ℝ) 1)).withDensity (phi x)) hp phi phi_meas
      (fun _ => rfl) x ?_
    apply ae_restrict_of_ae
    filter_upwards [(Set.countable_singleton (x:ℝ)).ae_notMem volume] with y hy
    exact phi_cont x y (by simpa using hy)
