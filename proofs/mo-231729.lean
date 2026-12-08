import OMAStatements.S_mo_231729

open MeasureTheory RKHS
open scoped RealInnerProductSpace

namespace OMA.S_mo_231729_proof

variable {E : Type} [MeasurableSpace E] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]

omit [MeasurableSpace E] in
lemma kerFun_smul (x : E) (v : ℝ) :
    kerFun (𝕜 := ℝ) H x v = v • kerFun (𝕜 := ℝ) H x (1 : ℝ) := by
  have := (kerFun (𝕜 := ℝ) H x).map_smul v (1 : ℝ)
  simpa using this

lemma diag_meas {g : E × E → ℝ} (hg : Measurable g) : Measurable (fun x : E => g (x, x)) :=
  hg.comp (measurable_id.prodMk measurable_id)

lemma sec_meas {g : E × E → ℝ} (hg : Measurable g) (y : E) : Measurable (fun x : E => g (x, y)) :=
  hg.comp (measurable_id.prodMk measurable_const)

lemma measurable_of_mem
    (hm : Measurable (fun p : E × E => (kerFun (𝕜 := ℝ) H p.2 (1 : ℝ)) p.1)) (f : H) :
    Measurable (f : E → ℝ) := by
  have hsec : ∀ y : E, Measurable (kerFun (𝕜 := ℝ) H y (1 : ℝ) : E → ℝ) := by
    intro y
    exact sec_meas hm y
  have hS : ∀ g ∈ Submodule.span ℝ {g : H | ∃ x v, kerFun (𝕜 := ℝ) H x v = g},
      Measurable (g : E → ℝ) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, v, rfl⟩ := hg
      rw [kerFun_smul]
      have := (hsec x).const_smul v
      simpa using this
    | zero => rw [RKHS.coe_zero]; exact measurable_zero
    | add a b _ _ ha hb => simpa using ha.add hb
    | smul c a _ ha => simpa using ha.const_smul c
  have hdense := kerFun_dense (𝕜 := ℝ) (H := H)
  have hf : f ∈ (Submodule.span ℝ {g : H | ∃ x v, kerFun (𝕜 := ℝ) H x v = g}).topologicalClosure := by
    rw [hdense]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hf
  obtain ⟨u, hu, hlim⟩ := hf
  refine measurable_of_tendsto_metrizable (fun n => hS (u n) (hu n)) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact ((continuous_eval x).tendsto f).comp hlim

omit [MeasurableSpace E] in
lemma inner_k (x : E) (f : H) :
    ⟪f, kerFun (𝕜 := ℝ) H x (1 : ℝ)⟫ = f x := by
  rw [inner_kerFun]
  simp

omit [MeasurableSpace E] in
lemma norm_sq_k (x : E) :
    ‖kerFun (𝕜 := ℝ) H x (1 : ℝ)‖ ^ 2 = (kerFun (𝕜 := ℝ) H x (1 : ℝ)) x := by
  rw [← real_inner_self_eq_norm_sq, inner_k]

omit [MeasurableSpace E] in
lemma norm_sq_k_sub (x : E) (d : H) :
    ‖kerFun (𝕜 := ℝ) H x (1 : ℝ) - d‖ ^ 2 =
      (kerFun (𝕜 := ℝ) H x (1 : ℝ)) x - 2 * d x + ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm, inner_k, norm_sq_k]

set_option maxHeartbeats 1000000 in
lemma measurable_k [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (hm : Measurable (fun p : E × E => (kerFun (𝕜 := ℝ) H p.2 (1 : ℝ)) p.1)) :
    Measurable (fun x : E => kerFun (𝕜 := ℝ) H x (1 : ℝ)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  have hball : ∀ (d : H) (r : ℝ), MeasurableSet
      {x : E | kerFun (𝕜 := ℝ) H x (1 : ℝ) ∈ Metric.ball d r} := by
    intro d r
    have hF : Measurable (fun x : E => (kerFun (𝕜 := ℝ) H x (1 : ℝ)) x - 2 * d x + ‖d‖ ^ 2) := by
      have hdiag : Measurable (fun x : E => (kerFun (𝕜 := ℝ) H x (1 : ℝ)) x) :=
        diag_meas hm
      exact (hdiag.sub ((measurable_of_mem hm d).const_mul 2)).add_const _
    by_cases hr : 0 < r
    · have : {x : E | kerFun (𝕜 := ℝ) H x (1 : ℝ) ∈ Metric.ball d r} =
          {x : E | (kerFun (𝕜 := ℝ) H x (1 : ℝ)) x - 2 * d x + ‖d‖ ^ 2 < r ^ 2} := by
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
        rw [← norm_sq_k_sub]
        constructor
        · intro h
          exact pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
        · intro h
          exact lt_of_pow_lt_pow_left₀ 2 hr.le h
      rw [this]
      exact measurableSet_lt hF measurable_const
    · have : {x : E | kerFun (𝕜 := ℝ) H x (1 : ℝ) ∈ Metric.ball d r} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (not_lt.mp hr) dist_nonneg
      rw [this]
      exact MeasurableSet.empty
  refine measurable_of_isOpen fun U hU => ?_
  have hunion : (fun x : E => kerFun (𝕜 := ℝ) H x (1 : ℝ)) ⁻¹' U =
      ⋃ (d : D) (m : ℕ) (_ : Metric.ball (d : H) (1 / ((m : ℝ) + 1)) ⊆ U),
        {x : E | kerFun (𝕜 := ℝ) H x (1 : ℝ) ∈ Metric.ball (d : H) (1 / ((m : ℝ) + 1))} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU _ hx
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (half_pos hε)
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨d, hdD, hd⟩ := hDd.exists_dist_lt (kerFun (𝕜 := ℝ) H x (1 : ℝ)) hpos
      refine ⟨⟨d, hdD⟩, m, ?_, ?_⟩
      · intro z hz
        apply hεU
        rw [Metric.mem_ball] at hz ⊢
        have h1 := dist_triangle z d (kerFun (𝕜 := ℝ) H x (1 : ℝ))
        rw [dist_comm d] at h1
        generalize 1 / ((m : ℝ) + 1) = r at *
        linarith
      · rw [Metric.mem_ball]; exact hd
    · rintro ⟨d, m, hsub, hx⟩
      exact hsub hx
  rw [hunion]
  exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => hball _ _

end OMA.S_mo_231729_proof

open OMA.S_mo_231729_proof in
theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  intro E _ H _ _ _ _ _ hm C hC μ _
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have hbound : ∀ x : E, ‖kerFun (𝕜 := ℝ) H x (1 : ℝ)‖ ≤ Real.sqrt C := by
    intro x
    have h1 := norm_sq_k (H := H) x
    have h2 : |‖kerFun (𝕜 := ℝ) H x (1 : ℝ)‖| ≤ Real.sqrt C := by
      apply Real.abs_le_sqrt
      rw [h1]
      exact le_trans (le_abs_self _) (hC x x)
    rwa [abs_of_nonneg (norm_nonneg _)] at h2
  have hint : Integrable (fun x : E => kerFun (𝕜 := ℝ) H x (1 : ℝ)) μ :=
    Integrable.of_bound (measurable_k hm).aestronglyMeasurable (Real.sqrt C)
      (ae_of_all _ hbound)
  have hf : ∀ f : H, ∫ x, f x ∂μ = ⟪f, ∫ x, kerFun (𝕜 := ℝ) H x (1 : ℝ) ∂μ⟫ := by
    intro f
    rw [← integral_inner hint]
    simp_rw [inner_k]
  refine ⟨hint, hf, ?_⟩
  intro y
  have h3 := hf (kerFun (𝕜 := ℝ) H y (1 : ℝ))
  rw [real_inner_comm, inner_k] at h3
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h4 : (kerFun (𝕜 := ℝ) H y (1 : ℝ)) x = (kerFun (𝕜 := ℝ) H x (1 : ℝ)) y := by
    rw [← inner_k x (kerFun (𝕜 := ℝ) H y (1 : ℝ)), real_inner_comm, inner_k]
  exact h4
