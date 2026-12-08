import OMAStatements.S_mo_414916

open OMA.S_mo_414916

lemma mem_lattice (τ : ℂ) (n m : ℤ) : (n : ℂ) + m * τ ∈ lattice τ := by
  have h1 : (1 : ℂ) ∈ lattice τ := AddSubgroup.subset_closure (by simp)
  have h2 : τ ∈ lattice τ := AddSubgroup.subset_closure (by simp)
  have a := AddSubgroup.zsmul_mem _ h1 n
  have b := AddSubgroup.zsmul_mem _ h2 m
  have := AddSubgroup.add_mem _ a b
  simpa using this

lemma hol_shift (τ : ℂ) (g : Torus τ → ℂ) (z : ℂ) (n m : ℤ) :
    g (QuotientAddGroup.mk (z + ((n : ℂ) + m * τ))) = g (QuotientAddGroup.mk z) := by
  congr 1
  rw [QuotientAddGroup.eq]
  have := (lattice τ).neg_mem (mem_lattice τ n m)
  simpa [add_comm] using this

lemma hol_bounded (τ : ℂ) (hτ : 0 < τ.im) (g : Torus τ → ℂ) (hg : IsHol τ g) :
    ∃ C, ∀ z : ℂ, ‖g (QuotientAddGroup.mk z)‖ ≤ C := by
  let P : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ) '' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
  have hPc : IsCompact P := by
    apply IsCompact.image (isCompact_Icc.prod isCompact_Icc)
    fun_prop
  obtain ⟨C, hC⟩ := hPc.exists_bound_of_continuousOn (hg.continuous.continuousOn)
  refine ⟨C, fun z => ?_⟩
  set b : ℝ := z.im / τ.im with hb
  set a : ℝ := z.re - b * τ.re with ha
  have hz : z = (a : ℂ) + (b : ℂ) * τ := by
    apply Complex.ext
    · simp [ha]
    · simp only [ha, hb, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
      field_simp
      ring
  set w : ℂ := z - (((⌊a⌋ : ℤ) : ℂ) + ((⌊b⌋ : ℤ) : ℂ) * τ) with hw
  have hwP : w ∈ P := by
    refine ⟨(Int.fract a, Int.fract b), ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩,
      ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩⟩, ?_⟩
    simp only [hw, Int.fract]
    conv_rhs => rw [hz]
    push_cast
    ring
  have : g (QuotientAddGroup.mk z) = g (QuotientAddGroup.mk w) := by
    have := hol_shift τ g w ⌊a⌋ ⌊b⌋
    rw [← this]
    congr 2
    simp [hw]
  rw [this]
  exact hC w hwP

theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  refine ⟨⟨fun _ => 0, ?_, ?_⟩, ?_⟩
  · unfold IsHol
    exact differentiable_const _
  · intro g hg hg0
    refine ⟨fun _ => 0, ?_, ?_⟩
    · unfold IsHol
      exact differentiable_const _
    · have hz : ∀ x : Torus τ, g x = 0 := by
        intro x
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨C, hC⟩ := hol_bounded τ hτ g hg
        have hconst := Differentiable.apply_eq_apply_of_bounded hg
          (Metric.isBounded_iff_subset_closedBall (0:ℂ) |>.mpr ⟨C, by
            rintro _ ⟨y, rfl⟩
            simpa using hC y⟩) z 0
        rw [hconst]
        simpa using hg0
      funext x
      simp [hz x]
  · rintro ⟨F, hF, hpre, hd⟩
    obtain ⟨C, hC⟩ := hol_bounded τ hτ F hF
    have h0 : F 0 = 0 := by
      have : (0 : Torus τ) ∈ F ⁻¹' {0} := by rw [hpre]; rfl
      simpa using this
    have hconst : (fun z : ℂ => F (QuotientAddGroup.mk z)) = fun _ => 0 := by
      funext z
      have := Differentiable.apply_eq_apply_of_bounded hF
        (Metric.isBounded_iff_subset_closedBall (0:ℂ) |>.mpr ⟨C, by
          rintro _ ⟨y, rfl⟩
          simpa using hC y⟩) z 0
      rw [this]
      simpa using h0
    apply hd
    rw [hconst]
    simp
