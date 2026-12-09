import OMAStatements.S_mo_347449

open OMA.S_mo_347449
open Set Filter Topology Metric

theorem mo347449_gr (K e T : ℝ) (hK : 0 ≤ K) (he : 0 ≤ e) :
    gronwallBound 0 K e T ≤ e * T * Real.exp (K * T) := by
  unfold gronwallBound
  split_ifs with h
  · subst h
    simp
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have h2 := Real.exp_pos (K * T)
    have h3 := Real.add_one_le_exp (-(K * T))
    have h4 : Real.exp (-(K * T)) * Real.exp (K * T) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h2.le]
    calc 0 * Real.exp (K * T) + e / K * (Real.exp (K * T) - 1)
        = e / K * (Real.exp (K * T) - 1) := by ring
      _ ≤ e / K * (K * T * Real.exp (K * T)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg he hK)
      _ = e * T * Real.exp (K * T) := by field_simp

theorem mo347449_fwd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) (M : E →L[ℝ] E) (p : E) (hp : v p = 0) (hv : HasFDerivAt v M p)
    (φ : ℝ → E → E) (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ h : E, ‖h‖ < ρ →
      ‖φ T (p + h) - p - NormedSpace.exp (T • M) h‖ ≤
        ε * (Real.exp ((‖M‖ + 1) * T) * (T * Real.exp (‖M‖ * T))) * ‖h‖ := by
  set L : ℝ := ‖M‖ + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  have hlo := hv.isLittleO
  have hloc : ∃ δ > 0, ∀ x, dist x p < δ →
      ‖v x‖ ≤ L * ‖x - p‖ ∧ ‖v x - M (x - p)‖ ≤ ε * ‖x - p‖ := by
    have e1 : ∀ᶠ x in 𝓝 p, ‖v x - v p - M (x - p)‖ ≤ 1 * ‖x - p‖ := hlo.def one_pos
    have e2 : ∀ᶠ x in 𝓝 p, ‖v x - v p - M (x - p)‖ ≤ ε * ‖x - p‖ := hlo.def hε
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨a, b⟩ := H hx
    rw [hp, sub_zero] at a b
    refine ⟨?_, b⟩
    calc ‖v x‖ = ‖(v x - M (x - p)) + M (x - p)‖ := by rw [sub_add_cancel]
      _ ≤ ‖v x - M (x - p)‖ + ‖M (x - p)‖ := norm_add_le _ _
      _ ≤ 1 * ‖x - p‖ + ‖M‖ * ‖x - p‖ := add_le_add a (M.le_opNorm _)
      _ = L * ‖x - p‖ := by rw [hL]; ring
  obtain ⟨δ, hδ, hb⟩ := hloc
  refine ⟨δ / Real.exp (L * T), div_pos hδ (Real.exp_pos _), fun h hh => ?_⟩
  have hE : Real.exp (L * T) * ‖h‖ < δ := by
    rw [lt_div_iff₀ (Real.exp_pos _)] at hh
    linarith
  set z : ℝ → E := fun s => φ s (p + h) - p with hzdef
  have hz : ∀ s, HasDerivAt z (v (p + z s)) s := by
    intro s
    have h1 := (hφ (p + h) s).sub_const p
    have e : p + z s = φ s (p + h) := by simp [hzdef]
    rw [e]
    exact h1
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  have hz0 : z 0 = h := by simp [hzdef, h0]
  have claim1 : ∀ s ∈ Icc (0:ℝ) T, ‖z s‖ ≤ Real.exp (L * s) * ‖h‖ := by
    have key : Icc (0:ℝ) T ⊆ {s | ‖z s‖ ≤ Real.exp (L * s) * ‖h‖} := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      · exact (isClosed_le (continuous_norm.comp hzc) (by fun_prop)).inter isClosed_Icc
      · simp [hz0]
      · intro x hx
        have hxS : ‖z x‖ ≤ Real.exp (L * x) * ‖h‖ := hx.1
        have hxT : x < T := hx.2.2
        have hx1 : ‖z x‖ < δ := by
          calc ‖z x‖ ≤ Real.exp (L * x) * ‖h‖ := hxS
            _ ≤ Real.exp (L * T) * ‖h‖ := by
                have : L * x ≤ L * T := mul_le_mul_of_nonneg_left hxT.le hL0
                gcongr
            _ < δ := hE
        have hev : ∀ᶠ s in 𝓝 x, ‖z s‖ < δ :=
          (continuous_norm.comp hzc).continuousAt.eventually_lt continuousAt_const hx1
        obtain ⟨η, hη, hηH⟩ := Metric.eventually_nhds_iff.1 hev
        have hbound : ∀ s ∈ Ico x (x + η / 2), ‖v (p + z s)‖ ≤ L * ‖z s‖ + 0 := by
          intro s hs'
          have hs1 : ‖z s‖ < δ := by
            have : dist s x < η := by
              rw [Real.dist_eq, abs_lt]
              constructor <;> linarith [hs'.1, hs'.2]
            exact hηH this
          have := (hb (p + z s) (by rw [dist_eq_norm]; simpa using hs1)).1
          simpa using this
        have hG : ∀ s ∈ Icc x (x + η / 2), ‖z s‖ ≤ Real.exp (L * s) * ‖h‖ := by
          intro s hs
          have h5 := norm_le_gronwallBound_of_norm_deriv_right_le (f := z)
            (f' := fun s => v (p + z s)) (δ := Real.exp (L * x) * ‖h‖) (K := L) (ε := 0)
            (a := x) (b := x + η / 2) hzc.continuousOn (fun s _ => (hz s).hasDerivWithinAt)
            hxS hbound s hs
          rw [gronwallBound_ε0] at h5
          have e : Real.exp (L * s) = Real.exp (L * x) * Real.exp (L * (s - x)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e]
          calc ‖z s‖ ≤ Real.exp (L * x) * ‖h‖ * Real.exp (L * (s - x)) := h5
            _ = _ := by ring
        have hη2 : x < x + η / 2 := by linarith
        filter_upwards [Ioo_mem_nhdsGT hη2] with s hs
        exact hG s ⟨hs.1.le, hs.2.le⟩
    exact fun s hs => key hs
  have claim2 : ∀ s ∈ Icc (0:ℝ) T, ‖z s‖ ≤ Real.exp (L * T) * ‖h‖ ∧ ‖z s‖ < δ := by
    intro s hs
    have h1 : ‖z s‖ ≤ Real.exp (L * T) * ‖h‖ := by
      refine (claim1 s hs).trans ?_
      have : L * s ≤ L * T := mul_le_mul_of_nonneg_left hs.2 hL0
      gcongr
    exact ⟨h1, lt_of_le_of_lt h1 hE⟩
  set y : ℝ → E := fun s => NormedSpace.exp (s • M) h with hydef
  have hy : ∀ s, HasDerivAt y (M (y s)) s := by
    intro s
    have := (hasDerivAt_exp_smul_const' M s).clm_apply (hasDerivAt_const s h)
    simpa [hydef] using this
  set d : ℝ → E := fun s => z s - y s with hddef
  have hd : ∀ s, HasDerivAt d (v (p + z s) - M (y s)) s := fun s => (hz s).sub (hy s)
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hd0 : ‖d 0‖ ≤ 0 := by simp [hddef, hz0, hydef]
  have hdb : ∀ s ∈ Ico (0:ℝ) T, ‖v (p + z s) - M (y s)‖ ≤
      ‖M‖ * ‖d s‖ + ε * (Real.exp (L * T) * ‖h‖) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := claim2 s ⟨hs.1, hs.2.le⟩
    have hq := (hb (p + z s) (by rw [dist_eq_norm]; simpa using hs2)).2
    rw [add_sub_cancel_left] at hq
    have e : v (p + z s) - M (y s) = (v (p + z s) - M (z s)) + M (d s) := by
      simp only [hddef, map_sub]; abel
    rw [e]
    calc ‖(v (p + z s) - M (z s)) + M (d s)‖
        ≤ ‖v (p + z s) - M (z s)‖ + ‖M (d s)‖ := norm_add_le _ _
      _ ≤ ε * ‖z s‖ + ‖M‖ * ‖d s‖ := add_le_add hq (M.le_opNorm _)
      _ ≤ ε * (Real.exp (L * T) * ‖h‖) + ‖M‖ * ‖d s‖ := by gcongr
      _ = _ := by ring
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := d)
    (f' := fun s => v (p + z s) - M (y s)) (δ := 0) (K := ‖M‖)
    (ε := ε * (Real.exp (L * T) * ‖h‖)) (a := 0) (b := T) hdc.continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) hd0 hdb T ⟨hT, le_rfl⟩
  have hfin := mo347449_gr ‖M‖ (ε * (Real.exp (L * T) * ‖h‖)) T (norm_nonneg _) (by positivity)
  rw [sub_zero] at hG
  calc ‖φ T (p + h) - p - NormedSpace.exp (T • M) h‖ = ‖d T‖ := rfl
    _ ≤ _ := hG.trans hfin
    _ = _ := by ring

theorem mo347449_hasFDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) (M : E →L[ℝ] E) (p : E) (hp : v p = 0) (hv : HasFDerivAt v M p)
    (φ : ℝ → E → E) (h0 : ∀ x, φ 0 x = x)
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (T : ℝ) (hT : 0 ≤ T) : HasFDerivAt (φ T) (NormedSpace.exp (T • M)) p := by
  set C : ℝ := Real.exp ((‖M‖ + 1) * T) * (T * Real.exp (‖M‖ * T)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hφp : φ T p = p := by
    obtain ⟨ρ, hρ, H⟩ := mo347449_fwd v M p hp hv φ h0 hφ T hT 1 one_pos
    have h2 := H 0 (by simpa using hρ)
    rw [add_zero, map_zero, sub_zero, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨ρ, hρ, H⟩ := mo347449_fwd v M p hp hv φ h0 hφ T hT (c / (C + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hρ] with h hh
  have hh' : ‖h‖ < ρ := by simpa using hh
  have h3 := H h hh'
  rw [hφp]
  have h4 : c / (C + 1) * C ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖φ T (p + h) - p - NormedSpace.exp (T • M) h‖ ≤ c / (C + 1) * C * ‖h‖ := h3
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hp φ h0 hφ t
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hvd : HasFDerivAt v (fderiv ℝ v p) p :=
    ((hv.differentiable one_ne_zero) p).hasFDerivAt
  rcases le_or_gt 0 t with ht | ht
  · exact mo347449_hasFDeriv v _ p hp hvd φ h0 hφ t ht
  · have key := mo347449_hasFDeriv (fun x => - v x) (-(fderiv ℝ v p)) p (by simp [hp]) hvd.neg
      (fun s x => φ (-s) x) (by simpa using h0)
      (fun x s => by
        have h5 := (hφ x (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h5)
      (-t) (by linarith)
    simpa [neg_smul, smul_neg] using key
