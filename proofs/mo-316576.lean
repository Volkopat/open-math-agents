import OMAStatements.S_mo_316576

open OMA.S_mo_316576

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  classical
  intro n p ε hε estimate hunit

  have entry_lim (i j : Fin 3) :
      Filter.Tendsto (fun t : ℝ => |Rx t i j - Ry t i j|) (nhds 0) (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ => |Rx t i j - Ry t i j|) 0 := by
      fin_cases i <;> fin_cases j <;> simp [Rx, Ry] <;> fun_prop
    have hzero : |Rx 0 i j - Ry 0 i j| = 0 := by
      fin_cases i <;> fin_cases j <;> simp [Rx, Ry]
    simpa only [ContinuousAt, hzero] using hcont

  have hxres_lim (i : Fin n) :
      Filter.Tendsto
        (fun t : ℝ => ∑ j, ((Rx t).mulVec (p i) j - p i j)^2)
        (nhds 0) (nhds 0) := by
    have hcont : ContinuousAt
        (fun t : ℝ => ∑ j, ((Rx t).mulVec (p i) j - p i j)^2) 0 := by
      simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop
    have hzero : (∑ j, ((Rx 0).mulVec (p i) j - p i j)^2) = 0 := by
      simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa only [ContinuousAt, hzero] using hcont

  have hyres_lim (i : Fin n) :
      Filter.Tendsto
        (fun t : ℝ => ∑ j, ((Ry t).mulVec (p i) j - p i j)^2)
        (nhds 0) (nhds 0) := by
    have hcont : ContinuousAt
        (fun t : ℝ => ∑ j, ((Ry t).mulVec (p i) j - p i j)^2) 0 := by
      simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop
    have hzero : (∑ j, ((Ry 0).mulVec (p i) j - p i j)^2) = 0 := by
      simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa only [ContinuousAt, hzero] using hcont

  have hclose : ∀ᶠ t in nhds (0 : ℝ), ∀ i j, |Rx t i j - Ry t i j| < ε := by
    simp only [Filter.eventually_all]
    intro i j
    exact entry_lim i j (Iio_mem_nhds hε)

  have hxres : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n,
      (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2 := by
    simp only [Filter.eventually_all]
    intro i
    exact hxres_lim i (Iio_mem_nhds (sq_pos_of_pos hε))

  have hyres : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n,
      (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2 := by
    simp only [Filter.eventually_all]
    intro i
    exact hyres_lim i (Iio_mem_nhds (sq_pos_of_pos hε))

  have hclose' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i j, |Rx t i j - Ry t i j| < ε :=
    hclose.filter_mono nhdsWithin_le_nhds
  have hxres' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin n,
      (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2 :=
    hxres.filter_mono nhdsWithin_le_nhds
  have hyres' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin n,
      (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2 :=
    hyres.filter_mono nhdsWithin_le_nhds
  have hpi0 : ∀ᶠ t in nhds (0 : ℝ), t < Real.pi :=
    Iio_mem_nhds Real.pi_pos
  have hpi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < Real.pi :=
    hpi0.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t :=
    self_mem_nhdsWithin

  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t ∧ t < Real.pi ∧
        (∀ i j, |Rx t i j - Ry t i j| < ε) ∧
        (∀ i : Fin n, (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2) ∧
        (∀ i : Fin n, (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2) := by
    filter_upwards [hpos, hpi, hclose', hxres', hyres'] with t ht0 htpi hc hx hy
    exact ⟨ht0, htpi, hc, hx, hy⟩

  rcases hall.exists with ⟨t, ht0, htpi, hclose, hxnear, hynear⟩

  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hc : Real.cos t < 1 := by
    have hle : Real.cos t ≤ 1 := Real.cos_le_one t
    apply lt_of_le_of_ne hle
    intro hEq
    have hs_sq : Real.sin t ^ 2 = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hs0 : Real.sin t = 0 := sq_eq_zero_iff.mp hs_sq
    exact (ne_of_gt hs) hs0

  have hxorth : (Rx t).transpose * Rx t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

  have hyorth : (Ry t).transpose * Ry t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]

  have hxdet : (Rx t).det = 1 := by
    simp [Rx, Matrix.det_fin_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]

  have hydet : (Ry t).det = 1 := by
    simp [Ry, Matrix.det_fin_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]

  have hxfix : ∀ v, (Rx t).mulVec v = v ↔ v 1 = 0 ∧ v 2 = 0 := by
    intro v
    constructor
    · intro h
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
      have h1' := congrArg (fun x : ℝ => x * v 1) h1
      have h2' := congrArg (fun x : ℝ => x * v 2) h2
      have hq : (1 - Real.cos t) * ((v 1)^2 + (v 2)^2) = 0 := by
        nlinarith [h1', h2']
      have hfac : 1 - Real.cos t ≠ 0 := ne_of_gt (sub_pos.mpr hc)
      have hsum : (v 1)^2 + (v 2)^2 = 0 :=
        (mul_eq_zero.mp hq).resolve_left hfac
      have ha : (v 1)^2 = 0 := by
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have hb : (v 2)^2 = 0 := by
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
    · rintro ⟨h1, h2⟩
      funext i
      fin_cases i <;>
        simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]

  have hyfix : ∀ v, (Ry t).mulVec v = v ↔ v 0 = 0 ∧ v 2 = 0 := by
    intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
      have h0' := congrArg (fun x : ℝ => x * v 0) h0
      have h2' := congrArg (fun x : ℝ => x * v 2) h2
      have hq : (1 - Real.cos t) * ((v 0)^2 + (v 2)^2) = 0 := by
        nlinarith [h0', h2']
      have hfac : 1 - Real.cos t ≠ 0 := ne_of_gt (sub_pos.mpr hc)
      have hsum : (v 0)^2 + (v 2)^2 = 0 :=
        (mul_eq_zero.mp hq).resolve_left hfac
      have ha : (v 0)^2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      have hb : (v 2)^2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
      exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
    · rintro ⟨h0, h2⟩
      funext i
      fin_cases i <;>
        simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h2]

  refine ⟨t, ht0, htpi, hxorth, hxdet, hyorth, hydet, hxfix, hyfix,
    hclose, ?_, ?_⟩
  · intro i
    exact ⟨hxnear i, hynear i⟩
  · dsimp only
    let u := estimate (fun i => (p i, p i)) t
    have hu : ∑ j, (u j)^2 = 1 := hunit _ _
    have hu3 : (u 0)^2 + (u 1)^2 + (u 2)^2 = 1 := by
      simpa only [Fin.sum_univ_three] using hu
    change (u 0)^2 ≤ 1/2 ∨ (u 1)^2 ≤ 1/2
    by_cases h0 : (u 0)^2 ≤ 1/2
    · exact Or.inl h0
    by_cases h1 : (u 1)^2 ≤ 1/2
    · exact Or.inr h1
    have h0' : 1/2 < (u 0)^2 := lt_of_not_ge h0
    have h1' : 1/2 < (u 1)^2 := lt_of_not_ge h1
    exfalso
    nlinarith [sq_nonneg (u 2)]
