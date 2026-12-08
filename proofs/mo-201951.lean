import OMAStatements.S_mo_201951

open OMA.S_mo_201951

namespace OMA.P201951

theorem sum_sq {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (h : ‖s‖ = 1) : ∑ j, (s j) ^ 2 = 1 := by
  have h1 : ‖s‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1

theorem pair_le {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (h : ‖s‖ = 1) (i j : Fin d) (hij : i ≠ j) :
    (s i) ^ 2 + (s j) ^ 2 ≤ 1 := by
  have h1 := sum_sq s h
  have h2 : ∑ k ∈ ({i, j} : Finset (Fin d)), (s k) ^ 2 ≤ ∑ k, (s k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
  rw [Finset.sum_pair hij] at h2
  linarith

/-- the five points -/
noncomputable def pts {d : ℕ} (i0 i1 : Fin d) : Fin 5 → EuclideanSpace ℝ (Fin d) :=
  fun k => EuclideanSpace.single (if k = 0 then i0 else i1) (![7, 1, 2, 3, 4] k : ℝ)

theorem inner_pts {d : ℕ} (i0 i1 : Fin d) (s : EuclideanSpace ℝ (Fin d)) (k : Fin 5) :
    inner ℝ (pts i0 i1 k) s = (![7, 1, 2, 3, 4] k : ℝ) * s (if k = 0 then i0 else i1) := by
  unfold pts
  rw [EuclideanSpace.inner_single_left]
  simp

theorem norm_pts {d : ℕ} (i0 i1 : Fin d) (k : Fin 5) :
    ‖pts i0 i1 k‖ = (![7, 1, 2, 3, 4] k : ℝ) := by
  unfold pts
  rw [PiLp.norm_single]
  fin_cases k <;> simp

theorem sqObj_pts {d : ℕ} (i0 i1 : Fin d) (s : EuclideanSpace ℝ (Fin d)) :
    sqObj (pts i0 i1) s = 79 - 49 * (s i0) ^ 2 - 30 * (s i1) ^ 2 := by
  unfold sqObj
  rw [Fin.sum_univ_five]
  simp only [inner_pts, norm_pts]
  simp
  ring

theorem absObj_pts {d : ℕ} (i0 i1 : Fin d) (s : EuclideanSpace ℝ (Fin d)) :
    absObj (pts i0 i1) s = 7 * Real.sqrt (1 - (s i0) ^ 2) + 10 * Real.sqrt (1 - (s i1) ^ 2) := by
  unfold absObj
  have key : ∀ (c t : ℝ), 0 ≤ c → Real.sqrt (c ^ 2 - (c * t) ^ 2) = c * Real.sqrt (1 - t ^ 2) := by
    intro c t hc
    have : c ^ 2 - (c * t) ^ 2 = c ^ 2 * (1 - t ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hk : ∀ k : Fin 5, Real.sqrt (‖pts i0 i1 k‖ ^ 2 - (inner ℝ (pts i0 i1 k) s) ^ 2) =
      (![7, 1, 2, 3, 4] k : ℝ) * Real.sqrt (1 - (s (if k = 0 then i0 else i1)) ^ 2) := by
    intro k
    rw [inner_pts, norm_pts]
    exact key _ _ (by fin_cases k <;> norm_num)
  rw [Finset.sum_congr rfl (fun k _ => hk k), Fin.sum_univ_five]
  simp
  ring

theorem pts_inj {d : ℕ} (i0 i1 : Fin d) (hne : i0 ≠ i1) : Function.Injective (pts i0 i1) := by
  intro a b h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i1) h
  fin_cases a <;> fin_cases b <;>
    simp [pts, hne, hne.symm] at h0 h1 ⊢

theorem abs_ineq (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1) :
    7 + 3 * |a| ≤ 7 * Real.sqrt (1 - a ^ 2) + 10 * Real.sqrt (1 - b ^ 2) := by
  have hu : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have hu0 : 0 ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_nonneg _
  have hv : |a| ≤ Real.sqrt (1 - b ^ 2) := Real.abs_le_sqrt (by nlinarith)
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  have hsum : 1 ≤ Real.sqrt (1 - a ^ 2) + |a| := by
    by_contra hlt
    push Not at hlt
    nlinarith [abs_nonneg a]
  nlinarith [abs_nonneg a]

theorem single_apply_aux {d : ℕ} (i j : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  simp [PiLp.single_apply]



end OMA.P201951

theorem OMA.solution : type_of% @OMA.S_mo_201951.main := by
  intro d hd
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  refine ⟨5, OMA.P201951.pts i0 i1, OMA.P201951.pts_inj i0 i1 hne, ?_, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single i0 1, by simp, ?_⟩
    intro s hs
    rw [OMA.P201951.sqObj_pts, OMA.P201951.sqObj_pts]
    rw [OMA.P201951.single_apply_aux, OMA.P201951.single_apply_aux]
    have h1 := OMA.P201951.pair_le s hs i0 i1 hne
    simp [hne.symm]
    nlinarith [sq_nonneg (s i1), sq_nonneg (s i0)]
  · refine ⟨EuclideanSpace.single i1 1, by simp, ?_⟩
    intro s hs
    rw [OMA.P201951.absObj_pts, OMA.P201951.absObj_pts]
    rw [OMA.P201951.single_apply_aux, OMA.P201951.single_apply_aux]
    have h1 := OMA.P201951.pair_le s hs i0 i1 hne
    have h2 := OMA.P201951.abs_ineq (s i0) (s i1) h1
    simp [hne]
    nlinarith [abs_nonneg (s i0)]
  · intro s₁ s₂ hs₁ hs₂ hm₁ hm₂
    have e0 : ‖(EuclideanSpace.single i0 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have e1 : ‖(EuclideanSpace.single i1 (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have m1 := hm₁ _ e0
    have m2 := hm₂ _ e1
    rw [OMA.P201951.sqObj_pts, OMA.P201951.sqObj_pts] at m1
    rw [OMA.P201951.absObj_pts, OMA.P201951.absObj_pts] at m2
    rw [OMA.P201951.single_apply_aux, OMA.P201951.single_apply_aux] at m1 m2
    simp [hne, hne.symm] at m1 m2
    have h1 := OMA.P201951.pair_le s₁ hs₁ i0 i1 hne
    have h2 := OMA.P201951.pair_le s₂ hs₂ i0 i1 hne
    have h3 := OMA.P201951.abs_ineq (s₂ i0) (s₂ i1) h2
    have hx : (s₁ i0) ^ 2 = 1 := by nlinarith [sq_nonneg (s₁ i1), sq_nonneg (s₁ i0)]
    have ha : s₂ i0 = 0 := by
      have : |s₂ i0| ≤ 0 := by nlinarith [abs_nonneg (s₂ i0)]
      exact abs_nonpos_iff.mp this
    have hz : ∀ j, j ≠ i0 → s₁ j = 0 := by
      intro j hj
      have := OMA.P201951.pair_le s₁ hs₁ i0 j (Ne.symm hj)
      have : (s₁ j) ^ 2 = 0 := by nlinarith [sq_nonneg (s₁ j)]
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j = i0
    · subst hj
      simp [ha]
    · simp [hz j hj]
