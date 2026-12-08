import OMAStatements.S_mo_244240

open OMA.S_mo_244240

lemma mo244240_noncompact (E l : ℝ) (hE : 0 ≤ E) : ¬ IsCompact (levelSet E l) := by
  intro h
  obtain ⟨R, hR⟩ := (h.image continuous_fst).bddAbove
  set r : ℝ := max (R + 1) (l ^ 2 + 1) with hr
  have hr1 : l ^ 2 + 1 ≤ r := le_max_right _ _
  have hr2 : R + 1 ≤ r := le_max_left _ _
  have hrpos : 0 < r := by nlinarith [sq_nonneg l]
  have hfrac : l ^ 2 / r ^ 2 ≤ 1 / r := by
    rw [div_le_div_iff₀ (by positivity) hrpos]
    nlinarith [sq_nonneg l]
  have hinv : 0 ≤ 1 / r := by positivity
  have hnn : 0 ≤ 2 * (E + 1 / r) - l ^ 2 / r ^ 2 := by linarith
  have hsq : (Real.sqrt (2 * (E + 1 / r) - l ^ 2 / r ^ 2)) ^ 2 = 2 * (E + 1 / r) - l ^ 2 / r ^ 2 :=
    Real.sq_sqrt hnn
  have hz : ((r, 0, Real.sqrt (2 * (E + 1 / r) - l ^ 2 / r ^ 2), l / r) : ℝ × ℝ × ℝ × ℝ)
      ∈ levelSet E l := by
    refine ⟨Or.inl hrpos.ne', ?_, ?_⟩
    · have h1 : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by
        rw [show r ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring]
        exact Real.sqrt_sq hrpos.le
      show ((Real.sqrt (2 * (E + 1 / r) - l ^ 2 / r ^ 2)) ^ 2 + (l / r) ^ 2) / 2
          - 1 / Real.sqrt (r ^ 2 + 0 ^ 2) = E
      rw [h1, hsq, div_pow]
      ring
    · show r * (l / r) - 0 * Real.sqrt (2 * (E + 1 / r) - l ^ 2 / r ^ 2) = l
      field_simp
      ring
  have := hR ⟨_, hz, rfl⟩
  simp only at this
  linarith

lemma mo244240_bounds (E l : ℝ) (hE : E < 0) (hl : l ≠ 0) (z : ℝ × ℝ × ℝ × ℝ)
    (hz : z ∈ levelSet E l) :
    l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ∧
    Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ≤ 1 / (-E) ∧
    z.2.2.1 ^ 2 + z.2.2.2 ^ 2 ≤ 4 / l ^ 2 := by
  obtain ⟨hne, hH, hL⟩ := hz
  have hl2 : 0 < l ^ 2 := by positivity
  set r := Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) with hr
  have hsum : 0 < z.1 ^ 2 + z.2.1 ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg z.2.1]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg z.1]
  have hrpos : 0 < r := Real.sqrt_pos.mpr hsum
  have hr2 : r ^ 2 = z.1 ^ 2 + z.2.1 ^ 2 := Real.sq_sqrt hsum.le
  set P := z.2.2.1 ^ 2 + z.2.2.2 ^ 2 with hP
  have hPe : P = 2 * E + 2 / r := by
    have : P / 2 - 1 / r = E := hH
    have h2 : 2 / r = 2 * (1 / r) := by ring
    rw [h2]
    linarith
  have hcs : l ^ 2 ≤ r ^ 2 * P := by
    rw [hr2, hP, ← hL]
    nlinarith [sq_nonneg (z.1 * z.2.2.1 + z.2.1 * z.2.2.2)]
  have hrP : r ^ 2 * P = 2 * E * r ^ 2 + 2 * r := by
    rw [hPe]
    field_simp
  have hlr : l ^ 2 / 2 ≤ r := by
    nlinarith [sq_nonneg r]
  have h1r : -E ≤ 1 / r := by
    have : P / 2 - 1 / r = E := hH
    have : 0 ≤ P := by positivity
    linarith
  have hrle : r ≤ 1 / (-E) := by
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h1r hrpos.le
    have h3 : r * (1 / r) = 1 := by field_simp
    nlinarith
  have hPle : P ≤ 4 / l ^ 2 := by
    have h4 : 2 / r ≤ 4 / l ^ 2 := by
      rw [div_le_div_iff₀ hrpos hl2]
      nlinarith
    linarith
  exact ⟨hlr, hrle, hPle⟩

lemma mo244240_compact (E l : ℝ) (hE : E < 0) (hl : l ≠ 0) : IsCompact (levelSet E l) := by
  have hl2 : 0 < l ^ 2 := by positivity
  set A : Set (ℝ × ℝ × ℝ × ℝ) := {z | l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)} with hA
  have hAc : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have hf : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ =>
      (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) A := by
    refine (Continuous.continuousOn (by fun_prop)).sub
      (continuousOn_const.div (Continuous.continuousOn (by fun_prop)) ?_)
    intro z hz
    have hz' : l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) := hz
    exact ne_of_gt (lt_of_lt_of_le (by positivity) hz')
  have hg : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.1 * z.2.2.2 - z.2.1 * z.2.2.1) := by
    fun_prop
  have hS1 := hf.preimage_isClosed_of_isClosed hAc (isClosed_singleton (x := E))
  have hS2 := hg.continuousOn.preimage_isClosed_of_isClosed hS1 (isClosed_singleton (x := l))
  have heq : levelSet E l = (A ∩ (fun z : ℝ × ℝ × ℝ × ℝ =>
      (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) ⁻¹' {E}) ∩
      (fun z : ℝ × ℝ × ℝ × ℝ => z.1 * z.2.2.2 - z.2.1 * z.2.2.1) ⁻¹' {l} := by
    ext z
    constructor
    · intro hz
      have hb := mo244240_bounds E l hE hl z hz
      exact ⟨⟨hb.1, hz.2.1⟩, hz.2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2, h3⟩
      have h1' : l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) := h1
      by_contra hcon
      push Not at hcon
      rw [hcon.1, hcon.2] at h1'
      simp at h1'
      linarith
  have hclosed : IsClosed (levelSet E l) := by
    rw [heq]; exact hS2
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 / (-E) + 4 / l ^ 2 + 1, ?_⟩
  intro z hz
  obtain ⟨hb1, hb2, hb3⟩ := mo244240_bounds E l hE hl z hz
  have hE' : 0 < 1 / (-E) := by
    have : 0 < -E := by linarith
    positivity
  have hl' : 0 < 4 / l ^ 2 := by positivity
  have hsum : z.1 ^ 2 + z.2.1 ^ 2 ≥ 0 := by positivity
  have hq1 : |z.1| ≤ 1 / (-E) :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2.1])) hb2
  have hq2 : |z.2.1| ≤ 1 / (-E) :=
    le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])) hb2
  have hp1 : |z.2.2.1| ≤ 4 / l ^ 2 + 1 := by
    nlinarith [sq_nonneg (|z.2.2.1| - 1), sq_abs z.2.2.1, sq_nonneg z.2.2.2]
  have hp2 : |z.2.2.2| ≤ 4 / l ^ 2 + 1 := by
    nlinarith [sq_nonneg (|z.2.2.2| - 1), sq_abs z.2.2.2, sq_nonneg z.2.2.1]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  constructor
  · intro h
    by_contra hE
    push Not at hE
    exact mo244240_noncompact E l hE h
  · intro hE
    exact mo244240_compact E l hE hl
