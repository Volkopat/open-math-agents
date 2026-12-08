import OMAStatements.S_mo_287690

open OMA.S_mo_287690

private noncomputable def shifted (d t : ℝ) : ℝ :=
  if d < t then t - d else t

private lemma exists_list_bound (h : List (ℝ × ℝ)) :
    ∃ M : ℝ, ∀ qr : ℝ × ℝ, qr ∈ h → qr.1 ≤ M := by
  induction h with
  | nil =>
      exact ⟨0, by simp⟩
  | cons z h ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max z.1 M, ?_⟩
      intro qr hqr
      rcases List.mem_cons.mp hqr with rfl | hqr
      · exact le_max_left _ _
      · exact (hM qr hqr).trans (le_max_right _ _)

private lemma returns_unique
    {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ}
    {h : List (ℝ × ℝ)} {p p' : ℝ × ℝ}
    (hr : Returns step g h p) : Returns step g h p' → p = p' := by
  induction hr generalizing p' with
  | done hs =>
      intro hr'
      cases hr' with
      | done hs' =>
          exact Sum.inl.inj (hs.symm.trans hs')
      | query hs' _ =>
          rw [hs] at hs'
          simp at hs'
  | @query h p q hs hr ih =>
      intro hr'
      cases hr' with
      | done hs' =>
          rw [hs] at hs'
          simp at hs'
      | query hs' hr'' =>
          rw [hs] at hs'
          injection hs' with hqq
          cases hqq
          exact ih hr''

private lemma returns_simulate
    {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ}
    {h : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hr : Returns step g h p) :
    ∃ qs : List (ℝ × ℝ),
      (∀ qr : ℝ × ℝ, qr ∈ qs → qr.2 = g qr.1) ∧
      ∀ g' : ℝ → ℝ, (∀ qr : ℝ × ℝ, qr ∈ qs → g' qr.1 = qr.2) →
        Returns step g' h p := by
  induction hr with
  | done hs =>
      refine ⟨[], by simp, ?_⟩
      intro g' _
      exact Returns.done hs
  | @query h p q hs hr ih =>
      obtain ⟨qs, hqs, hsim⟩ := ih
      refine ⟨(q, g q) :: qs, ?_, ?_⟩
      · intro qr hqr
        rcases List.mem_cons.mp hqr with rfl | hqr
        · rfl
        · exact hqs qr hqr
      · intro g' hagree
        have hq : g' q = g q := by
          have htmp := hagree (q, g q) (by simp)
          exact htmp
        apply Returns.query hs
        rw [hq]
        apply hsim
        intro qr hqr
        exact hagree qr (by simp [hqr])

private lemma shifted_no_error_bound
    (ε a b d : ℝ) (hε : 0 ≤ ε) (hd : |b| + ε < d) :
    ¬ ErrorBound (shifted d) a b ε := by
  intro hbound
  have hb : b ≤ |b| := le_abs_self b
  have hnb : -|b| ≤ b := neg_abs_le b
  have hd0 : 0 < d := by
    nlinarith [abs_nonneg b]
  rcases le_or_gt a 0 with ha | ha
  · let x : ℝ := ε + |b| + 1
    have hx : 0 < x := by
      dsimp [x]
      nlinarith [abs_nonneg b]
    have hax : a * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha hx.le
    have harg : ¬ d < a * x + b := by
      nlinarith
    have he := hbound x hx
    simp only [shifted, if_neg harg] at he
    have hlarge : ε < x - (a * x + b) := by
      dsimp [x] at hax ⊢
      nlinarith
    have hsmall := (abs_le.mp he).2
    linarith
  · rcases eq_or_ne a 1 with ha1 | ha1
    · subst a
      let x : ℝ := d + |b| + 1
      have hx : 0 < x := by
        dsimp [x]
        nlinarith [abs_nonneg b]
      have harg : d < 1 * x + b := by
        simp only [one_mul]
        dsimp [x]
        nlinarith
      have he := hbound x hx
      simp only [one_mul] at harg
      simp only [one_mul, shifted, if_pos harg] at he
      have heq : x - (x + b - d) = d - b := by ring
      rw [heq] at he
      have hle := (abs_le.mp he).2
      nlinarith
    · rcases lt_or_gt_of_ne ha1 with hlt | hgt
      · let X : ℝ := (d + |b| + 1) / a
        let T : ℝ := (ε + |d - b| + 1) / (1 - a)
        have hna : a ≠ 0 := ne_of_gt ha
        have hden : 0 < 1 - a := sub_pos.mpr hlt
        have hnumX : 0 < d + |b| + 1 := by
          nlinarith [abs_nonneg b]
        have hnumT : 0 < ε + |d - b| + 1 := by
          nlinarith [abs_nonneg (d - b)]
        have hX : 0 < X := by
          dsimp [X]
          exact div_pos hnumX ha
        have hT : 0 < T := by
          dsimp [T]
          exact div_pos hnumT hden
        have haX : a * X = d + |b| + 1 := by
          dsimp [X]
          field_simp [hna]
        have hkT : (1 - a) * T = ε + |d - b| + 1 := by
          dsimp [T]
          field_simp [ne_of_gt hden]
        have hbase : d < a * X + b := by
          rw [haX]
          nlinarith
        have haT : 0 < a * T := mul_pos ha hT
        let x : ℝ := X + T
        have hx : 0 < x := add_pos hX hT
        have harg : d < a * x + b := by
          dsimp [x]
          nlinarith
        have he := hbound x hx
        simp only [shifted, if_pos harg] at he
        have hE : x - (a * x + b - d) =
            (1 - a) * X + (ε + |d - b| + 1) + d - b := by
          dsimp [x]
          nlinarith [hkT]
        have hnonneg : 0 ≤ (1 - a) * X :=
          mul_nonneg hden.le hX.le
        have hdb : -|d - b| ≤ d - b := neg_abs_le (d - b)
        have hlarge : ε < x - (a * x + b - d) := by
          rw [hE]
          nlinarith
        have hsmall := (abs_le.mp he).2
        linarith
      · let X : ℝ := (d + |b| + 1) / a
        let T : ℝ := (ε + |d - b| + 1) / (a - 1)
        have hna : a ≠ 0 := ne_of_gt ha
        have hden : 0 < a - 1 := sub_pos.mpr hgt
        have hnumX : 0 < d + |b| + 1 := by
          nlinarith [abs_nonneg b]
        have hnumT : 0 < ε + |d - b| + 1 := by
          nlinarith [abs_nonneg (d - b)]
        have hX : 0 < X := by
          dsimp [X]
          exact div_pos hnumX ha
        have hT : 0 < T := by
          dsimp [T]
          exact div_pos hnumT hden
        have haX : a * X = d + |b| + 1 := by
          dsimp [X]
          field_simp [hna]
        have hkT : (a - 1) * T = ε + |d - b| + 1 := by
          dsimp [T]
          field_simp [ne_of_gt hden]
        have hbase : d < a * X + b := by
          rw [haX]
          nlinarith
        have haT : 0 < a * T := mul_pos ha hT
        let x : ℝ := X + T
        have hx : 0 < x := add_pos hX hT
        have harg : d < a * x + b := by
          dsimp [x]
          nlinarith
        have he := hbound x hx
        simp only [shifted, if_pos harg] at he
        have hE : x - (a * x + b - d) =
            -(a - 1) * X - (ε + |d - b| + 1) + d - b := by
          dsimp [x]
          nlinarith [hkT]
        have hnonneg : 0 ≤ (a - 1) * X :=
          mul_nonneg hden.le hX.le
        have hdb : d - b ≤ |d - b| := le_abs_self (d - b)
        have hlarge : x - (a * x + b - d) < -ε := by
          rw [hE]
          nlinarith
        have hsmall := (abs_le.mp he).1
        linarith

theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε
  rintro ⟨step, hstep⟩
  obtain ⟨p, hp, _⟩ := hstep (fun x : ℝ => x)
  obtain ⟨qs, hqs, hsim⟩ := returns_simulate hp
  obtain ⟨M, hM⟩ := exists_list_bound qs
  let d : ℝ := |M| + |p.2| + ε + 1
  have hd : |p.2| + ε < d := by
    dsimp [d]
    nlinarith [abs_nonneg M]
  have hagree : ∀ qr : ℝ × ℝ, qr ∈ qs → shifted d qr.1 = qr.2 := by
    intro qr hqr
    have hqM : qr.1 ≤ M := hM qr hqr
    have hqle : qr.1 ≤ d := by
      have hMabs : M ≤ |M| := le_abs_self M
      dsimp [d]
      nlinarith [abs_nonneg p.2]
    dsimp [shifted]
    rw [if_neg (not_lt_of_ge hqle)]
    exact (hqs qr hqr).symm
  have hp_shifted : Returns step (shifted d) [] p :=
    hsim (shifted d) hagree
  obtain ⟨p', hp', hqual'⟩ := hstep (shifted d)
  have hpp : p' = p := returns_unique hp' hp_shifted
  subst p'
  have hcomp : ErrorBound (shifted d) 1 d 0 := by
    intro x hx
    have harg : d < (1 : ℝ) * x + d := by
      simp only [one_mul]
      linarith
    simp only [one_mul] at harg
    simp only [one_mul, shifted, if_pos harg]
    simp
  have hout : ErrorBound (shifted d) p.1 p.2 ε := by
    simpa using hqual' 1 d 0 hcomp
  exact shifted_no_error_bound ε p.1 p.2 d hε hd hout
