import OMAStatements.S_mo_403700

open OMA.S_mo_403700

private lemma mo403700_inv_le_of_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ :=
  (inv_le_inv₀ hb ha).2 hab

private lemma mo403700_inv_lt_of_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) : b⁻¹ < a⁻¹ :=
  (inv_lt_inv₀ hb ha).2 hab

private lemma mo403700_inv_le_of_neg {a b : ℚ} (ha : a < 0) (hb : b < 0)
    (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have h := mo403700_inv_le_of_pos (a := -b) (b := -a) (neg_pos.mpr hb)
    (neg_pos.mpr ha) (neg_le_neg hab)
  simpa only [inv_neg, neg_le_neg_iff] using h

private lemma mo403700_inv_lt_of_neg {a b : ℚ} (ha : a < 0) (hb : b < 0)
    (hab : a < b) : b⁻¹ < a⁻¹ := by
  have h := mo403700_inv_lt_of_pos (a := -b) (b := -a) (neg_pos.mpr hb)
    (neg_pos.mpr ha) (neg_lt_neg hab)
  simpa only [inv_neg, neg_lt_neg_iff] using h

private def mo403700T (i : I) : I where
  l := i.r⁻¹
  r := i.l⁻¹
  lt := by
    rcases i.sep with h | h
    · have hr : 0 < i.r := h.trans i.lt
      exact (inv_lt_inv₀ hr h).2 i.lt
    · have hl : i.l < 0 := i.lt.trans h
      have hn : (-i.l)⁻¹ < (-i.r)⁻¹ :=
        (inv_lt_inv₀ (neg_pos.mpr hl) (neg_pos.mpr h)).2 (neg_lt_neg i.lt)
      simpa only [inv_neg, neg_lt_neg_iff] using hn
  sep := by
    rcases i.sep with h | h
    · exact Or.inl (inv_pos.mpr (h.trans i.lt))
    · exact Or.inr (inv_lt_zero.mpr (i.lt.trans h))

private lemma mo403700T_involutive : Function.Involutive mo403700T := by
  intro i
  cases i
  simp [mo403700T]

private lemma mo403700T_inside {i j : I} (h : Inside i j) :
    Inside (mo403700T i) (mo403700T j) := by
  change j.l ≤ i.l ∧ i.r ≤ j.r at h
  change j.r⁻¹ ≤ i.r⁻¹ ∧ i.l⁻¹ ≤ j.l⁻¹
  rcases i.sep with hi | hi
  · have hir : 0 < i.r := hi.trans i.lt
    have hjr : 0 < j.r := hir.trans_le h.2
    have hjl : 0 < j.l := by
      rcases j.sep with hj | hj
      · exact hj
      · linarith
    exact ⟨mo403700_inv_le_of_pos hir hjr h.2,
      mo403700_inv_le_of_pos hjl hi h.1⟩
  · have hil : i.l < 0 := i.lt.trans hi
    have hjl : j.l < 0 := h.1.trans_lt hil
    have hjr : j.r < 0 := by
      rcases j.sep with hj | hj
      · linarith
      · exact hj
    exact ⟨mo403700_inv_le_of_neg hi hjr h.2,
      mo403700_inv_le_of_neg hjl hil h.1⟩

private lemma mo403700T_wayIn {i j : I} (h : WayIn i j) :
    WayIn (mo403700T i) (mo403700T j) := by
  change j.l < i.l ∧ i.r < j.r at h
  change j.r⁻¹ < i.r⁻¹ ∧ i.l⁻¹ < j.l⁻¹
  rcases i.sep with hi | hi
  · have hir : 0 < i.r := hi.trans i.lt
    have hjr : 0 < j.r := hir.trans h.2
    have hjl : 0 < j.l := by
      rcases j.sep with hj | hj
      · exact hj
      · linarith
    exact ⟨mo403700_inv_lt_of_pos hir hjr h.2,
      mo403700_inv_lt_of_pos hjl hi h.1⟩
  · have hil : i.l < 0 := i.lt.trans hi
    have hjl : j.l < 0 := h.1.trans hil
    have hjr : j.r < 0 := by
      rcases j.sep with hj | hj
      · linarith
      · exact hj
    exact ⟨mo403700_inv_lt_of_neg hi hjr h.2,
      mo403700_inv_lt_of_neg hjl hil h.1⟩

private def mo403700Model (F : Type) [Order.Frame F] (m : Model F) : Model F where
  v i := m.v (mo403700T i)
  total := by
    apply top_unique
    rw [← m.total]
    refine iSup_le fun i => ?_
    refine le_iSup_of_le (mo403700T i) ?_
    rw [mo403700T_involutive i]
  mono := by
    intro i j hij
    exact m.mono _ _ (mo403700T_inside hij)
  inter := by
    intro i j
    refine (m.inter (mo403700T i) (mo403700T j)).trans ?_
    refine iSup_le fun k => ?_
    refine iSup_le fun hk => ?_
    have hk' : Inside (mo403700T k) i ∧ Inside (mo403700T k) j := by
      constructor
      · have h := mo403700T_inside hk.1
        rwa [mo403700T_involutive i] at h
      · have h := mo403700T_inside hk.2
        rwa [mo403700T_involutive j] at h
    refine le_iSup_of_le (mo403700T k) ?_
    refine le_iSup_of_le hk' ?_
    rw [mo403700T_involutive k]
  round := by
    intro i
    refine (m.round (mo403700T i)).trans ?_
    refine iSup_le fun k => ?_
    refine iSup_le fun hk => ?_
    have hk' : WayIn (mo403700T k) i := by
      have h := mo403700T_wayIn hk
      rwa [mo403700T_involutive i] at h
    refine le_iSup_of_le (mo403700T k) ?_
    refine le_iSup_of_le hk' ?_
    rw [mo403700T_involutive k]
  glue := by
    intro i j k hik hjk hij
    rw [sup_comm]
    refine m.glue (mo403700T j) (mo403700T i) (mo403700T k) ?_ ?_ ?_
    · change j.r⁻¹ = k.r⁻¹
      rw [hjk]
    · change i.l⁻¹ = k.l⁻¹
      rw [hik]
    · change i.r⁻¹ < j.l⁻¹
      rcases k.sep with hk | hk
      · have hil : 0 < i.l := by
          rw [hik]
          exact hk
        have hir : 0 < i.r := hil.trans i.lt
        have hkr : 0 < k.r := hk.trans k.lt
        have hjr : 0 < j.r := by
          rw [hjk]
          exact hkr
        have hjl : 0 < j.l := by
          rcases j.sep with hj | hj
          · exact hj
          · linarith
        exact mo403700_inv_lt_of_pos hjl hir hij
      · have hjr : j.r < 0 := by
          rw [hjk]
          exact hk
        have hjl : j.l < 0 := j.lt.trans hjr
        have hkl : k.l < 0 := k.lt.trans hk
        have hil : i.l < 0 := by
          rw [hik]
          exact hkl
        have hir : i.r < 0 := by
          rcases i.sep with hi | hi
          · linarith
          · exact hi
        exact mo403700_inv_lt_of_neg hjl hir hij

theorem OMA.solution : type_of% @OMA.S_mo_403700.main := by
  refine ⟨mo403700T, ?_, mo403700T_involutive, ?_⟩
  · intro i
    exact ⟨rfl, rfl⟩
  · intro F _ m
    exact ⟨mo403700Model F m, fun _ => rfl⟩
