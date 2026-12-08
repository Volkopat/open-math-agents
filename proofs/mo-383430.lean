import OMAStatements.S_mo_383430

open OMA.S_mo_383430

theorem OMA.solution : type_of% @OMA.S_mo_383430.main := by
  intro L T _ _ _ _ A hDf
  have compact_iff (u : L) : u ∈ compactStab A ↔ A.D u = 0 := by
    simp [compactStab]
  have holo_iff (p : L × L) :
      p ∈ holomorphicStab A ↔ A.D p.1 + A.J (A.D p.2) = 0 := by
    simp [holomorphicStab]
  have first_comparison (p : L × L) :
      p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
        p ∈ holomorphicStab A ∧ (p.1, -p.2) ∈ holomorphicStab A := by
    constructor
    · rintro ⟨hu, hv⟩
      have hu0 := (compact_iff p.1).1 hu
      have hv0 := (compact_iff p.2).1 hv
      constructor
      · apply (holo_iff p).2
        simp [hu0, hv0]
      · apply (holo_iff (p.1, -p.2)).2
        simp [hu0, hv0]
    · rintro ⟨hp, hpn⟩
      have h1 := (holo_iff p).1 hp
      have h2 := (holo_iff (p.1, -p.2)).1 hpn
      simp only [map_neg] at h2
      have hsum : A.D p.1 + A.D p.1 = 0 := by
        calc
          A.D p.1 + A.D p.1 =
              (A.D p.1 + A.J (A.D p.2)) +
                (A.D p.1 + -A.J (A.D p.2)) := by abel
          _ = 0 := by
            rw [h1, h2]
            simp
      have hx : A.D p.1 = 0 := by
        have htwo : (2 : ℝ) • A.D p.1 = 0 := by
          simpa [two_smul] using hsum
        exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
      have hJ : A.J (A.D p.2) = 0 := by
        simpa [hx] using h1
      have hy : A.D p.2 = 0 := by
        have h := congrArg (fun z : T => A.J z) hJ
        have hneg : -A.D p.2 = 0 := by
          simpa only [A.complex, map_zero] using h
        exact neg_eq_zero.mp hneg
      exact ⟨(compact_iff p.1).2 hx, (compact_iff p.2).2 hy⟩
  refine ⟨first_comparison, ?_⟩
  intro b₀ b₁ hnonneg hdef hst
  have D_lie_f (u : L) : A.D ⁅A.f, u⁆ = A.act A.f (A.D u) := by
    rw [A.leibniz, hDf]
    simp
  have holo_consequences (p : L × L) (hp : p ∈ holomorphicStab A) :
      A.J (A.D p.2) = -A.D p.1 ∧ A.J (A.D p.1) = A.D p.2 := by
    have hrel := (holo_iff p).1 hp
    have hx : A.D p.1 = -A.J (A.D p.2) := by
      have h := congrArg (fun z : T => z - A.J (A.D p.2)) hrel
      simpa using h
    have hJy : A.J (A.D p.2) = -A.D p.1 := by
      have h := congrArg (fun z : T => -z) hx
      simpa using h.symm
    have hJx : A.J (A.D p.1) = A.D p.2 := by
      rw [hx, map_neg, A.complex, neg_neg]
    exact ⟨hJy, hJx⟩
  have rotated (p : L × L) (hp : p ∈ holomorphicStab A) :
      (-⁅A.f, p.2⁆, ⁅A.f, p.1⁆) ∈ holomorphicStab A := by
    apply (holo_iff _).2
    have hJx := (holo_consequences p hp).2
    change A.D (-⁅A.f, p.2⁆) + A.J (A.D ⁅A.f, p.1⁆) = 0
    rw [map_neg, D_lie_f p.2, D_lie_f p.1, ← A.equivariant, hJx]
    simp
  have energy (p : L × L) (hp : p ∈ holomorphicStab A) :
      b₀ p.1 (-⁅A.f, p.2⁆) + b₀ p.2 ⁅A.f, p.1⁆ =
        b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2) := by
    obtain ⟨hJy, hJx⟩ := holo_consequences p hp
    have hs2 : b₀ p.1 ⁅A.f, p.2⁆ =
        b₁ (A.D p.1) (A.J (A.D p.2)) := by
      rw [← A.curvature p.2]
      exact (hst p.1 (A.D p.2)).symm
    have hs1 : b₀ p.2 ⁅A.f, p.1⁆ =
        b₁ (A.D p.2) (A.J (A.D p.1)) := by
      rw [← A.curvature p.1]
      exact (hst p.2 (A.D p.1)).symm
    calc
      b₀ p.1 (-⁅A.f, p.2⁆) + b₀ p.2 ⁅A.f, p.1⁆ =
          -b₁ (A.D p.1) (A.J (A.D p.2)) +
            b₁ (A.D p.2) (A.J (A.D p.1)) := by
        rw [map_neg, hs2, hs1]
      _ = b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2) := by
        rw [hJy, hJx]
        simp
  have curved_comparison (p : L × L) :
      p.1 ∈ compactStab A ∧ p.2 ∈ compactStab A ↔
        p ∈ holomorphicStab A ∧ ⁅A.f, p.1⁆ = 0 ∧ ⁅A.f, p.2⁆ = 0 := by
    constructor
    · intro hc
      have hp : p ∈ holomorphicStab A := ((first_comparison p).1 hc).1
      have hd1 := (compact_iff p.1).1 hc.1
      have hd2 := (compact_iff p.2).1 hc.2
      refine ⟨hp, ?_, ?_⟩
      · calc
          ⁅A.f, p.1⁆ = A.E (A.D p.1) := (A.curvature p.1).symm
          _ = 0 := by rw [hd1, map_zero]
      · calc
          ⁅A.f, p.2⁆ = A.E (A.D p.2) := (A.curvature p.2).symm
          _ = 0 := by rw [hd2, map_zero]
    · rintro ⟨hp, hf1, hf2⟩
      have he := energy p hp
      have hsum : b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2) = 0 := by
        rw [← he, hf1, hf2]
        simp
      have hxnonneg := hnonneg (A.D p.1)
      have hynonneg := hnonneg (A.D p.2)
      have hx0 : b₁ (A.D p.1) (A.D p.1) = 0 := by
        linarith
      have hy0 : b₁ (A.D p.2) (A.D p.2) = 0 := by
        linarith
      exact ⟨(compact_iff p.1).2 (hdef _ hx0),
        (compact_iff p.2).2 (hdef _ hy0)⟩
  refine ⟨curved_comparison, ?_⟩
  intro p hp
  exact ⟨rotated p hp, energy p hp⟩
