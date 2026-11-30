import OMAStatements.S_mo_218459


theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  intro Pprev Pn P Aprev An A F
    _ _ _ _ _ _ _
    i q δprev δn δ φ ιprev _ _ πn
    _ _ hq_surj hδn_bij hδprev hδn hcomplex hprev _ _ hιprev_πn
  have hφδ : ∀ p : P, φ (δ p) = 0 := by
    intro p
    have h := congrArg (fun f : P →+ F => f p) hcomplex
    simpa [AddMonoidHom.comp_apply] using h
  have hδi : ∀ x : Pprev, δ (i x) = ιprev (δprev x) := by
    intro x
    have h := congrArg (fun f : Pprev →+ A => f x) hδprev
    simpa [AddMonoidHom.comp_apply] using h
  have hπnδ : ∀ p : P, πn (δ p) = δn (q p) := by
    intro p
    have h := congrArg (fun f : P →+ An => f p) hδn
    simpa [AddMonoidHom.comp_apply] using h
  change ∀ a : A, φ a = 0 ↔ ∃ p : P, δ p = a
  intro a
  constructor
  · intro ha
    obtain ⟨pn, hpn⟩ := hδn_bij.surjective (πn a)
    obtain ⟨p, hp⟩ := hq_surj pn
    have hπnδp : πn (δ p) = πn a := by
      calc
        πn (δ p) = δn (q p) := hπnδ p
        _ = δn pn := by rw [hp]
        _ = πn a := hpn
    have hbker : πn (δ p - a) = 0 := by
      simp [map_sub, hπnδp]
    obtain ⟨aprev, haprev⟩ := (hιprev_πn (δ p - a)).mp hbker
    have hφι : φ (ιprev aprev) = 0 := by
      rw [haprev]
      simp [map_sub, hφδ p, ha]
    have haprev_range : ∃ x, δprev x = aprev := by
      have hleft : (φ.comp ιprev) aprev = 0 := by
        simpa [AddMonoidHom.comp_apply] using hφι
      exact (hprev aprev).mp hleft
    obtain ⟨x, hx⟩ := haprev_range
    refine ⟨p - i x, ?_⟩
    calc
      δ (p - i x) = δ p - δ (i x) := by rw [map_sub]
      _ = δ p - ιprev (δprev x) := by rw [hδi x]
      _ = δ p - ιprev aprev := by rw [hx]
      _ = δ p - (δ p - a) := by rw [haprev]
      _ = a := by abel
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact hφδ p
