import OMAStatements.S_mo_394958

open OMA.S_mo_394958

private lemma central_factor_key {X : Type*} [Group X]
    (cg ch cgh xg xh xgh ug uh ugh : X)
    (hch : ∀ z, ch * z = z * ch)
    (hcgh : ∀ z, cgh * z = z * cgh)
    (hf : ∀ z, (ug * uh * ugh⁻¹) * z = z * (ug * uh * ugh⁻¹)) :
    (cg * xg * ug) * (ch * xh * uh) * (cgh * xgh * ugh)⁻¹ *
        (ug * uh * ugh⁻¹)⁻¹ =
      (cg * ch * cgh⁻¹) * (xg * ug * xh * ug⁻¹ * xgh⁻¹) := by
  have hcgh' : ∀ z, cgh⁻¹ * z = z * cgh⁻¹ := by
    intro z
    apply mul_left_cancel (a := cgh)
    calc
      cgh * (cgh⁻¹ * z) = z := by group
      _ = z * cgh * cgh⁻¹ := by group
      _ = cgh * z * cgh⁻¹ := by rw [← hcgh z]
      _ = cgh * (z * cgh⁻¹) := by group
  have h₁ : (xg * ug) * (ch * xh * uh) = ch * (xg * ug * xh * uh) := by
    calc
      _ = ((xg * ug) * ch) * (xh * uh) := by group
      _ = (ch * (xg * ug)) * (xh * uh) := by rw [← hch (xg * ug)]
      _ = _ := by group
  have hW :
      (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) * (ug * uh * ugh⁻¹)⁻¹ =
        xg * ug * xh * ug⁻¹ * xgh⁻¹ := by
    calc
      _ = xg * ug * xh * (ug⁻¹ * (ug * uh * ugh⁻¹)) *
          xgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = xg * ug * xh * ug⁻¹ *
          ((ug * uh * ugh⁻¹) * xgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹) := by group
      _ = xg * ug * xh * ug⁻¹ *
          (xgh⁻¹ * (ug * uh * ugh⁻¹) * (ug * uh * ugh⁻¹)⁻¹) := by
            rw [hf xgh⁻¹]
      _ = _ := by group
  have hL :
      (cg * xg * ug) * (ch * xh * uh) * (cgh * xgh * ugh)⁻¹ *
          (ug * uh * ugh⁻¹)⁻¹ =
        (cg * ch * cgh⁻¹) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
          (ug * uh * ugh⁻¹)⁻¹ := by
    calc
      _ = cg * ((xg * ug) * (ch * xh * uh)) *
          (ugh⁻¹ * xgh⁻¹ * cgh⁻¹) * (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = cg * (ch * (xg * ug * xh * uh)) *
          (ugh⁻¹ * xgh⁻¹ * cgh⁻¹) * (ug * uh * ugh⁻¹)⁻¹ := by rw [h₁]
      _ = (cg * ch) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
          cgh⁻¹ * (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = (((cg * ch) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹)) * cgh⁻¹) *
          (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = (cgh⁻¹ * ((cg * ch) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹))) *
          (ug * uh * ugh⁻¹)⁻¹ := by
            rw [← hcgh' ((cg * ch) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹))]
      _ = (cgh⁻¹ * (cg * ch)) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
          (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = ((cg * ch) * cgh⁻¹) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
          (ug * uh * ugh⁻¹)⁻¹ := by rw [hcgh' (cg * ch)]
  calc
    _ = (cg * ch * cgh⁻¹) * (xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
        (ug * uh * ugh⁻¹)⁻¹ := hL
    _ = (cg * ch * cgh⁻¹) *
        ((xg * ug * xh * uh * ugh⁻¹ * xgh⁻¹) *
          (ug * uh * ugh⁻¹)⁻¹) := by group
    _ = _ := by rw [hW]

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s _ _ a _ p _ hcent u v t hu hv ht
  let c : G → X := fun g => t g * (v g * u g)⁻¹
  have hc (g : G) : p (c g) = 1 := by
    simp [c, hu, hv, ht]
  let b : G → p.ker := fun g => ⟨c g, hc g⟩
  refine ⟨b, ?_⟩
  intro g h
  have ht_c (i : G) : c i * v i * u i = t i := by
    simp [c, mul_assoc]
  have hbc (i : G) (z : X) : c i * z = z * c i := by
    simpa only [b] using hcent (b i) z
  have hfu : p (fac u g h) = 1 := by
    simp [fac, hu]
  have hfc (z : X) : fac u g h * z = z * fac u g h :=
    hcent ⟨fac u g h, hfu⟩ z
  simp only [fac]
  rw [← ht_c g, ← ht_c h, ← ht_c (g * h)]
  simpa only [b, mul_assoc] using
    (central_factor_key (c g) (c h) (c (g * h))
      (v g) (v h) (v (g * h)) (u g) (u h) (u (g * h))
      (hbc h) (hbc (g * h))
      (fun z => by simpa only [fac] using hfc z))
