import OMAStatements.S_mo_445490

open OMA.S_mo_445490

lemma hd_ratio (s δ e x : ℝ) (hs : s < δ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => ((x - s) / (x - δ)) ^ e)
      (((x - s) / (x - δ)) ^ e * (e * ((x - s)⁻¹ - (x - δ)⁻¹))) x := by
  have hxs : x - s ≠ 0 := by intro h; linarith
  have hxd : x - δ ≠ 0 := by intro h; linarith
  have hpos : 0 < (x - s) / (x - δ) := div_pos (by linarith) (by linarith)
  have h1 : HasDerivAt (fun x : ℝ => (x - s) / (x - δ))
      (((1:ℝ) * (x - δ) - (x - s) * 1) / (x - δ) ^ 2) x :=
    ((hasDerivAt_id x).sub_const s).div ((hasDerivAt_id x).sub_const δ) hxd
  have h2 := h1.rpow_const (p := e) (Or.inl hpos.ne')
  convert h2 using 1
  rw [Real.rpow_sub hpos, Real.rpow_one]
  field_simp

lemma hd_t (α β δ x : ℝ) (hαβ : α < β) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => (x - α) / (β - α) * ((β - δ) / (x - δ)))
      ((β - δ) * (α - δ) / ((β - α) * (x - δ) ^ 2)) x := by
  have hxd : x - δ ≠ 0 := by intro h; linarith
  have hba : β - α ≠ 0 := by intro h; linarith
  have h1 : HasDerivAt (fun x : ℝ => (x - α) / (x - δ))
      (((1:ℝ) * (x - δ) - (x - α) * 1) / (x - δ) ^ 2) x :=
    ((hasDerivAt_id x).sub_const α).div ((hasDerivAt_id x).sub_const δ) hxd
  have h2 := h1.const_mul ((β - δ) / (β - α))
  have hfun : (fun x : ℝ => (x - α) / (β - α) * ((β - δ) / (x - δ)))
      = fun y : ℝ => (β - δ) / (β - α) * ((y - α) / (y - δ)) := by
    funext y
    ring
  rw [hfun]
  refine h2.congr_deriv ?_
  field_simp
  ring

lemma hd_tp (α β δ x : ℝ) (hαβ : α < β) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => (β - δ) * (α - δ) / ((β - α) * (x - δ) ^ 2))
      (-2 * ((β - δ) * (α - δ)) / ((β - α) * (x - δ) ^ 3)) x := by
  have hxd : x - δ ≠ 0 := by intro h; linarith
  have hba : β - α ≠ 0 := by intro h; linarith
  have h0 := (((hasDerivAt_id x).sub_const δ).pow 2).const_mul (β - α)
  have h1 : HasDerivAt (fun x : ℝ => (β - α) * (x - δ) ^ 2)
      ((β - α) * (2 * (x - δ))) x := by
    refine h0.congr_deriv ?_
    simp
  have h2 := (hasDerivAt_const x ((β - δ) * (α - δ))).div h1 (by positivity)
  refine h2.congr_deriv ?_
  field_simp
  ring

lemma hd_L (s δ x : ℝ) (hs : s < δ) (hx : δ < x) :
    HasDerivAt (fun x : ℝ => (x - s)⁻¹ - (x - δ)⁻¹)
      (-(1 / (x - s) ^ 2) + 1 / (x - δ) ^ 2) x := by
  have hxs : x - s ≠ 0 := by intro h; linarith
  have hxd : x - δ ≠ 0 := by intro h; linarith
  have h1 := ((hasDerivAt_id' x).sub_const s).inv hxs
  have h2 := ((hasDerivAt_id' x).sub_const δ).inv hxd
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hαβ hβγ hγδ hsum y hy z hz t g a q
  have hd2 : d₂ = 2 - (a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁) := by linarith
  have hy1 : ContDiff ℝ (1 + 1) y := by
    have h11 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [h11]
    exact hy
  obtain ⟨hyd, -, hy2⟩ := contDiff_succ_iff_deriv.mp hy1
  have hy2d : Differentiable ℝ (deriv y) :=
    (hy2.differentiable (by norm_num))
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, ∀ x, L x = a₁ * ((x - α)⁻¹ - (x - δ)⁻¹)
      + b₁ * ((x - β)⁻¹ - (x - δ)⁻¹) + c₁ * ((x - γ)⁻¹ - (x - δ)⁻¹) := ⟨_, fun _ => rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ L : ℝ → ℝ, ∀ x, L x =
      a₁ * (-(1 / (x - α) ^ 2) + 1 / (x - δ) ^ 2)
      + b₁ * (-(1 / (x - β) ^ 2) + 1 / (x - δ) ^ 2)
      + c₁ * (-(1 / (x - γ) ^ 2) + 1 / (x - δ) ^ 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨tp, htp⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = (β - δ) * (α - δ) / ((β - α) * (x - δ) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨tpp, htpp⟩ : ∃ f : ℝ → ℝ, ∀ x,
      f x = -2 * ((β - δ) * (α - δ)) / ((β - α) * (x - δ) ^ 3) := ⟨_, fun _ => rfl⟩
  have hαδ : α < δ := by linarith
  have hβδ : β < δ := by linarith
  have hγδ' : γ < δ := hγδ
  have hgd : ∀ x, δ < x → HasDerivAt g (g x * L x) x := by
    intro x hx
    have h1 := hd_ratio α δ a₁ x hαδ hx
    have h2 := hd_ratio β δ b₁ x hβδ hx
    have h3 := hd_ratio γ δ c₁ x hγδ' hx
    have h4 := (h1.mul h2).mul h3
    refine (h4 : HasDerivAt g _ x).congr_deriv ?_
    have g_eq : g x = ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁
      * ((x - γ) / (x - δ)) ^ c₁ := rfl
    simp only [Pi.mul_apply]
    rw [g_eq, hL]
    ring
  have htd : ∀ x, δ < x → HasDerivAt t (tp x) x := by
    intro x hx
    rw [htp]
    exact hd_t α β δ x hαβ hx
  have htpd : ∀ x, δ < x → HasDerivAt tp (tpp x) x := by
    intro x hx
    have : tp = fun x : ℝ => (β - δ) * (α - δ) / ((β - α) * (x - δ) ^ 2) := funext htp
    rw [this, htpp]
    exact hd_tp α β δ x hαβ hx
  have hLd : ∀ x, δ < x → HasDerivAt L (Lp x) x := by
    intro x hx
    have h1 := (hd_L α δ x hαδ hx).const_mul a₁
    have h2 := (hd_L β δ x hβδ hx).const_mul b₁
    have h3 := (hd_L γ δ x hγδ' hx).const_mul c₁
    have : L = fun x => a₁ * ((x - α)⁻¹ - (x - δ)⁻¹)
      + b₁ * ((x - β)⁻¹ - (x - δ)⁻¹) + c₁ * ((x - γ)⁻¹ - (x - δ)⁻¹) := funext hL
    rw [this, hLp]
    exact (h1.add h2).add h3
  have hw1 : ∀ x, δ < x → HasDerivAt (fun x => g x * y (t x))
      (g x * L x * y (t x) + g x * (deriv y (t x) * tp x)) x := by
    intro x hx
    exact (hgd x hx).mul (((hyd (t x)).hasDerivAt).comp x (htd x hx))
  have hw1' : ∀ x, δ < x → deriv (fun x => g x * y (t x)) x =
      g x * L x * y (t x) + g x * (deriv y (t x) * tp x) := fun x hx => (hw1 x hx).deriv
  have hw2 : ∀ x, δ < x → HasDerivAt (fun x => g x * L x * y (t x) + g x * (deriv y (t x) * tp x))
      (g x * L x * L x * y (t x) + g x * Lp x * y (t x) + g x * L x * (deriv y (t x) * tp x)
        + (g x * L x * (deriv y (t x) * tp x)
        + g x * (deriv (deriv y) (t x) * tp x * tp x + deriv y (t x) * tpp x))) x := by
    intro x hx
    have hyc : HasDerivAt (fun x => y (t x)) (deriv y (t x) * tp x) x :=
      ((hyd (t x)).hasDerivAt).comp x (htd x hx)
    have hy1c : HasDerivAt (fun x => deriv y (t x)) (deriv (deriv y) (t x) * tp x) x :=
      ((hy2d (t x)).hasDerivAt).comp x (htd x hx)
    have := ((((hgd x hx).mul (hLd x hx)).mul hyc).add ((hgd x hx).mul (hy1c.mul (htpd x hx))))
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hev : deriv (fun x => g x * y (t x)) =ᶠ[nhds z]
      fun x => g x * L x * y (t x) + g x * (deriv y (t x) * tp x) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hz) (fun x hx => hw1' x hx)
  have hdd : deriv (deriv (fun x => g x * y (t x))) z =
      g z * L z * L z * y (t z) + g z * Lp z * y (t z) + g z * L z * (deriv y (t z) * tp z)
        + (g z * L z * (deriv y (t z) * tp z)
        + g z * (deriv (deriv y) (t z) * tp z * tp z + deriv y (t z) * tpp z)) := by
    rw [hev.deriv_eq]
    exact (hw2 z hz).deriv
  have hdt : deriv t z = tp z := (htd z hz).deriv
  unfold fuchsOp heunOp
  rw [hdd, hw1' z hz, hdt]
  beta_reduce
  have n1 : z - α ≠ 0 := by intro h; linarith
  have n2 : z - β ≠ 0 := by intro h; linarith
  have n3 : z - γ ≠ 0 := by intro h; linarith
  have n4 : z - δ ≠ 0 := by intro h; linarith
  have n5 : β - α ≠ 0 := by intro h; linarith
  have n6 : γ - δ ≠ 0 := by intro h; linarith
  have n7 : α - β ≠ 0 := by intro h; linarith
  have n8 : α - δ ≠ 0 := by intro h; linarith
  have n9 : β - δ ≠ 0 := by intro h; linarith
  have e0 : t z = (β - δ) * (z - α) / ((β - α) * (z - δ)) := by
    show (z - α) / (β - α) * ((β - δ) / (z - δ)) = _
    field_simp
  have e1 : t z - 1 = (α - δ) * (z - β) / ((β - α) * (z - δ)) := by
    show (z - α) / (β - α) * ((β - δ) / (z - δ)) - 1 = _
    field_simp
    ring
  have e2 : t z - a = (β - δ) * (α - δ) * (z - γ) / ((β - α) * (z - δ) * (γ - δ)) := by
    show (z - α) / (β - α) * ((β - δ) / (z - δ))
      - (γ - α) / (β - α) * ((β - δ) / (γ - δ)) = _
    field_simp
    ring
  have hq' : q = -(a₁ + b₁) * (a₂ + b₂ - 1) * (β - δ) ^ 2 / ((α - β) * (γ - δ))
      + (a₁ * a₂ * (γ - α) + (β - δ) * (-a₁ * a₂ - a₁ * b₂ + a₁ - a₂ * b₁ + b₁)) / (γ - δ)
      + (β - δ) * (a₁ * a₂ + a₁ * b₂ - a₁ + a₂ * b₁ + b₁ * b₂ - b₁ + c₁ * c₂ - d₁ * d₂)
        / (α - β)
      - a₁ * a₂ - a₁ * c₂ + a₁ - a₂ * c₁ - c₁ * c₂ * (γ - δ) / (α - β) + c₁ := rfl
  have hC1 : 2 * L z * tp z + tpp z
      + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * tp z
      = tp z ^ 2 * ((1 + a₁ - a₂) / t z + (1 + b₁ - b₂) / (t z - 1)
        + (1 + c₁ - c₂) / (t z - a)) := by
    rw [e1, e2, e0, hL, htp, htpp]
    rw [hd2]
    field_simp
    ring
  have hC0 : Lp z + L z * L z
      + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * L z
      + (a₁ * a₂ * ((α - β) * (α - γ) * (α - δ)) / (z - α)
        + b₁ * b₂ * ((β - α) * (β - γ) * (β - δ)) / (z - β)
        + c₁ * c₂ * ((γ - α) * (γ - β) * (γ - δ)) / (z - γ)
        + d₁ * d₂ * ((δ - α) * (δ - β) * (δ - γ)) / (z - δ))
        / ((z - α) * (z - β) * (z - γ) * (z - δ))
      = tp z ^ 2 * (((a₁ + b₁ + c₁ + d₁) * (a₁ + b₁ + c₁ + d₂) * t z - q)
        / (t z * (t z - 1) * (t z - a))) := by
    rw [e1, e2, e0, hL, hLp, htp, hq']
    rw [hd2]
    field_simp
    ring
  generalize deriv (deriv y) (t z) = Y2
  generalize deriv y (t z) = Y1
  generalize y (t z) = Y0
  linear_combination (g z * Y0) * hC0 + (g z * Y1) * hC1
