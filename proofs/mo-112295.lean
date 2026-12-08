import OMAStatements.S_mo_112295

open OMA.S_mo_112295

noncomputable def thT (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)

noncomputable def thU (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + 1 / 2) ^ 2)

lemma summable_thT {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have h := (summable_jacobiTheta₂_term_iff 0 ((a : ℂ) * Complex.I)).mpr (by simpa using ha)
  rw [← Complex.summable_ofReal]
  refine h.congr (fun n => ?_)
  simp only [jacobiTheta₂_term, mul_zero, zero_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma thT_poisson {a : ℝ} (ha : 0 < a) : thT a = 1 / Real.sqrt a * thT (1 / a) := by
  unfold thT
  have := Real.tsum_exp_neg_mul_int_sq ha
  rw [Real.sqrt_eq_rpow]
  rw [this]
  congr 2
  funext n
  congr 1
  ring

/-- parity splitting of the integers -/
noncomputable def evenOdd : ℤ ⊕ ℤ ≃ ℤ :=
  Equiv.ofBijective (Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)) (by
    constructor
    · rintro (x | x) (y | y) h
      · simp only [Sum.elim_inl] at h
        rw [show x = y by omega]
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        omega
      · simp only [Sum.elim_inr] at h
        rw [show x = y by omega]
    · intro k
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · exact ⟨Sum.inl (k / 2), by simp only [Sum.elim_inl]; omega⟩
      · exact ⟨Sum.inr (k / 2), by simp only [Sum.elim_inr]; omega⟩)

lemma evenOdd_inl (n : ℤ) : evenOdd (Sum.inl n) = 2 * n := rfl

lemma evenOdd_inr (n : ℤ) : evenOdd (Sum.inr n) = 2 * n + 1 := rfl

lemma thT_quarter {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * ((n : ℝ) + 1 / 2) ^ 2)) ∧
    thT (a / 4) = thT a + thU a := by
  have hs := summable_thT (a := a / 4) (by positivity)
  have hs' := (evenOdd.summable_iff (f := fun k : ℤ => Real.exp (-Real.pi * (a / 4) * (k : ℝ) ^ 2))).2 hs
  have h1 : (fun n : ℤ => Real.exp (-Real.pi * (a / 4) * (((evenOdd (Sum.inl n)) : ℤ) : ℝ) ^ 2))
      = fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
    funext n
    rw [evenOdd_inl]
    congr 1
    push_cast
    ring
  have h2 : (fun n : ℤ => Real.exp (-Real.pi * (a / 4) * (((evenOdd (Sum.inr n)) : ℤ) : ℝ) ^ 2))
      = fun n : ℤ => Real.exp (-Real.pi * a * ((n : ℝ) + 1 / 2) ^ 2) := by
    funext n
    rw [evenOdd_inr]
    congr 1
    push_cast
    ring
  set F : ℤ ⊕ ℤ → ℝ := fun c => Real.exp (-Real.pi * (a / 4) * (((evenOdd c) : ℤ) : ℝ) ^ 2) with hF
  have hl : Summable (F ∘ Sum.inl) := hs'.comp_injective Sum.inl_injective
  have hr : Summable (F ∘ Sum.inr) := hs'.comp_injective Sum.inr_injective
  refine ⟨?_, ?_⟩
  · have : Summable (fun n : ℤ => F (Sum.inr n)) := hr
    simp only [hF] at this
    rwa [h2] at this
  · unfold thT thU
    rw [← evenOdd.tsum_eq (fun k : ℤ => Real.exp (-Real.pi * (a / 4) * (k : ℝ) ^ 2))]
    have := Summable.tsum_sum hl hr
    change ∑' c, F c = _
    rw [this]
    simp only [hF]
    rw [h1, h2]

/-- the hexagonal quadratic form series -/
noncomputable def thS (σ : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-Real.pi * σ * (((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2)))

noncomputable def hexEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective
    (Sum.elim (fun p : ℤ × ℤ => (2 * p.1, p.2 - p.1)) (fun p : ℤ × ℤ => (2 * p.1 + 1, p.2 - p.1)))
    (by
      constructor
      · rintro (⟨x1, x2⟩ | ⟨x1, x2⟩) (⟨y1, y2⟩ | ⟨y1, y2⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq] at h
          rw [show x1 = y1 by omega, show x2 = y2 by omega]
        · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
          omega
        · simp only [Sum.elim_inr, Prod.mk.injEq] at h
          rw [show x1 = y1 by omega, show x2 = y2 by omega]
      · rintro ⟨a, b⟩
        rcases Int.emod_two_eq_zero_or_one a with h | h
        · exact ⟨Sum.inl (a / 2, b + a / 2), by
            simp only [Sum.elim_inl, Prod.mk.injEq]; omega⟩
        · exact ⟨Sum.inr (a / 2, b + a / 2), by
            simp only [Sum.elim_inr, Prod.mk.injEq]; omega⟩)

lemma hexEquiv_inl (p : ℤ × ℤ) : hexEquiv (Sum.inl p) = (2 * p.1, p.2 - p.1) := rfl

lemma hexEquiv_inr (p : ℤ × ℤ) : hexEquiv (Sum.inr p) = (2 * p.1 + 1, p.2 - p.1) := rfl

lemma thS_decomp {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * σ * (((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2)))) ∧
    thS σ = thT σ * thT (3 * σ) + thU σ * thU (3 * σ) := by
  set F : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-Real.pi * σ * (((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2))) with hF
  have hT1 := summable_thT hσ
  have hT3 := summable_thT (a := 3 * σ) (by positivity)
  have hU1 := (thT_quarter hσ).1
  have hU3 := (thT_quarter (a := 3 * σ) (by positivity)).1
  have hn : ∀ {ι : Type} {f : ι → ℝ}, Summable f → (∀ i, 0 ≤ f i) → Summable (fun i => ‖f i‖) := by
    intro ι f hf h0
    refine hf.congr (fun i => ?_)
    rw [Real.norm_of_nonneg (h0 i)]
  have e0 : ∀ x : ℝ, 0 ≤ Real.exp x := fun x => (Real.exp_pos x).le
  have hl : ∀ p : ℤ × ℤ, F (hexEquiv (Sum.inl p)) =
      Real.exp (-Real.pi * (3 * σ) * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * σ * (p.2 : ℝ) ^ 2) := by
    intro p
    rw [hexEquiv_inl, hF]
    simp only
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hr : ∀ p : ℤ × ℤ, F (hexEquiv (Sum.inr p)) =
      Real.exp (-Real.pi * (3 * σ) * ((p.1 : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-Real.pi * σ * ((p.2 : ℝ) + 1 / 2) ^ 2) := by
    intro p
    rw [hexEquiv_inr, hF]
    simp only
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have sl : Summable (fun p : ℤ × ℤ => F (hexEquiv (Sum.inl p))) := by
    simp_rw [hl]
    exact summable_mul_of_summable_norm
      (f := fun m : ℤ => Real.exp (-Real.pi * (3 * σ) * (m : ℝ) ^ 2))
      (g := fun m : ℤ => Real.exp (-Real.pi * σ * (m : ℝ) ^ 2))
      (hn hT3 (fun _ => e0 _)) (hn hT1 (fun _ => e0 _))
  have sr : Summable (fun p : ℤ × ℤ => F (hexEquiv (Sum.inr p))) := by
    simp_rw [hr]
    exact summable_mul_of_summable_norm
      (f := fun m : ℤ => Real.exp (-Real.pi * (3 * σ) * ((m : ℝ) + 1 / 2) ^ 2))
      (g := fun m : ℤ => Real.exp (-Real.pi * σ * ((m : ℝ) + 1 / 2) ^ 2))
      (hn hU3 (fun _ => e0 _)) (hn hU1 (fun _ => e0 _))
  have sF : Summable F := by
    rw [← hexEquiv.summable_iff]
    exact Summable.sum (F ∘ hexEquiv) sl sr
  refine ⟨sF, ?_⟩
  unfold thS
  change ∑' p, F p = _
  rw [← hexEquiv.tsum_eq F]
  rw [Summable.tsum_sum (f := fun c => F (hexEquiv c)) sl sr]
  simp_rw [hl, hr]
  rw [← tsum_mul_tsum_of_summable_norm (hn hT3 (fun _ => e0 _)) (hn hT1 (fun _ => e0 _)),
    ← tsum_mul_tsum_of_summable_norm (hn hU3 (fun _ => e0 _)) (hn hU1 (fun _ => e0 _))]
  unfold thT thU
  ring

noncomputable def sig0 : ℝ := 1 / Real.sqrt 3

lemma sig0_pos : 0 < sig0 := by unfold sig0; positivity

lemma sig0_sq : sig0 * (3 * sig0) = 1 := by
  unfold sig0
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  linarith

lemma hex_key : thS sig0 = 2 * thS (4 * sig0) := by
  have h0 := sig0_pos
  have hs := sig0_sq
  have hinv : 1 / sig0 = 3 * sig0 := by
    field_simp
    linarith
  have hinv3 : 1 / (3 * sig0) = sig0 := by
    field_simp
    linarith
  set k : ℝ := 1 / Real.sqrt sig0 with hk
  have hkpos : 0 < k := by rw [hk]; positivity
  -- Poisson relations
  have P1 : thT sig0 = k * thT (3 * sig0) := by
    rw [thT_poisson h0, hinv]
  have P2 : thT (sig0 / 4) = 2 * k * thT (12 * sig0) := by
    rw [thT_poisson (by positivity)]
    have e1 : 1 / (sig0 / 4) = 12 * sig0 := by
      have : 1 / (sig0 / 4) = 4 * (1 / sig0) := by field_simp
      rw [this, hinv]; ring
    rw [e1]
    have e2 : Real.sqrt (sig0 / 4) = Real.sqrt sig0 / 2 := by
      rw [Real.sqrt_div h0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e2, hk]
    have : Real.sqrt sig0 ≠ 0 := by positivity
    field_simp
  have P3 : thT (3 * sig0 / 4) = 2 / k * thT (4 * sig0) := by
    rw [thT_poisson (by positivity)]
    have e1 : 1 / (3 * sig0 / 4) = 4 * sig0 := by
      have : 1 / (3 * sig0 / 4) = 4 * (1 / (3 * sig0)) := by field_simp
      rw [this, hinv3]
    rw [e1]
    have e2 : Real.sqrt (3 * sig0 / 4) = Real.sqrt (3 * sig0) / 2 := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e3 : Real.sqrt (3 * sig0) = 1 / Real.sqrt sig0 := by
      have h3 : 3 * sig0 = 1 / sig0 := hinv.symm
      rw [h3, Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [e2, e3, hk]
    have : Real.sqrt sig0 ≠ 0 := by positivity
    field_simp
  -- quarter relations
  have Q1 := (thT_quarter h0).2
  have Q3 := (thT_quarter (a := 3 * sig0) (by positivity)).2
  have Q4 := (thT_quarter (a := 4 * sig0) (by positivity)).2
  have Q12 := (thT_quarter (a := 12 * sig0) (by positivity)).2
  have d1 : 4 * sig0 / 4 = sig0 := by ring
  have d2 : 12 * sig0 / 4 = 3 * sig0 := by ring
  rw [d1] at Q4
  rw [d2] at Q12
  have D1 := (thS_decomp h0).2
  have D4 := (thS_decomp (σ := 4 * sig0) (by positivity)).2
  have e12 : 3 * (4 * sig0) = 12 * sig0 := by ring
  rw [e12] at D4
  rw [D1, D4]
  have U1 : thU sig0 = 2 * k * thT (12 * sig0) - thT sig0 := by rw [← P2]; linarith
  have U3 : thU (3 * sig0) = 2 / k * thT (4 * sig0) - thT (3 * sig0) := by rw [← P3]; linarith
  have U4 : thU (4 * sig0) = thT sig0 - thT (4 * sig0) := by linarith
  have U12 : thU (12 * sig0) = thT (3 * sig0) - thT (12 * sig0) := by linarith
  rw [U1, U3, U4, U12, P1]
  have hk0 : k ≠ 0 := hkpos.ne'
  field_simp
  ring

lemma even_hex (a b : ℤ) : Even (a ^ 2 + a * b + b ^ 2) ↔ (Even a ∧ Even b) := by
  simp only [Int.even_add, Int.even_mul, Int.even_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    and_true]
  tauto

lemma term_eq (a b : ℤ) :
    Complex.exp (Real.pi * Complex.I * (1 + sig0 * Complex.I) *
        ((((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 : ℝ)) : ℂ)) =
      (((if Even a ∧ Even b then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * sig0 * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2)) : ℝ) : ℂ) := by
  have hn : ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) = ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
    push_cast; ring
  rw [hn]
  have hpar := even_hex a b
  generalize a ^ 2 + a * b + b ^ 2 = n at hpar ⊢
  have key : (Real.pi : ℂ) * Complex.I * (1 + sig0 * Complex.I) * (((n : ℝ) : ℝ) : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (((-Real.pi * sig0 * (n : ℝ) : ℝ)) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [key, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  by_cases h : Even a ∧ Even b
  · have hn' : Even n := hpar.2 h
    rw [Even.neg_one_zpow hn']
    simp [h]
  · have hn' : ¬ Even n := fun h' => h (hpar.1 h')
    rw [Odd.neg_one_zpow (Int.not_even_iff_odd.1 hn')]
    simp [h]

lemma sign_sum_zero :
    ∑' p : ℤ × ℤ, ((if Even p.1 ∧ Even p.2 then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * sig0 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2))) = 0 := by
  have h0 := sig0_pos
  set f : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-Real.pi * sig0 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2)) with hf
  have sf : Summable f := (thS_decomp h0).1
  set f' : ℤ × ℤ → ℝ := fun p => if Even p.1 ∧ Even p.2 then f p else 0 with hf'
  have sf' : Summable f' := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) sf
    · simp only [hf', hf]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_refl _
    · simp only [hf']
      split_ifs
      · exact le_refl _
      · simp only [hf]; exact (Real.exp_pos _).le
  have hterm : ∀ p : ℤ × ℤ, (if Even p.1 ∧ Even p.2 then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * sig0 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2)) = 2 * f' p - f p := by
    intro p
    simp only [hf', hf]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Summable.tsum_sub (sf'.mul_left 2) sf, tsum_mul_left]
  have hg : Function.Injective (fun p : ℤ × ℤ => ((2 * p.1, 2 * p.2) : ℤ × ℤ)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hsupp : Function.support f' ⊆ Set.range (fun p : ℤ × ℤ => ((2 * p.1, 2 * p.2) : ℤ × ℤ)) := by
    intro p hp
    simp only [Function.mem_support, hf'] at hp
    by_cases h : Even p.1 ∧ Even p.2
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
      exact ⟨(a, b), Prod.ext (by show 2 * a = p.1; omega) (by show 2 * b = p.2; omega)⟩
    · rw [if_neg h] at hp
      exact absurd rfl hp
  have hsum : ∑' p, f' p = thS (4 * sig0) := by
    rw [← hg.tsum_eq hsupp]
    unfold thS
    refine tsum_congr (fun p => ?_)
    have : Even (2 * p.1) ∧ Even (2 * p.2) := ⟨even_two_mul _, even_two_mul _⟩
    simp only [hf', hf, if_pos this]
    congr 1
    push_cast
    ring
  have hall : ∑' p, f p = thS sig0 := rfl
  rw [hsum, hall, hex_key]
  ring

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def ee1 : E2 := !₂[1, 0]
noncomputable def ee2 : E2 := !₂[1 / 2, Real.sqrt 3 / 2]

noncomputable def phi (p : ℤ × ℤ) : E2 := p.1 • ee1 + p.2 • ee2

lemma phi_apply0 (p : ℤ × ℤ) : phi p 0 = (p.1 : ℝ) + p.2 / 2 := by
  simp [phi, ee1, ee2]
  ring

lemma phi_apply1 (p : ℤ × ℤ) : phi p 1 = (p.2 : ℝ) * (Real.sqrt 3 / 2) := by
  simp [phi, ee1, ee2]

lemma norm_phi (p : ℤ × ℤ) : ‖phi p‖ ^ 2 = (p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, phi_apply0, phi_apply1, Real.norm_eq_abs, sq_abs]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : ((p.2 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 = 3 * (p.2 : ℝ) ^ 2 / 4 := by
    rw [mul_pow, div_pow, h]; ring
  rw [this]
  ring

lemma phi_inj : Function.Injective phi := by
  intro p q h
  have h0 := congrArg (fun x : E2 => x 0) h
  have h1 := congrArg (fun x : E2 => x 1) h
  simp only [phi_apply0, phi_apply1] at h0 h1
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h2 : (p.2 : ℝ) = q.2 := by
    have := mul_right_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0) h1
    exact this
  have h2' : p.2 = q.2 := by exact_mod_cast h2
  have h1' : p.1 = q.1 := by
    have : (p.1 : ℝ) = q.1 := by rw [h2] at h0; linarith
    exact_mod_cast this
  exact Prod.ext h1' h2'

lemma mem_hex_iff (x : E2) : x ∈ hexLattice ↔ ∃ p : ℤ × ℤ, phi p = x := by
  unfold hexLattice
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), h⟩
  · rintro ⟨p, h⟩
    exact ⟨p.1, p.2, h⟩

noncomputable def phiEquiv : ℤ × ℤ ≃ hexLattice :=
  Equiv.ofBijective (fun p => ⟨phi p, (mem_hex_iff _).2 ⟨p, rfl⟩⟩) (by
    constructor
    · intro p q h
      exact phi_inj (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨p, hp⟩ := (mem_hex_iff x).1 hx
      exact ⟨p, Subtype.ext hp⟩)

lemma theta_zero : theta hexLattice (1 + sig0 * Complex.I) = 0 := by
  unfold theta
  rw [← phiEquiv.tsum_eq]
  have : ∀ p : ℤ × ℤ,
      Complex.exp (Real.pi * Complex.I * (1 + sig0 * Complex.I) *
        ((‖((phiEquiv p : hexLattice) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) : ℂ)) =
      (((if Even p.1 ∧ Even p.2 then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * sig0 * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2)) : ℝ) : ℂ) := by
    intro p
    have h1 : ((phiEquiv p : hexLattice) : EuclideanSpace ℝ (Fin 2)) = phi p := rfl
    rw [h1, norm_phi]
    exact term_eq p.1 p.2
  simp_rw [this]
  rw [← Complex.ofReal_tsum, sign_sum_zero]
  simp

lemma inner_phi : inner ℝ (phi (1, 0)) (phi (0, 1)) = (1 / 2 : ℝ) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, phi_apply0, phi_apply1]
  simp

lemma not_decomp : ¬ ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ w ≠ 0 ∧ inner ℝ v w = 0 ∧
        hexLattice = (Submodule.span ℤ {v, w}).toAddSubgroup := by
  rintro ⟨v, w, -, -, hvw, h⟩
  have hv : v ∈ hexLattice := by
    rw [h, Submodule.mem_toAddSubgroup]
    exact Submodule.subset_span (by simp)
  have hw : w ∈ hexLattice := by
    rw [h, Submodule.mem_toAddSubgroup]
    exact Submodule.subset_span (by simp)
  obtain ⟨pv, hpv⟩ := (mem_hex_iff v).1 hv
  obtain ⟨pw, hpw⟩ := (mem_hex_iff w).1 hw
  have e1 : phi (1, 0) ∈ hexLattice := (mem_hex_iff _).2 ⟨_, rfl⟩
  have e2 : phi (0, 1) ∈ hexLattice := (mem_hex_iff _).2 ⟨_, rfl⟩
  rw [h, Submodule.mem_toAddSubgroup, Submodule.mem_span_pair] at e1 e2
  obtain ⟨p, q, hpq⟩ := e1
  obtain ⟨r, s, hrs⟩ := e2
  have nv : ‖v‖ ^ 2 = ((pv.1 ^ 2 + pv.1 * pv.2 + pv.2 ^ 2 : ℤ) : ℝ) := by
    rw [← hpv, norm_phi]; push_cast; ring
  have nw : ‖w‖ ^ 2 = ((pw.1 ^ 2 + pw.1 * pw.2 + pw.2 ^ 2 : ℤ) : ℝ) := by
    rw [← hpw, norm_phi]; push_cast; ring
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  have key : inner ℝ (phi (1, 0)) (phi (0, 1)) =
      ((p * r : ℤ) : ℝ) * ‖v‖ ^ 2 + ((q * s : ℤ) : ℝ) * ‖w‖ ^ 2 := by
    rw [← hpq, ← hrs]
    simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hvw, hwv, real_inner_self_eq_norm_sq]
    simp only [Int.cast_mul, conj_trivial]
    ring
  rw [inner_phi, nv, nw] at key
  have hm : (((p * r * (pv.1 ^ 2 + pv.1 * pv.2 + pv.2 ^ 2) + q * s * (pw.1 ^ 2 + pw.1 * pw.2 + pw.2 ^ 2) : ℤ)) : ℝ) = 1 / 2 := by
    push_cast at key ⊢
    linarith
  have h2 : (2 * (p * r * (pv.1 ^ 2 + pv.1 * pv.2 + pv.2 ^ 2) + q * s * (pw.1 ^ 2 + pw.1 * pw.2 + pw.2 ^ 2) : ℤ) : ℝ) = 1 := by
    push_cast at hm ⊢
    linarith
  have h3 : (2 * (p * r * (pv.1 ^ 2 + pv.1 * pv.2 + pv.2 ^ 2) + q * s * (pw.1 ^ 2 + pw.1 * pw.2 + pw.2 ^ 2)) : ℤ) = 1 := by
    exact_mod_cast h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_112295.main := by
  refine ⟨not_decomp, 1 + sig0 * Complex.I, ?_, theta_zero⟩
  simp [sig0_pos]
