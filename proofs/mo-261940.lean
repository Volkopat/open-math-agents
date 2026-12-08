import OMAStatements.S_mo_261940

open OMA.S_mo_261940

abbrev WlV (m : ℕ) := Fin m → ZMod 3

abbrev WlAff (m : ℕ) := WlV m ≃ᵃ[ZMod 3] WlV m

/-- The map `x ↦ -x` as an affine equivalence. -/
def wlNeg (m : ℕ) : WlAff m :=
  (LinearEquiv.neg (ZMod 3) : WlV m ≃ₗ[ZMod 3] WlV m).toAffineEquiv

/-- The translation `x ↦ v + x`. -/
def wlTr (m : ℕ) (v : WlV m) : WlAff m := AffineEquiv.constVAdd (ZMod 3) (WlV m) v

lemma wlNeg_apply (m : ℕ) (x : WlV m) : wlNeg m x = -x := rfl

lemma wlNeg_linear (m : ℕ) : (wlNeg m).linear = LinearEquiv.neg (ZMod 3) := rfl

lemma wlTr_apply (m : ℕ) (v x : WlV m) : wlTr m v x = v + x := rfl

lemma wlTr_linear (m : ℕ) (v : WlV m) : (wlTr m v).linear = 1 := rfl

lemma wl_apply (m : ℕ) (e : WlAff m) (x : WlV m) : e x = e.linear x + e 0 := by
  have h := e.map_vadd (0 : WlV m) x
  simpa [vadd_eq_add] using h

lemma wl_ext (m : ℕ) (e e' : WlAff m) (h1 : e.linear = e'.linear) (h0 : e 0 = e' 0) :
    e = e' := by
  apply AffineEquiv.ext
  intro x
  rw [wl_apply m e x, wl_apply m e' x, h1, h0]

lemma wl_neg_mul_neg (m : ℕ) :
    (LinearEquiv.neg (ZMod 3) : WlV m ≃ₗ[ZMod 3] WlV m) * LinearEquiv.neg (ZMod 3) = 1 := by
  ext x
  simp

/-- The subgroup `{1, -1}` of the linear group. -/
def wlZ (m : ℕ) : Subgroup (WlV m ≃ₗ[ZMod 3] WlV m) where
  carrier := {1, LinearEquiv.neg (ZMod 3)}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · left; exact wl_neg_mul_neg m
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl
    · left; simp
    · right
      have h := wl_neg_mul_neg m
      exact (inv_eq_of_mul_eq_one_right h)

lemma wlZ_mem (m : ℕ) (a : WlV m ≃ₗ[ZMod 3] WlV m) :
    a ∈ wlZ m ↔ a = 1 ∨ a = LinearEquiv.neg (ZMod 3) := Iff.rfl

instance wlZ_normal (m : ℕ) : (wlZ m).Normal where
  conj_mem := by
    intro n hn g
    rcases (wlZ_mem m n).1 hn with rfl | rfl
    · simp
    · rw [wlZ_mem]
      right
      ext x
      simp

/-- The subgroup of affine maps `x ↦ ±x + b`. -/
def wlH (m : ℕ) : Subgroup (WlAff m) := (wlZ m).comap AffineEquiv.linearHom

lemma wlH_mem (m : ℕ) (e : WlAff m) :
    e ∈ wlH m ↔ e.linear = 1 ∨ e.linear = LinearEquiv.neg (ZMod 3) := Iff.rfl

instance wlH_normal (m : ℕ) : (wlH m).Normal := by
  unfold wlH
  infer_instance

/-- Parametrisation of `H`. -/
def wlPsi (m : ℕ) (p : Bool × WlV m) : WlAff m :=
  wlTr m p.2 * (if p.1 then wlNeg m else 1)

lemma wlPsi_apply (m : ℕ) (p : Bool × WlV m) (x : WlV m) :
    wlPsi m p x = p.2 + (if p.1 then -x else x) := by
  obtain ⟨b, v⟩ := p
  cases b <;> simp [wlPsi, wlTr_apply, wlNeg_apply]

lemma wlPsi_mem (m : ℕ) (p : Bool × WlV m) : wlPsi m p ∈ wlH m := by
  obtain ⟨b, v⟩ := p
  rw [wlH_mem]
  cases b
  · left; simp [wlPsi, wlTr_linear]
  · right; simp [wlPsi]
    rfl

lemma wl_card_H (m : ℕ) (hm : 1 ≤ m) : Nat.card (wlH m) = 2 * 3 ^ m := by
  have hne : ∃ x : WlV m, -x ≠ x := by
    refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
    intro h
    have := congrFun h ⟨0, hm⟩
    simp at this
    revert this
    decide
  let g : Bool × WlV m → wlH m := fun p => ⟨wlPsi m p, wlPsi_mem m p⟩
  have hinj : Function.Injective g := by
    intro p q hpq
    have h : wlPsi m p = wlPsi m q := congrArg Subtype.val hpq
    have h0 : p.2 = q.2 := by
      have := congrArg (fun e => e 0) h
      simpa [wlPsi_apply] using this
    obtain ⟨x, hx⟩ := hne
    have h1 := congrArg (fun e => e x) h
    simp only [wlPsi_apply, h0] at h1
    have h2 := add_left_cancel h1
    obtain ⟨b, v⟩ := p
    obtain ⟨c, w⟩ := q
    simp only at h0 h2
    subst h0
    cases b <;> cases c
    · rfl
    · simp only [Bool.false_eq_true, if_false, if_true] at h2
      exact absurd h2.symm hx
    · simp only [Bool.false_eq_true, if_false, if_true] at h2
      exact absurd h2 hx
    · rfl
  have hsurj : Function.Surjective g := by
    rintro ⟨e, he⟩
    rcases (wlH_mem m e).1 he with hl | hl
    · refine ⟨(false, e 0), ?_⟩
      apply Subtype.ext
      apply wl_ext
      · simp [g, wlPsi, wlTr_linear, hl]
      · simp [g, wlPsi_apply]
    · refine ⟨(true, e 0), ?_⟩
      apply Subtype.ext
      apply wl_ext
      · simp [g, wlPsi, hl]
        rfl
      · simp [g, wlPsi_apply]
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩)]
  rw [Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

lemma wl_centralizer (m : ℕ) :
    Subgroup.centralizer ((wlH m : Subgroup (WlAff m)) : Set (WlAff m)) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro e he
  rw [Subgroup.mem_centralizer_iff] at he
  have hlin : e.linear = 1 := by
    apply LinearEquiv.ext
    intro b
    have hb : wlTr m b ∈ wlH m := by
      rw [wlH_mem]; left; exact wlTr_linear m b
    have h := he (wlTr m b) hb
    have h2 := congrArg (fun f => f 0) h
    simp only [AffineEquiv.coe_mul, Function.comp_apply, wlTr_apply] at h2
    rw [wl_apply m e (b + 0), map_add] at h2
    simp only [map_zero, add_zero] at h2
    exact (add_right_cancel h2).symm
  have hneg : wlNeg m ∈ wlH m := by
    rw [wlH_mem]; right; rfl
  have h := he (wlNeg m) hneg
  have h2 := congrArg (fun f => f 0) h
  simp only [AffineEquiv.coe_mul, Function.comp_apply, wlNeg_apply, neg_zero] at h2
  have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
  have h0 : e 0 = 0 := by
    ext i
    exact key _ (congrFun h2 i)
  exact wl_ext m e 1 hlin h0

instance wl_finite (m : ℕ) : Finite (WlAff m) :=
  Finite.of_injective (fun e : WlAff m => (e : WlV m → WlV m))
    (fun _ _ h => AffineEquiv.ext (congrFun h))

lemma wl_card_G (m : ℕ) (hm : 1 ≤ m) : 3 ^ (m * m) ≤ Nat.card (WlAff m) := by
  let Θ : ((WlV m ≃ₗ[ZMod 3] WlV m) × WlV m) → WlAff m :=
    fun p => wlTr m p.2 * p.1.toAffineEquiv
  have hinj : Function.Injective Θ := by
    intro p q h
    have h0 := congrArg (fun e => e 0) h
    simp only [Θ, AffineEquiv.coe_mul, Function.comp_apply, wlTr_apply,
      LinearEquiv.coe_toAffineEquiv, map_zero, add_zero] at h0
    refine Prod.ext (LinearEquiv.ext fun x => ?_) h0
    have h1 := congrArg (fun e => e x) h
    simp only [Θ, AffineEquiv.coe_mul, Function.comp_apply, wlTr_apply,
      LinearEquiv.coe_toAffineEquiv, h0.symm] at h1
    exact add_left_cancel h1
  have hle := Nat.card_le_card_of_injective Θ hinj
  have hGL : Nat.card (WlV m ≃ₗ[ZMod 3] WlV m) = Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 3)) :=
    (Nat.card_congr
      ((Matrix.GeneralLinearGroup.toLin.trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) (WlV m))).toEquiv)).symm
  rw [Nat.card_prod, hGL, Matrix.card_GL_field] at hle
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hprod : 3 ^ (n * (n + 1)) ≤ ∏ i : Fin (n + 1), (Fintype.card (ZMod 3) ^ (n + 1) - Fintype.card (ZMod 3) ^ (i : ℕ)) := by
    have hc : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    rw [hc]
    calc 3 ^ (n * (n + 1)) = ∏ _i : Fin (n + 1), 3 ^ n := by
          simp [Finset.prod_const, ← pow_mul]
      _ ≤ _ := by
          apply Finset.prod_le_prod
          · intro i _; exact Nat.zero_le _
          · intro i _
            have h1 : 3 ^ (i : ℕ) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
            omega
  have hcard : Nat.card (WlV (n + 1)) = 3 ^ (n + 1) := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard] at hle
  calc 3 ^ ((n + 1) * (n + 1)) = 3 ^ (n * (n + 1)) * 3 ^ (n + 1) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ _ := le_trans (Nat.mul_le_mul_right _ hprod) hle

theorem OMA.solution : type_of% @OMA.S_mo_261940.main := by
  intro m hm
  refine ⟨WlAff m, inferInstance, inferInstance, wlH m, Subgroup.Normal.isSubnormal (wlH_normal m), ?_,
    wl_centralizer m, wl_card_H m (by omega), wl_card_G m (by omega)⟩
  intro htop
  have h1 : Nat.card (wlH m) = Nat.card (WlAff m) := by
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have h2 := wl_card_G m (by omega)
  rw [wl_card_H m (by omega)] at h1
  have h3 : 3 ^ (2 * m) ≤ 3 ^ (m * m) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h4 : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h5 : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [two_mul, pow_add]
  nlinarith
