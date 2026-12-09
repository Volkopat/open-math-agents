import OMAStatements.S_mo_271260

open OMA.S_mo_271260

open scoped commutatorElement

namespace Mo271260

variable {G : Type*} [Group G]

/-! ### Coordinates in a torsor relative to a base point -/

/-- The unique group element carrying the base point `x0` to `x`. -/
noncomputable def coord {X : Type*} [MulAction G X] (h : ∀ x y : X, ∃! g : G, g • x = y)
    (x0 x : X) : G :=
  (h x0 x).exists.choose

lemma coord_spec {X : Type*} [MulAction G X] (h : ∀ x y : X, ∃! g : G, g • x = y) (x0 x : X) :
    coord h x0 x • x0 = x :=
  (h x0 x).exists.choose_spec

lemma coord_eq {X : Type*} [MulAction G X] (h : ∀ x y : X, ∃! g : G, g • x = y) (x0 x : X)
    (g : G) (hg : g • x0 = x) : coord h x0 x = g :=
  (h x0 x).unique (coord_spec h x0 x) hg

lemma coord_smul {X : Type*} [MulAction G X] (h : ∀ x y : X, ∃! g : G, g • x = y) (x0 x : X)
    (g : G) : coord h x0 (g • x) = g * coord h x0 x :=
  coord_eq h x0 _ _ (by rw [mul_smul, coord_spec])

lemma coord_base {X : Type*} [MulAction G X] (h : ∀ x y : X, ∃! g : G, g • x = y) (x0 : X) :
    coord h x0 x0 = 1 :=
  coord_eq h x0 x0 1 (one_smul _ _)

/-! ### Facts about the abelianization -/

lemma of_eq_mem {a b : G} (h : Abelianization.of a = Abelianization.of b) :
    b * a⁻¹ ∈ commutator G := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

lemma of_commutator (a b : G) : Abelianization.of ⁅a, b⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

lemma of_surj (t : Abelianization G) : ∃ g : G, Abelianization.of g = t :=
  QuotientGroup.induction_on t (fun g => ⟨g, rfl⟩)

lemma comm_trivial (hc : ∀ a b : G, a * b = b * a) (c : G) (hc' : c ∈ commutator G) : c = 1 := by
  rw [commutator_eq_closure] at hc'
  induction hc' using Subgroup.closure_induction with
  | mem c hc'' =>
    obtain ⟨a, b, rfl⟩ := hc''
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hc a b)
  | one => rfl
  | mul c d _ _ ihc ihd => rw [ihc, ihd, one_mul]
  | inv c _ ihc => rw [ihc, inv_one]

lemma of_inj_of_comm (hc : ∀ a b : G, a * b = b * a) {g h : G}
    (hgh : Abelianization.of g = Abelianization.of h) : g = h :=
  (mul_inv_eq_one.mp (comm_trivial hc _ (of_eq_mem hgh))).symm

/-! ### The contracted product -/

section Contracted

variable {X Y : Type*} [MulAction G X] [MulAction G Y]
  (hX : ∀ x y : X, ∃! g : G, g • x = y) (hY : ∀ x y : Y, ∃! g : G, g • x = y) (x0 : X) (y0 : Y)

/-- The invariant of a pair: the class of `a b` in the abelianization, where `x = a x0`,
`y = b y0`. -/
noncomputable def phi (p : X × Y) : Abelianization G :=
  Abelianization.of (coord hX x0 p.1 * coord hY y0 p.2)

lemma phi_resp (p q : X × Y) (hpq : rel G X Y p q) : phi hX hY x0 y0 p = phi hX hY x0 y0 q := by
  obtain ⟨g, x, y, rfl, rfl⟩ := hpq
  simp only [phi, coord_smul, map_mul]
  rw [mul_comm (Abelianization.of g) (Abelianization.of (coord hX x0 x)), mul_assoc]

/-- The invariant on the quotient. -/
noncomputable def psi : Quot (rel G X Y) → Abelianization G :=
  Quot.lift (phi hX hY x0 y0) (phi_resp hX hY x0 y0)

lemma mk_eq_base (x : X) (y : Y) :
    Quot.mk (rel G X Y) (x, y) =
      Quot.mk (rel G X Y) (x0, (coord hX x0 x * coord hY y0 y) • y0) := by
  have h1 : Quot.mk (rel G X Y) (coord hX x0 x • x0, y) =
      Quot.mk (rel G X Y) (x0, coord hX x0 x • y) :=
    Quot.sound ⟨coord hX x0 x, x0, y, rfl, rfl⟩
  rw [coord_spec hX x0 x] at h1
  rw [h1, mul_smul, coord_spec hY y0 y]

lemma swap_step (g h z : G) :
    Quot.mk (rel G X Y) (x0, (g * h * z) • y0) = Quot.mk (rel G X Y) (x0, (h * g * z) • y0) := by
  have e1 : Quot.mk (rel G X Y) (g • x0, (h * z) • y0) =
      Quot.mk (rel G X Y) (x0, g • (h * z) • y0) :=
    Quot.sound ⟨g, x0, (h * z) • y0, rfl, rfl⟩
  have e2 : Quot.mk (rel G X Y) (h • g • x0, z • y0) =
      Quot.mk (rel G X Y) (g • x0, h • z • y0) :=
    Quot.sound ⟨h, g • x0, z • y0, rfl, rfl⟩
  have e3 : Quot.mk (rel G X Y) ((h * g) • x0, z • y0) =
      Quot.mk (rel G X Y) (x0, (h * g) • z • y0) :=
    Quot.sound ⟨h * g, x0, z • y0, rfl, rfl⟩
  calc Quot.mk (rel G X Y) (x0, (g * h * z) • y0)
      = Quot.mk (rel G X Y) (x0, g • (h * z) • y0) := by rw [mul_assoc, mul_smul]
    _ = Quot.mk (rel G X Y) (g • x0, (h * z) • y0) := e1.symm
    _ = Quot.mk (rel G X Y) (g • x0, h • z • y0) := by rw [mul_smul]
    _ = Quot.mk (rel G X Y) (h • g • x0, z • y0) := e2.symm
    _ = Quot.mk (rel G X Y) ((h * g) • x0, z • y0) := by rw [mul_smul]
    _ = Quot.mk (rel G X Y) (x0, (h * g) • z • y0) := e3
    _ = Quot.mk (rel G X Y) (x0, (h * g * z) • y0) := by rw [mul_smul (h * g) z]

lemma comm_step (c : G) (hc : c ∈ commutator G) :
    ∀ w : G, Quot.mk (rel G X Y) (x0, w • y0) = Quot.mk (rel G X Y) (x0, (c * w) • y0) := by
  rw [commutator_eq_closure] at hc
  induction hc using Subgroup.closure_induction with
  | mem c hc' =>
    obtain ⟨a, b, rfl⟩ := hc'
    intro w
    have e := swap_step (X := X) x0 y0 b a (a⁻¹ * b⁻¹ * w)
    have h1 : b * a * (a⁻¹ * b⁻¹ * w) = w := by group
    have h2 : a * b * (a⁻¹ * b⁻¹ * w) = ⁅a, b⁆ * w := by
      rw [commutatorElement_def]
      group
    rw [h1, h2] at e
    exact e
  | one =>
    intro w
    rw [one_mul]
  | mul c d _ _ ihc ihd =>
    intro w
    rw [ihd w, ihc (d * w), mul_assoc]
  | inv c _ ihc =>
    intro w
    rw [ihc (c⁻¹ * w), mul_inv_cancel_left]

lemma psi_inj : Function.Injective (psi hX hY x0 y0) := by
  intro q1 q2 h
  induction q1 using Quot.ind with
  | mk p1 =>
  induction q2 using Quot.ind with
  | mk p2 =>
  obtain ⟨x, y⟩ := p1
  obtain ⟨x', y'⟩ := p2
  have h' : Abelianization.of (coord hX x0 x * coord hY y0 y) =
      Abelianization.of (coord hX x0 x' * coord hY y0 y') := h
  have hc := of_eq_mem h'
  rw [mk_eq_base hX hY x0 y0 x y, mk_eq_base hX hY x0 y0 x' y',
    comm_step x0 y0 _ hc (coord hX x0 x * coord hY y0 y), inv_mul_cancel_right]

lemma psi_mk_base (g : G) :
    psi hX hY x0 y0 (Quot.mk (rel G X Y) (x0, g • y0)) = Abelianization.of g := by
  show Abelianization.of (coord hX x0 x0 * coord hY y0 (g • y0)) = _
  rw [coord_base, coord_smul, coord_base, one_mul, mul_one]

lemma psi_surj : Function.Surjective (psi hX hY x0 y0) := by
  intro t
  obtain ⟨g, rfl⟩ := of_surj t
  exact ⟨Quot.mk (rel G X Y) (x0, g • y0), psi_mk_base hX hY x0 y0 g⟩

lemma psi_smul (g : G) (x : X) (y : Y) :
    psi hX hY x0 y0 (Quot.mk (rel G X Y) (g • x, y)) =
      Abelianization.of g * psi hX hY x0 y0 (Quot.mk (rel G X Y) (x, y)) := by
  show Abelianization.of (coord hX x0 (g • x) * coord hY y0 y) =
    Abelianization.of g * Abelianization.of (coord hX x0 x * coord hY y0 y)
  rw [coord_smul, mul_assoc, map_mul]

/-- The bijection of the contracted product with the abelianization. -/
noncomputable def eqv : Quot (rel G X Y) ≃ Abelianization G :=
  Equiv.ofBijective (psi hX hY x0 y0) ⟨psi_inj hX hY x0 y0, psi_surj hX hY x0 y0⟩

lemma eqv_apply (q : Quot (rel G X Y)) : eqv hX hY x0 y0 q = psi hX hY x0 y0 q := rfl

/-- The natural action `g · [x, y] = [g x, y]`, transported through `eqv`. -/
noncomputable def act (g : G) (q : Quot (rel G X Y)) : Quot (rel G X Y) :=
  (eqv hX hY x0 y0).symm (Abelianization.of g * eqv hX hY x0 y0 q)

lemma act_mk (g : G) (x : X) (y : Y) :
    act hX hY x0 y0 g (Quot.mk (rel G X Y) (x, y)) = Quot.mk (rel G X Y) (g • x, y) := by
  show (eqv hX hY x0 y0).symm (Abelianization.of g *
    psi hX hY x0 y0 (Quot.mk (rel G X Y) (x, y))) = _
  rw [← psi_smul, ← eqv_apply, Equiv.symm_apply_apply]

lemma act_one (q : Quot (rel G X Y)) : act hX hY x0 y0 1 q = q := by
  unfold act
  rw [map_one, one_mul, Equiv.symm_apply_apply]

lemma act_mul (g h : G) (q : Quot (rel G X Y)) :
    act hX hY x0 y0 (g * h) q = act hX hY x0 y0 g (act hX hY x0 y0 h q) := by
  unfold act
  rw [Equiv.apply_symm_apply, map_mul Abelianization.of g h, mul_assoc]

lemma act_iff : (∀ q q' : Quot (rel G X Y), ∃! g : G, act hX hY x0 y0 g q = q') ↔
    ∀ a b : G, a * b = b * a := by
  constructor
  · intro H a b
    have hq := H (Quot.mk (rel G X Y) (x0, y0)) (Quot.mk (rel G X Y) (x0, y0))
    have h1 : act hX hY x0 y0 ⁅a, b⁆ (Quot.mk (rel G X Y) (x0, y0)) =
        Quot.mk (rel G X Y) (x0, y0) := by
      unfold act
      rw [of_commutator, one_mul, Equiv.symm_apply_apply]
    exact commutatorElement_eq_one_iff_mul_comm.mp (hq.unique h1 (act_one hX hY x0 y0 _))
  · intro hc q q'
    obtain ⟨g, hg⟩ := of_surj (eqv hX hY x0 y0 q' * (eqv hX hY x0 y0 q)⁻¹)
    refine ⟨g, ?_, ?_⟩
    · show (eqv hX hY x0 y0).symm (Abelianization.of g * eqv hX hY x0 y0 q) = q'
      rw [hg, inv_mul_cancel_right, Equiv.symm_apply_apply]
    · intro g' hg'
      have hgq : act hX hY x0 y0 g q = q' := by
        show (eqv hX hY x0 y0).symm (Abelianization.of g * eqv hX hY x0 y0 q) = q'
        rw [hg, inv_mul_cancel_right, Equiv.symm_apply_apply]
      have h3 : (eqv hX hY x0 y0).symm (Abelianization.of g' * eqv hX hY x0 y0 q) =
          (eqv hX hY x0 y0).symm (Abelianization.of g * eqv hX hY x0 y0 q) := hg'.trans hgq.symm
      exact of_inj_of_comm hc (mul_right_cancel ((eqv hX hY x0 y0).symm.injective h3))

end Contracted

end Mo271260

open Mo271260

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro G _ X Y _ _ hX hY
  obtain ⟨⟨x0⟩, hXu⟩ := hX
  obtain ⟨⟨y0⟩, hYu⟩ := hY
  refine ⟨⟨eqv hXu hYu x0 y0⟩, ⟨act hXu hYu x0 y0, act_mk hXu hYu x0 y0, act_iff hXu hYu x0 y0⟩,
    fun hfin => ⟨?_, ?_⟩⟩
  · rintro ⟨inst, hT⟩
    obtain ⟨⟨q0⟩, hst⟩ := hT
    have hbij : Function.Bijective (fun g : G => g • q0) :=
      ⟨fun g h hgh => (hst q0 (h • q0)).unique hgh rfl, fun q => (hst q0 q).exists⟩
    have hcard : Nat.card G = Nat.card (Abelianization G) :=
      (Nat.card_congr (Equiv.ofBijective _ hbij)).trans (Nat.card_congr (eqv hXu hYu x0 y0))
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)
    have hq : Nat.card (G ⧸ commutator G) = Nat.card G := hcard.symm
    rw [hq] at hmul
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h1 : Nat.card (commutator G) = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (hmul.symm.trans (mul_one _).symm)
    have hbot : commutator G = ⊥ := Subgroup.card_eq_one.mp h1
    intro a b
    have hmem : ⁅a, b⁆ ∈ commutator G := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨a, b, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact commutatorElement_eq_one_iff_mul_comm.mp hmem
  · intro hc
    refine ⟨{ smul := act hXu hYu x0 y0
              one_smul := act_one hXu hYu x0 y0
              mul_smul := act_mul hXu hYu x0 y0 }, ?_⟩
    unfold IsTorsor
    refine ⟨⟨Quot.mk _ (x0, y0)⟩, fun q q' => ?_⟩
    exact (act_iff hXu hYu x0 y0).mpr hc q q'
