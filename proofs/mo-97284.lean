import OMAStatements.S_mo_97284

open OMA.S_mo_97284

open scoped Classical

namespace Aux97284

noncomputable def mob (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using h)

lemma mob_00 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : (mob a b c d h) 0 0 = a := rfl
lemma mob_01 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : (mob a b c d h) 0 1 = b := rfl
lemma mob_10 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : (mob a b c d h) 1 0 = c := rfl
lemma mob_11 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : (mob a b c d h) 1 1 = d := rfl

lemma mob_infty (a b c d : ℂ) (h : a * d - b * c ≠ 0) :
    mob a b c d h • (OnePoint.infty : OnePoint ℂ) =
      if c = 0 then OnePoint.infty else ((a / c : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite, mob_10, mob_00]

lemma mob_coe (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    mob a b c d h • ((z : ℂ) : OnePoint ℂ) =
      if c * z + d = 0 then OnePoint.infty else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite, mob_10, mob_11, mob_00, mob_01]

lemma ev (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z w : ℂ) (hc : c * z + d ≠ 0)
    (hw : a * z + b = w * (c * z + d)) :
    mob a b c d h • ((z : ℂ) : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ) := by
  rw [mob_coe, if_neg hc]
  congr 1
  rw [hw, mul_div_assoc, div_self hc, mul_one]

lemma ev_inf (a b c d : ℂ) (h : a * d - b * c ≠ 0) (z : ℂ) (hc : c * z + d = 0) :
    mob a b c d h • ((z : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  rw [mob_coe, if_pos hc]

def S5 (w : ℂ) : Prop := w = 0 ∨ w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I

lemma coe_mem_X (w : ℂ) : ((w : ℂ) : OnePoint ℂ) ∈ X0 ↔ S5 w := by
  simp [X0, S5]

lemma infty_mem_X : (OnePoint.infty : OnePoint ℂ) ∈ X0 := by
  simp [X0]

lemma X_finite : X0.Finite := by
  unfold X0
  exact Set.toFinite _

lemma key (α β : ℂ) (hα : α ≠ 0) (h0 : S5 β) (h1 : S5 (α + β)) (h2 : S5 (-α + β)) :
    β = 0 ∧ (α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) := by
  have hβ : β = ((α + β) + (-α + β)) / 2 := by ring
  have hα' : α = ((α + β) - (-α + β)) / 2 := by ring
  unfold S5 at h0 h1 h2
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hβ hα' <;> subst hβ <;> subst hα' <;>
    rcases h0 with h0 | h0 | h0 | h0 | h0 <;> simp [Complex.ext_iff] at h0 hα ⊢ <;> try (norm_num at h0) <;> try norm_num

lemma mul_S5 (α z : ℂ) (hα : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) (hz : S5 z) :
    S5 (α * z) := by
  unfold S5 at hz ⊢
  rcases hα with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    simp


noncomputable def Hs : Subgroup (Equiv.Perm (OnePoint ℂ)) where
  carrier := {σ | (∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ z : OnePoint ℂ, σ z = g • z) ∧
    σ '' X0 = X0}
  mul_mem' := by
    rintro a b ⟨⟨g, hg⟩, ha⟩ ⟨⟨h, hh⟩, hb⟩
    refine ⟨⟨g * h, fun z => ?_⟩, ?_⟩
    · rw [Equiv.Perm.mul_apply, hh, hg, mul_smul]
    · rw [Equiv.Perm.coe_mul, Set.image_comp, hb, ha]
  one_mem' := by
    refine ⟨⟨1, fun z => ?_⟩, ?_⟩
    · simp
    · simp
  inv_mem' := by
    rintro a ⟨⟨g, hg⟩, ha⟩
    refine ⟨⟨g⁻¹, fun z => ?_⟩, ?_⟩
    · rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hg, smul_inv_smul]
    · rw [Equiv.Perm.inv_def]
      conv_lhs => rw [← ha]
      exact Equiv.symm_image_image _ _

lemma mem_Hs_of_maps (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hg : ∀ x ∈ X0, g • x ∈ X0) :
    MulAction.toPerm g ∈ Hs := by
  refine ⟨⟨g, fun z => rfl⟩, ?_⟩
  have hm : Set.MapsTo (MulAction.toPerm g) X0 X0 := fun x hx => hg x hx
  have hb := (X_finite.injOn_iff_bijOn_of_mapsTo hm).mp
    (MulAction.toPerm g).injective.injOn
  exact hb.image_eq

lemma stab_form (σ : Equiv.Perm (OnePoint ℂ)) (hσ : σ ∈ Hs)
    (hinf : σ OnePoint.infty = OnePoint.infty) :
    ∃ α : ℂ, (α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) ∧
      ∀ z : ℂ, σ (z : OnePoint ℂ) = ((α * z : ℂ) : OnePoint ℂ) := by
  obtain ⟨⟨g, hg⟩, hX⟩ := hσ
  have h10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp (by rw [← hg]; exact hinf)
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    have := g.det_ne_zero
    rw [Matrix.det_fin_two, h10] at this
    simpa using this
  have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have hz : ∀ z : ℂ, σ (z : OnePoint ℂ) =
      ((g 0 0 / g 1 1 * z + g 0 1 / g 1 1 : ℂ) : OnePoint ℂ) := by
    intro z
    rw [hg, OnePoint.smul_some_eq_ite, h10]
    simp only [zero_mul, zero_add, if_neg hd]
    congr 1
    ring
  have hmem : ∀ x ∈ X0, σ x ∈ X0 := fun x hx => hX ▸ Set.mem_image_of_mem σ hx
  have hX0 : ((0 : ℂ) : OnePoint ℂ) ∈ X0 := by simp [X0]
  have hX1 : ((1 : ℂ) : OnePoint ℂ) ∈ X0 := by simp [X0]
  have hXm1 : ((-1 : ℂ) : OnePoint ℂ) ∈ X0 := by simp [X0]
  have e0 := hmem _ hX0
  have e1 := hmem _ hX1
  have e2 := hmem _ hXm1
  rw [hz, coe_mem_X] at e0 e1 e2
  have := key (g 0 0 / g 1 1) (g 0 1 / g 1 1) (div_ne_zero ha hd) (by simpa using e0)
    (by simpa [add_comm] using e1) (by simpa [add_comm] using e2)
  refine ⟨g 0 0 / g 1 1, this.2, fun z => ?_⟩
  rw [hz, this.1]
  simp

lemma diag_maps (α : ℂ) (hα : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I)
    (hdet : α * 1 - 0 * 0 ≠ 0) : ∀ x ∈ X0, mob α 0 0 1 hdet • x ∈ X0 := by
  intro x hx
  have hx' : x = OnePoint.infty ∨ ∃ z : ℂ, S5 z ∧ x = (z : OnePoint ℂ) := by
    simp only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by simp [S5], rfl⟩
    · exact Or.inr ⟨1, by simp [S5], rfl⟩
    · exact Or.inr ⟨-1, by simp [S5], rfl⟩
    · exact Or.inr ⟨Complex.I, by simp [S5], rfl⟩
    · exact Or.inr ⟨-Complex.I, by simp [S5], rfl⟩
  rcases hx' with rfl | ⟨z, hz, rfl⟩
  · rw [mob_infty, if_pos rfl]
    exact infty_mem_X
  · rw [mob_coe, if_neg (by simp)]
    rw [coe_mem_X]
    simpa using mul_S5 α z hα hz


lemma X_ncard : X0.ncard = 6 := by
  unfold X0
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals first | exact Set.toFinite _ | norm_num [Complex.ext_iff]

lemma s_det : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
lemma t_det : (1 : ℂ) * (-1) - 1 * 1 ≠ 0 := by norm_num
lemma r_det : Complex.I * 1 - 0 * 0 ≠ 0 := by simp

lemma X_cases (x : OnePoint ℂ) (hx : x ∈ X0) :
    x = OnePoint.infty ∨ x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ((1 : ℂ) : OnePoint ℂ) ∨
      x = ((-1 : ℂ) : OnePoint ℂ) ∨ x = ((Complex.I : ℂ) : OnePoint ℂ) ∨
      x = ((-Complex.I : ℂ) : OnePoint ℂ) := by
  simpa only [X0, Set.mem_insert_iff, Set.mem_singleton_iff] using hx

lemma s_maps : ∀ x ∈ X0, mob 0 1 1 0 s_det • x ∈ X0 := by
  intro x hx
  rcases X_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mob_infty, if_neg one_ne_zero]; simp [X0]
  · rw [ev_inf _ _ _ _ _ _ (by simp)]; exact infty_mem_X
  · rw [ev _ _ _ _ _ _ 1 (by simp) (by simp)]; simp [X0]
  · rw [ev _ _ _ _ _ _ (-1) (by simp) (by simp)]; simp [X0]
  · rw [ev _ _ _ _ _ _ (-Complex.I) (by simp) (by simp)]; simp [X0]
  · rw [ev _ _ _ _ _ _ Complex.I (by simp) (by simp)]; simp [X0]

lemma t_maps : ∀ x ∈ X0, mob 1 1 1 (-1) t_det • x ∈ X0 := by
  intro x hx
  rcases X_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mob_infty, if_neg one_ne_zero]; simp [X0]
  · rw [ev _ _ _ _ _ _ (-1) (by simp) (by simp)]; simp [X0]
  · rw [ev_inf _ _ _ _ _ _ (by simp)]; exact infty_mem_X
  · rw [ev _ _ _ _ _ _ 0 (by norm_num) (by norm_num)]; simp [X0]
  · rw [ev _ _ _ _ _ _ (-Complex.I) (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])]
    simp [X0]
  · rw [ev _ _ _ _ _ _ Complex.I (by simp [Complex.ext_iff]) (by simp [Complex.ext_iff])]
    simp [X0]

noncomputable def sH : Hs := ⟨MulAction.toPerm (mob 0 1 1 0 s_det), mem_Hs_of_maps _ s_maps⟩
noncomputable def tH : Hs := ⟨MulAction.toPerm (mob 1 1 1 (-1) t_det), mem_Hs_of_maps _ t_maps⟩
noncomputable def rH : Hs :=
  ⟨MulAction.toPerm (mob Complex.I 0 0 1 r_det),
    mem_Hs_of_maps _ (diag_maps Complex.I (by simp) r_det)⟩

lemma orb_step {y : OnePoint ℂ} (hy : y ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ))
    (g : Hs) : g • y ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
  obtain ⟨h, rfl⟩ := hy
  exact ⟨g * h, mul_smul g h _⟩

lemma X_sub_orbit : X0 ⊆ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
    refine ⟨sH, ?_⟩
    show mob 0 1 1 0 s_det • (OnePoint.infty : OnePoint ℂ) = _
    rw [mob_infty, if_neg one_ne_zero]
    simp
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
    refine ⟨tH, ?_⟩
    show mob 1 1 1 (-1) t_det • (OnePoint.infty : OnePoint ℂ) = _
    rw [mob_infty, if_neg one_ne_zero]
    simp
  have hm1 : ((-1 : ℂ) : OnePoint ℂ) ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
    have := orb_step h0 tH
    have e : tH • ((0 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) :=
      ev 1 1 1 (-1) t_det 0 (-1) (by simp) (by simp)
    rwa [e] at this
  have hi : ((Complex.I : ℂ) : OnePoint ℂ) ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
    have := orb_step h1 rH
    have e : rH • ((1 : ℂ) : OnePoint ℂ) = ((Complex.I : ℂ) : OnePoint ℂ) :=
      ev Complex.I 0 0 1 r_det 1 Complex.I (by simp) (by simp)
    rwa [e] at this
  have hmi : ((-Complex.I : ℂ) : OnePoint ℂ) ∈ MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) := by
    have := orb_step hm1 rH
    have e : rH • ((-1 : ℂ) : OnePoint ℂ) = ((-Complex.I : ℂ) : OnePoint ℂ) :=
      ev Complex.I 0 0 1 r_det (-1) (-Complex.I) (by simp) (by simp)
    rwa [e] at this
  intro x hx
  rcases X_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact MulAction.mem_orbit_self _
  · exact h0
  · exact h1
  · exact hm1
  · exact hi
  · exact hmi

lemma orbit_eq : MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ) = X0 := by
  refine Set.Subset.antisymm ?_ X_sub_orbit
  rintro _ ⟨h, rfl⟩
  have hX := h.2.2
  have : (h.1 : Equiv.Perm (OnePoint ℂ)) OnePoint.infty ∈ X0 :=
    hX ▸ Set.mem_image_of_mem _ infty_mem_X
  exact this

lemma orbit_card : Nat.card (MulAction.orbit Hs (OnePoint.infty : OnePoint ℂ)) = 6 := by
  rw [orbit_eq, Nat.card_coe_set_eq, X_ncard]


abbrev StabT : Type := MulAction.stabilizer Hs (OnePoint.infty : OnePoint ℂ)

lemma stab_inf (s : StabT) : (s.1.1 : Equiv.Perm (OnePoint ℂ)) OnePoint.infty = OnePoint.infty :=
  MulAction.mem_stabilizer_iff.mp s.2

noncomputable def fS (s : StabT) : OnePoint ℂ :=
  (s.1.1 : Equiv.Perm (OnePoint ℂ)) ((1 : ℂ) : OnePoint ℂ)

lemma fS_inj : Function.Injective fS := by
  intro s t hst
  obtain ⟨α, hα, hs⟩ := stab_form s.1.1 s.1.2 (stab_inf s)
  obtain ⟨β, hβ, ht⟩ := stab_form t.1.1 t.1.2 (stab_inf t)
  have h1 : α = β := by
    have := hst
    simp only [fS, hs, ht, mul_one] at this
    exact OnePoint.coe_eq_coe.mp this
  subst h1
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro z
  induction z using OnePoint.rec with
  | infty => rw [stab_inf s, stab_inf t]
  | coe z => rw [hs, ht]

lemma stab_exists (α : ℂ) (hα : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I) :
    ∃ s : StabT, fS s = ((α : ℂ) : OnePoint ℂ) := by
  have hne : α ≠ 0 := by
    rcases hα with rfl | rfl | rfl | rfl <;> simp
  have hdet : α * 1 - 0 * 0 ≠ 0 := by simpa using hne
  refine ⟨⟨⟨MulAction.toPerm (mob α 0 0 1 hdet),
    mem_Hs_of_maps _ (diag_maps α hα hdet)⟩, ?_⟩, ?_⟩
  · refine MulAction.mem_stabilizer_iff.mpr ?_
    show mob α 0 0 1 hdet • (OnePoint.infty : OnePoint ℂ) = _
    rw [mob_infty, if_pos rfl]
  · show mob α 0 0 1 hdet • ((1 : ℂ) : OnePoint ℂ) = _
    exact ev α 0 0 1 hdet 1 α (by simp) (by simp)

lemma range_fS : Set.range fS = {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ),
    ((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨α, hα, hs⟩ := stab_form s.1.1 s.1.2 (stab_inf s)
    have : fS s = ((α : ℂ) : OnePoint ℂ) := by
      simp only [fS, hs, mul_one]
    rw [this]
    rcases hα with rfl | rfl | rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact stab_exists 1 (by simp)
    · exact stab_exists (-1) (by simp)
    · exact stab_exists Complex.I (by simp)
    · exact stab_exists (-Complex.I) (by simp)

lemma stab_card : Nat.card StabT = 4 := by
  rw [Nat.card_congr (Equiv.ofInjective fS fS_inj), Nat.card_coe_set_eq, range_fS]
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  all_goals first | exact Set.toFinite _ | norm_num [Complex.ext_iff]

lemma card_Hs : Nat.card Hs = 24 := by
  rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Hs
    (OnePoint.infty : OnePoint ℂ)), Nat.card_prod, orbit_card, stab_card]


/-! ### Counting the octahedra through a triple -/

def Gp (σ : Equiv.Perm (OnePoint ℂ)) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ z : OnePoint ℂ, σ z = g • z

lemma Gp_mul {σ τ : Equiv.Perm (OnePoint ℂ)} (h1 : Gp σ) (h2 : Gp τ) : Gp (σ * τ) := by
  obtain ⟨g, hg⟩ := h1
  obtain ⟨h, hh⟩ := h2
  exact ⟨g * h, fun z => by rw [Equiv.Perm.mul_apply, hh, hg, mul_smul]⟩

lemma Gp_inv {σ : Equiv.Perm (OnePoint ℂ)} (h1 : Gp σ) : Gp σ⁻¹ := by
  obtain ⟨g, hg⟩ := h1
  exact ⟨g⁻¹, fun z => by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hg, smul_inv_smul]⟩

lemma exists_normal (p q r : OnePoint ℂ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, g • p = OnePoint.infty ∧
      g • q = ((0 : ℂ) : OnePoint ℂ) ∧ g • r = ((1 : ℂ) : OnePoint ℂ) := by
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hpq
    | coe q =>
      induction r using OnePoint.rec with
      | infty => exact absurd rfl hpr
      | coe r =>
        have hrq : r - q ≠ 0 := sub_ne_zero.mpr (fun h => hqr (by rw [h]))
        have hdet : (1 : ℂ) * (r - q) - (-q) * 0 ≠ 0 := by simpa using hrq
        refine ⟨mob 1 (-q) 0 (r - q) hdet, ?_, ?_, ?_⟩
        · rw [mob_infty, if_pos rfl]
        · exact ev _ _ _ _ _ q 0 (by simpa using hrq) (by ring)
        · exact ev _ _ _ _ _ r 1 (by simpa using hrq) (by ring)
  | coe p =>
    induction q using OnePoint.rec with
    | infty =>
      induction r using OnePoint.rec with
      | infty => exact absurd rfl hqr
      | coe r =>
        have hrp : r - p ≠ 0 := sub_ne_zero.mpr (fun h => hpr (by rw [h]))
        have hdet : (0 : ℂ) * (-p) - (r - p) * 1 ≠ 0 := by
          intro h; apply hrp; linear_combination (-1 : ℂ) * h
        refine ⟨mob 0 (r - p) 1 (-p) hdet, ?_, ?_, ?_⟩
        · exact ev_inf _ _ _ _ _ p (by ring)
        · rw [mob_infty, if_neg one_ne_zero]; simp
        · exact ev _ _ _ _ _ r 1 (by intro h; apply hrp; linear_combination h) (by ring)
    | coe q =>
      induction r using OnePoint.rec with
      | infty =>
        have hqp : q - p ≠ 0 := sub_ne_zero.mpr (fun h => hpq (by rw [h]))
        have hdet : (1 : ℂ) * (-p) - (-q) * 1 ≠ 0 := by
          intro h; apply hqp; linear_combination h
        refine ⟨mob 1 (-q) 1 (-p) hdet, ?_, ?_, ?_⟩
        · exact ev_inf _ _ _ _ _ p (by ring)
        · exact ev _ _ _ _ _ q 0 (by intro h; apply hqp; linear_combination h) (by ring)
        · rw [mob_infty, if_neg one_ne_zero]; simp
      | coe r =>
        have hqp : q - p ≠ 0 := sub_ne_zero.mpr (fun h => hpq (by rw [h]))
        have hrp : r - p ≠ 0 := sub_ne_zero.mpr (fun h => hpr (by rw [h]))
        have hrq : r - q ≠ 0 := sub_ne_zero.mpr (fun h => hqr (by rw [h]))
        have hdet : (r - p) * (-p * (r - q)) - (-q * (r - p)) * (r - q) ≠ 0 := by
          have : (r - p) * (-p * (r - q)) - (-q * (r - p)) * (r - q) = (r - p) * (r - q) * (q - p) := by
            ring
          rw [this]
          exact mul_ne_zero (mul_ne_zero hrp hrq) hqp
        refine ⟨mob (r - p) (-q * (r - p)) (r - q) (-p * (r - q)) hdet, ?_, ?_, ?_⟩
        · exact ev_inf _ _ _ _ _ p (by ring)
        · refine ev _ _ _ _ _ q 0 ?_ (by ring)
          have : (r - q) * q + -p * (r - q) = (r - q) * (q - p) := by ring
          rw [this]
          exact mul_ne_zero hrq hqp
        · refine ev _ _ _ _ _ r 1 ?_ (by ring)
          have : (r - q) * r + -p * (r - q) = (r - q) * (r - p) := by ring
          rw [this]
          exact mul_ne_zero hrq hrp

lemma fix_all (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (h1 : g • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty)
    (h2 : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h3 : g • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) : ∀ z : OnePoint ℂ, g • z = z := by
  have hc : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp h1
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    have := g.det_ne_zero
    rw [Matrix.det_fin_two, hc] at this
    simpa using this
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  rw [OnePoint.smul_some_eq_ite, hc] at h2 h3
  simp only [mul_zero, zero_add, if_neg hd, mul_one] at h2 h3
  have hb : g 0 1 = 0 := by
    have := OnePoint.coe_eq_coe.mp h2
    simpa [hd] using this
  have ha : g 0 0 = g 1 1 := by
    have := OnePoint.coe_eq_coe.mp h3
    rw [hb] at this
    field_simp at this
    simpa using this
  intro z
  induction z using OnePoint.rec with
  | infty => exact h1
  | coe z =>
    rw [OnePoint.smul_some_eq_ite, hc]
    simp only [zero_mul, zero_add, if_neg hd]
    rw [hb, ha]
    congr 1
    field_simp
    ring

def N3 : Fin 3 → OnePoint ℂ := ![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)]

lemma N3_inj : Function.Injective N3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [N3] at h ⊢

lemma normal_triple (u : Fin 3 → OnePoint ℂ) (hu : Function.Injective u) :
    ∃ n : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ i, n • u i = N3 i := by
  obtain ⟨n, h0, h1, h2⟩ := exists_normal (u 0) (u 1) (u 2)
    (fun h => by have := hu h; simp at this) (fun h => by have := hu h; simp at this)
    (fun h => by have := hu h; simp at this)
  refine ⟨n, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma gp_exists_map (u v : Fin 3 → OnePoint ℂ) (hu : Function.Injective u)
    (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (OnePoint ℂ), Gp σ ∧ ∀ i, σ (u i) = v i := by
  obtain ⟨n, hn⟩ := normal_triple u hu
  obtain ⟨m, hm⟩ := normal_triple v hv
  refine ⟨MulAction.toPerm (m⁻¹ * n), ⟨m⁻¹ * n, fun z => rfl⟩, fun i => ?_⟩
  show (m⁻¹ * n) • u i = v i
  rw [mul_smul, hn, ← hm, inv_smul_smul]

lemma gp_unique (u : Fin 3 → OnePoint ℂ) (hu : Function.Injective u)
    (σ τ : Equiv.Perm (OnePoint ℂ)) (hσ : Gp σ) (hτ : Gp τ) (h : ∀ i, σ (u i) = τ (u i)) :
    σ = τ := by
  obtain ⟨n, hn⟩ := normal_triple u hu
  obtain ⟨g, hg⟩ := hσ
  obtain ⟨k, hk⟩ := hτ
  have hfix : ∀ i, (n * (k⁻¹ * g) * n⁻¹) • N3 i = N3 i := by
    intro i
    rw [← hn i]
    simp only [mul_smul, inv_smul_smul]
    rw [← hg (u i), h i, hk (u i), inv_smul_smul]
  have hall := fix_all _ (by simpa [N3] using hfix 0) (by simpa [N3] using hfix 1)
    (by simpa [N3] using hfix 2)
  have hgk : ∀ x : OnePoint ℂ, g • x = k • x := by
    intro x
    have := hall (n • x)
    simp only [mul_smul, inv_smul_smul] at this
    have h2 := MulAction.injective n this
    exact inv_smul_eq_iff.mp h2
  exact Equiv.ext fun x => by rw [hg, hk, hgk x]

/-- Permutations coming from Mobius maps whose image of the six-point set contains the given points. -/
def AT (P : Set (OnePoint ℂ) → Prop) : Type :=
  {σ : Equiv.Perm (OnePoint ℂ) // Gp σ ∧ P (σ '' X0)}

def TT (P : Set (OnePoint ℂ) → Prop) : Type :=
  {Y : Set (OnePoint ℂ) // (∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
    Y = (fun z => g • z) '' X0) ∧ P Y}

lemma gp_img {σ : Equiv.Perm (OnePoint ℂ)} (h : Gp σ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, σ '' X0 = (fun z => g • z) '' X0 := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have : (σ : OnePoint ℂ → OnePoint ℂ) = fun z => g • z := funext hg
  rw [this]

lemma exists_secA (P : Set (OnePoint ℂ) → Prop) (Y : TT P) :
    ∃ σ : AT P, σ.1 '' X0 = Y.1 := by
  obtain ⟨⟨g, hg⟩, hP⟩ := Y.2
  have himg : (MulAction.toPerm g : Equiv.Perm (OnePoint ℂ)) '' X0 = Y.1 := by
    rw [hg]; rfl
  exact ⟨⟨MulAction.toPerm g, ⟨g, fun z => rfl⟩, by rw [himg]; exact hP⟩, himg⟩

noncomputable def secA (P : Set (OnePoint ℂ) → Prop) (Y : TT P) : AT P :=
  Classical.choose (exists_secA P Y)

lemma secA_spec (P : Set (OnePoint ℂ) → Prop) (Y : TT P) : (secA P Y).1 '' X0 = Y.1 :=
  Classical.choose_spec (exists_secA P Y)

lemma secA_congr (P : Set (OnePoint ℂ) → Prop) {Y Y' : TT P} (h : Y.1 = Y'.1) :
    secA P Y = secA P Y' := by
  have : Y = Y' := Subtype.ext h
  rw [this]

lemma inv_image_self (σ : Equiv.Perm (OnePoint ℂ)) : ⇑(σ⁻¹) '' (σ '' X0) = X0 := by
  rw [Equiv.Perm.inv_def]
  exact Equiv.symm_image_image _ _

def imgT {P : Set (OnePoint ℂ) → Prop} (σ : AT P) : TT P := ⟨σ.1 '' X0, gp_img σ.2.1, σ.2.2⟩

lemma img_mul (P : Set (OnePoint ℂ) → Prop) (Y : TT P) (h : Hs) :
    ((secA P Y).1 * h.1) '' X0 = Y.1 := by
  rw [Equiv.Perm.coe_mul, Set.image_comp, h.2.2, secA_spec]

noncomputable def corr {P : Set (OnePoint ℂ) → Prop} (σ : AT P) : Hs :=
  ⟨(secA P (imgT σ)).1⁻¹ * σ.1, Gp_mul (Gp_inv (secA P (imgT σ)).2.1) σ.2.1, by
    rw [Equiv.Perm.coe_mul, Set.image_comp]
    have := secA_spec P (imgT σ)
    simp only [imgT] at this
    rw [← this]
    exact inv_image_self _⟩

noncomputable def equivAT (P : Set (OnePoint ℂ) → Prop) : AT P ≃ TT P × Hs where
  toFun σ := (imgT σ, corr σ)
  invFun p :=
    ⟨(secA P p.1).1 * p.2.1, Gp_mul (secA P p.1).2.1 p.2.2.1, by
      rw [img_mul]
      exact p.1.2.2⟩
  left_inv σ := by
    apply Subtype.ext
    simp [corr]
  right_inv p := by
    have hY : imgT (⟨(secA P p.1).1 * p.2.1, Gp_mul (secA P p.1).2.1 p.2.2.1, by
        rw [img_mul]
        exact p.1.2.2⟩ : AT P) = p.1 := by
      apply Subtype.ext
      exact img_mul P p.1 p.2
    refine Prod.ext hY ?_
    apply Subtype.ext
    show (secA P (imgT _)).1⁻¹ * ((secA P p.1).1 * p.2.1) = p.2.1
    rw [secA_congr P (congrArg Subtype.val hY), inv_mul_cancel_left]

lemma card_AT (P : Set (OnePoint ℂ) → Prop) :
    Nat.card (AT P) = Nat.card (TT P) * 24 := by
  rw [Nat.card_congr (equivAT P), Nat.card_prod]
  congr 1
  exact card_Hs


def Pu (u : Fin 3 → OnePoint ℂ) (Y : Set (OnePoint ℂ)) : Prop := ∀ i, u i ∈ Y

lemma inv_mem_X (σ : Equiv.Perm (OnePoint ℂ)) {y : OnePoint ℂ} (hy : y ∈ σ '' X0) : σ⁻¹ y ∈ X0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using hx

noncomputable def embMap (u : Fin 3 → OnePoint ℂ) (hu : Function.Injective u) (σ : AT (Pu u)) :
    Fin 3 ↪ ↥X0 :=
  ⟨fun i => ⟨σ.1⁻¹ (u i), inv_mem_X σ.1 (σ.2.2 i)⟩,
    fun _ _ h => hu (σ.1⁻¹.injective (congrArg Subtype.val h))⟩

lemma embMap_bij (u : Fin 3 → OnePoint ℂ) (hu : Function.Injective u) :
    Function.Bijective (embMap u hu) := by
  constructor
  · intro σ τ h
    have hw : ∀ i, σ.1⁻¹ (u i) = τ.1⁻¹ (u i) := fun i =>
      congrArg Subtype.val (DFunLike.congr_fun h i)
    apply Subtype.ext
    refine gp_unique (fun i => σ.1⁻¹ (u i)) ?_ σ.1 τ.1 σ.2.1 τ.2.1 ?_
    · intro i j hij
      exact hu (σ.1⁻¹.injective hij)
    · intro i
      show σ.1 (σ.1⁻¹ (u i)) = τ.1 (σ.1⁻¹ (u i))
      have e1 : σ.1 (σ.1⁻¹ (u i)) = u i := by simp
      have e2 : τ.1 (σ.1⁻¹ (u i)) = u i := by
        rw [hw i]
        simp
      rw [e1, e2]
  · intro e
    have hinj : Function.Injective (fun i => ((e i : ↥X0) : OnePoint ℂ)) := by
      intro i j h
      exact e.injective (Subtype.ext h)
    obtain ⟨σ, hσ, hσu⟩ := gp_exists_map (fun i => ((e i : ↥X0) : OnePoint ℂ)) u hinj hu
    refine ⟨⟨σ, hσ, fun i => ⟨(e i : OnePoint ℂ), (e i).2, hσu i⟩⟩, ?_⟩
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    show σ⁻¹ (u i) = (e i : OnePoint ℂ)
    rw [← hσu i]
    simp

lemma card_emb : Nat.card (Fin 3 ↪ ↥X0) = 120 := by
  have : Fintype ↥X0 := X_finite.fintype
  have h6 : Fintype.card ↥X0 = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, X_ncard]
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, h6]
  simp [Nat.descFactorial]

lemma card_TT_congr {P Q : Set (OnePoint ℂ) → Prop} (h : ∀ Y, P Y ↔ Q Y) :
    Nat.card (TT P) = Nat.card (TT Q) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun Y => and_congr Iff.rfl (h Y))

lemma count5 (a b c : OnePoint ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card (TT (fun Y => a ∈ Y ∧ b ∈ Y ∧ c ∈ Y)) = 5 := by
  have hu : Function.Injective (![a, b, c] : Fin 3 → OnePoint ℂ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have h1 : Nat.card (AT (Pu ![a, b, c])) = 120 := by
    rw [Nat.card_congr (Equiv.ofBijective _ (embMap_bij _ hu)), card_emb]
  have h2 := card_AT (Pu ![a, b, c])
  have h3 : Nat.card (TT (Pu ![a, b, c])) = 5 := by omega
  rw [← h3]
  refine card_TT_congr fun Y => ?_
  constructor
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro h
    exact ⟨h 0, h 1, h 2⟩


/-! ### The explicit description -/

abbrev F4 (u : ℂ) : Prop := u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I

lemma mem_U4_iff (u : ℂ) : u ∈ U4 ↔ F4 u := by
  simp [U4, F4]

lemma F4_ne (u : ℂ) (h : F4 u) : u ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma F4_inv (u : ℂ) (h : F4 u) : F4 u⁻¹ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [F4]

lemma F4_S5 (u : ℂ) (h : F4 u) : S5 u := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [S5]

lemma S5_F4 (z : ℂ) (h : S5 z) (h0 : z ≠ 0) : F4 z := by
  rcases h with h | h | h | h | h
  · exact absurd h h0
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

lemma X0_dec (x : OnePoint ℂ) (hx : x ∈ X0) :
    x = OnePoint.infty ∨ ∃ z : ℂ, S5 z ∧ x = (z : OnePoint ℂ) := by
  rcases X_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨0, by simp [S5], rfl⟩
  · exact Or.inr ⟨1, by simp [S5], rfl⟩
  · exact Or.inr ⟨-1, by simp [S5], rfl⟩
  · exact Or.inr ⟨Complex.I, by simp [S5], rfl⟩
  · exact Or.inr ⟨-Complex.I, by simp [S5], rfl⟩

lemma tS5 (z : ℂ) (hz : S5 z) (h1 : z ≠ 1) : S5 ((z + 1) / (z - 1)) := by
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · norm_num [S5]
  · exact absurd rfl h1
  · norm_num [S5]
  · have h : (Complex.I : ℂ) - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have : (Complex.I + 1) / (Complex.I - 1) = -Complex.I := by
      rw [div_eq_iff h]
      linear_combination (1 : ℂ) * Complex.I_sq
    rw [this]
    simp [S5]
  · have h : (-Complex.I : ℂ) - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have : (-Complex.I + 1) / (-Complex.I - 1) = Complex.I := by
      rw [div_eq_iff h]
      linear_combination (1 : ℂ) * Complex.I_sq
    rw [this]
    simp [S5]

lemma form2_maps (u : ℂ) (hu : F4 u) (hdet : (0 : ℂ) * 0 - u * 1 ≠ 0) :
    ∀ x ∈ X0, mob 0 u 1 0 hdet • x ∈ X0 := by
  intro x hx
  rcases X0_dec x hx with rfl | ⟨z, hz, rfl⟩
  · rw [mob_infty, if_neg one_ne_zero]
    simp [X0]
  · by_cases h0 : z = 0
    · subst h0
      rw [ev_inf _ _ _ _ _ _ (by simp)]
      exact infty_mem_X
    · have hz' := S5_F4 z hz h0
      rw [mob_coe, if_neg (by simpa using h0), coe_mem_X]
      have : (0 * z + u) / (1 * z + 0) = u * z⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      exact mul_S5 u z⁻¹ hu (F4_S5 _ (F4_inv z hz'))

lemma form3_maps (u w : ℂ) (hu : F4 u) (hw : F4 w)
    (hdet : u * -w - u * w * 1 ≠ 0) :
    ∀ x ∈ X0, mob u (u * w) 1 (-w) hdet • x ∈ X0 := by
  intro x hx
  have hw0 := F4_ne w hw
  rcases X0_dec x hx with rfl | ⟨z, hz, rfl⟩
  · rw [mob_infty, if_neg one_ne_zero]
    rw [show ((u / 1 : ℂ) : OnePoint ℂ) = ((u : ℂ) : OnePoint ℂ) by simp, coe_mem_X]
    exact F4_S5 u hu
  · by_cases hzw : z = w
    · subst hzw
      rw [ev_inf _ _ _ _ _ _ (by ring)]
      exact infty_mem_X
    · have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
      rw [mob_coe, if_neg (by intro h; apply hzw'; linear_combination h), coe_mem_X]
      have hz' : S5 (z / w) := by
        have : z / w = w⁻¹ * z := by ring
        rw [this]
        exact mul_S5 _ _ (F4_inv w hw) hz
      have hne : z / w ≠ 1 := by
        intro h
        apply hzw
        field_simp at h
        exact h
      have : (u * z + u * w) / (1 * z + -w) = u * ((z / w + 1) / (z / w - 1)) := by
        have : (1 : ℂ) * z + -w = z - w := by ring
        rw [this]
        field_simp
      rw [this]
      exact mul_S5 u _ hu (tS5 _ hz' hne)

lemma oct_maps (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral) : ∀ x ∈ X0, g • x ∈ X0 := by
  obtain ⟨u, hu, w, hw, h⟩ := hM
  rw [mem_U4_iff] at hu hw
  have hu0 := F4_ne u hu
  rcases h with h | h | h
  · have hdet : u * 1 - 0 * 0 ≠ 0 := by simpa using hu0
    have : g = mob u 0 0 1 hdet := Units.ext h
    subst this
    exact diag_maps u hu hdet
  · have hdet : (0 : ℂ) * 0 - u * 1 ≠ 0 := by simpa using hu0
    have : g = mob 0 u 1 0 hdet := Units.ext h
    subst this
    exact form2_maps u hu hdet
  · have hw0 := F4_ne w hw
    have hdet : u * -w - u * w * 1 ≠ 0 := by
      have : u * -w - u * w * 1 = -(2 * (u * w)) := by ring
      rw [this]
      simp [hu0, hw0]
    have : g = mob u (u * w) 1 (-w) hdet := Units.ext h
    subst this
    exact form3_maps u w hu hw hdet

lemma oct_mem (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral) : MulAction.toPerm g ∈ Hs :=
  mem_Hs_of_maps g (oct_maps g hM)

lemma s_invol (t : OnePoint ℂ) :
    (MulAction.toPerm (mob 0 1 1 0 s_det) : Equiv.Perm (OnePoint ℂ))
      ((MulAction.toPerm (mob 0 1 1 0 s_det) : Equiv.Perm (OnePoint ℂ)) t) = t := by
  show mob 0 1 1 0 s_det • (mob 0 1 1 0 s_det • t) = t
  induction t using OnePoint.rec with
  | infty =>
    rw [mob_infty, if_neg one_ne_zero]
    rw [show ((0 / 1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) by simp]
    rw [ev_inf _ _ _ _ _ _ (by simp)]
  | coe z =>
    by_cases h : z = 0
    · subst h
      rw [ev_inf _ _ _ _ _ _ (by simp), mob_infty, if_neg one_ne_zero]
      simp
    · rw [ev 0 1 1 0 s_det z (1 / z) (by simpa using h) (by field_simp; simp)]
      rw [ev 0 1 1 0 s_det (1 / z) z (by simpa using h) (by field_simp; simp)]


lemma forward_fin (σ : Equiv.Perm (OnePoint ℂ)) (hσ : σ ∈ Hs) (y : ℂ) (hy : F4 y)
    (hσy : σ OnePoint.infty = (y : OnePoint ℂ)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧ ∀ x, σ x = g • x := by
  have hy0 := F4_ne y hy
  have hdetD : y * 1 - 0 * 0 ≠ 0 := by simpa using hy0
  set q : Equiv.Perm (OnePoint ℂ) :=
    MulAction.toPerm (mob y 0 0 1 hdetD) * MulAction.toPerm (mob 1 1 1 (-1) t_det) with hqdef
  have hq : q ∈ Hs := Hs.mul_mem (mem_Hs_of_maps _ (diag_maps y hy hdetD))
    (mem_Hs_of_maps _ t_maps)
  have hT : mob 1 1 1 (-1) t_det • (OnePoint.infty : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [mob_infty, if_neg one_ne_zero]
    simp
  have hqinf : q OnePoint.infty = (y : OnePoint ℂ) := by
    show mob y 0 0 1 hdetD • (mob 1 1 1 (-1) t_det • (OnePoint.infty : OnePoint ℂ)) = _
    rw [hT]
    exact ev y 0 0 1 hdetD 1 y (by simp) (by simp)
  have hρ : q⁻¹ * σ ∈ Hs := Hs.mul_mem (Hs.inv_mem hq) hσ
  have hρinf : (q⁻¹ * σ) OnePoint.infty = OnePoint.infty := by
    rw [Equiv.Perm.mul_apply, hσy, ← hqinf]
    exact q.symm_apply_apply _
  obtain ⟨α, hα, hz⟩ := stab_form _ hρ hρinf
  have hα0 := F4_ne α hα
  have hαi := F4_inv α hα
  have hdet : y * -α⁻¹ - y * α⁻¹ * 1 ≠ 0 := by
    have : y * -α⁻¹ - y * α⁻¹ * 1 = -(2 * (y * α⁻¹)) := by ring
    rw [this]
    simp [hy0, hα0]
  have hσx : ∀ x, σ x = q ((q⁻¹ * σ) x) := fun x => (Equiv.apply_symm_apply q (σ x)).symm
  refine ⟨mob y (y * α⁻¹) 1 (-α⁻¹) hdet, ⟨y, (mem_U4_iff _).mpr hy, α⁻¹,
    (mem_U4_iff _).mpr hαi, Or.inr (Or.inr rfl)⟩, fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [hσx, hρinf, hqinf, mob_infty, if_neg one_ne_zero]
    simp
  | coe z =>
    rw [hσx, hz]
    show mob y 0 0 1 hdetD • (mob 1 1 1 (-1) t_det • ((α * z : ℂ) : OnePoint ℂ)) = _
    rw [mob_coe 1 1 1 (-1) t_det, mob_coe y (y * α⁻¹) 1 (-α⁻¹) hdet]
    by_cases hαz : α * z = 1
    · have hz1 : z = α⁻¹ := by
        field_simp
        linear_combination hαz
      rw [if_pos (by rw [hαz]; ring), if_pos (by rw [hz1]; ring), mob_infty, if_pos rfl]
    · have hA : (1 : ℂ) * (α * z) + -1 ≠ 0 := by
        intro h
        apply hαz
        linear_combination h
      have hB : (1 : ℂ) * z + -α⁻¹ ≠ 0 := by
        intro h
        apply hαz
        field_simp at h
        linear_combination h
      rw [if_neg hA, if_neg hB, mob_coe, if_neg (by simp)]
      congr 1
      have hA' : α * z - 1 ≠ 0 := by
        intro h
        apply hA
        linear_combination h
      have hB' : α * z - 1 ≠ 0 := hA'
      field_simp
      ring

lemma forward (σ : Equiv.Perm (OnePoint ℂ)) (hσ : σ ∈ Hs) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧ ∀ x, σ x = g • x := by
  have hy : σ OnePoint.infty ∈ X0 := hσ.2 ▸ Set.mem_image_of_mem σ infty_mem_X
  rcases X_cases _ hy with hy | hy | hy | hy | hy | hy
  · -- ∞ ↦ ∞
    obtain ⟨α, hα, hz⟩ := stab_form σ hσ hy
    have hα0 := F4_ne α hα
    have hdet : α * 1 - 0 * 0 ≠ 0 := by simpa using hα0
    refine ⟨mob α 0 0 1 hdet, ⟨α, (mem_U4_iff α).mpr hα, 1, (mem_U4_iff 1).mpr (Or.inl rfl),
      Or.inl rfl⟩, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty => rw [hy, mob_infty, if_pos rfl]
    | coe z =>
      rw [hz, mob_coe, if_neg (by simp)]
      simp
  · -- ∞ ↦ 0
    set sP : Equiv.Perm (OnePoint ℂ) := MulAction.toPerm (mob 0 1 1 0 s_det) with hsP
    have hsPmem : sP ∈ Hs := mem_Hs_of_maps _ s_maps
    have hρ : sP * σ ∈ Hs := Hs.mul_mem hsPmem hσ
    have hρinf : (sP * σ) OnePoint.infty = OnePoint.infty := by
      rw [Equiv.Perm.mul_apply, hy]
      show mob 0 1 1 0 s_det • ((0 : ℂ) : OnePoint ℂ) = _
      exact ev_inf _ _ _ _ _ _ (by simp)
    obtain ⟨α, hα, hz⟩ := stab_form _ hρ hρinf
    have hα0 := F4_ne α hα
    have hαi := F4_inv α hα
    have hdet : (0 : ℂ) * 0 - α⁻¹ * 1 ≠ 0 := by simpa using hα0
    have hσx : ∀ x, σ x = sP ((sP * σ) x) := fun x => by
      rw [Equiv.Perm.mul_apply, s_invol]
    refine ⟨mob 0 α⁻¹ 1 0 hdet, ⟨α⁻¹, (mem_U4_iff _).mpr hαi, 1, (mem_U4_iff 1).mpr (Or.inl rfl),
      Or.inr (Or.inl rfl)⟩, fun x => ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [hσx, hρinf, mob_infty, if_neg one_ne_zero]
      show mob 0 1 1 0 s_det • (OnePoint.infty : OnePoint ℂ) = _
      rw [mob_infty, if_neg one_ne_zero]
    | coe z =>
      rw [hσx, hz]
      show mob 0 1 1 0 s_det • ((α * z : ℂ) : OnePoint ℂ) = _
      rw [mob_coe, mob_coe]
      by_cases hz0 : z = 0
      · subst hz0
        simp
      · have h1 : (1 : ℂ) * (α * z) + 0 ≠ 0 := by simp [hα0, hz0]
        rw [if_neg h1, if_neg (by simpa using hz0)]
        congr 1
        field_simp
        rw [add_zero, add_zero, mul_div_assoc, div_self hz0, mul_one]
  · exact forward_fin σ hσ 1 (by simp [F4]) hy
  · exact forward_fin σ hσ (-1) (by simp [F4]) hy
  · exact forward_fin σ hσ Complex.I (by simp [F4]) hy
  · exact forward_fin σ hσ (-Complex.I) (by simp [F4]) hy


lemma S_eq : {f ∈ moebius | f '' X0 = X0} =
    (fun σ : Equiv.Perm (OnePoint ℂ) => (σ : OnePoint ℂ → OnePoint ℂ)) '' (Hs : Set (Equiv.Perm (OnePoint ℂ))) := by
  ext f
  constructor
  · rintro ⟨⟨g, rfl⟩, himg⟩
    exact ⟨MulAction.toPerm g, ⟨⟨g, fun _ => rfl⟩, himg⟩, rfl⟩
  · rintro ⟨σ, ⟨⟨g, hg⟩, himg⟩, rfl⟩
    exact ⟨⟨g, funext fun x => (hg x).symm⟩, himg⟩

lemma part1 : {f ∈ moebius | f '' X0 = X0} =
    {f | ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧ f = fun x => g • x} := by
  rw [S_eq]
  ext f
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨g, hg, hσg⟩ := forward σ hσ
    exact ⟨g, hg, funext hσg⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨MulAction.toPerm g, oct_mem g hg, rfl⟩

lemma part2 : {f ∈ moebius | f '' X0 = X0}.ncard = 24 := by
  rw [S_eq, Set.ncard_image_of_injective _ DFunLike.coe_injective, ← Nat.card_coe_set_eq]
  exact card_Hs

lemma part3 (a b c : OnePoint ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y}.ncard = 5 := by
  rw [← Nat.card_coe_set_eq, ← count5 a b c hab hac hbc]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun Y => and_congr ?_ Iff.rfl)
  constructor
  · rintro ⟨f, ⟨g, rfl⟩, hY⟩
    exact ⟨g, hY⟩
  · rintro ⟨g, hY⟩
    exact ⟨_, ⟨g, rfl⟩, hY⟩

end Aux97284

theorem OMA.solution : type_of% @OMA.S_mo_97284.main :=
  ⟨Aux97284.part1, Aux97284.part2, fun a b c hab hac hbc => Aux97284.part3 a b c hab hac hbc⟩
