import OMAStatements.S_mo_347709

open OMA.S_mo_347709
open scoped commutatorElement Pointwise

namespace OMA.P347709

def lift1 {A : Type} [AddCommGroup A] (N : ℕ) (u : A) (hu : ((N : ℕ) : ℤ) • u = 0) :
    ZMod N →+ A :=
  ZMod.lift N ⟨zmultiplesHom A u, by rw [zmultiplesHom_apply]; exact hu⟩

lemma lift1_intCast {A : Type} [AddCommGroup A] (N : ℕ) (u : A) (hu : ((N : ℕ) : ℤ) • u = 0)
    (m : ℤ) : lift1 N u hu (m : ZMod N) = m • u := by
  unfold lift1
  rw [ZMod.lift_coe]
  simp

lemma nec {G : Type} [Group G] (p : ℕ) [hp : Fact p.Prime] (a : G) (n : ℕ) (hn : 0 < n)
    (hord : orderOf a = p ^ n) (hz : a ∈ Subgroup.center G) (H : Subgroup G)
    (hH : Subgroup.IsComplement' H (Subgroup.zpowers a)) :
    ¬ ∃ c ∈ commutator G, ∃ g : G, a ^ (p ^ (n - 1)) = c * g ^ (p ^ n) := by
  rintro ⟨c, hc, g, hg⟩
  have hsur : ∀ x : G, ∃ h ∈ H, ∃ b ∈ Subgroup.zpowers a, h * b = x := by
    intro x
    obtain ⟨⟨⟨h, hh⟩, ⟨b, hb⟩⟩, hx, _⟩ := (Subgroup.isComplement_iff_existsUnique.mp
      (Subgroup.isComplement'_def.mp hH)) x
    exact ⟨h, hh, b, hb, hx⟩
  have hcen : ∀ b ∈ Subgroup.zpowers a, ∀ x : G, x * b = b * x := by
    intro b hb x
    have : b ∈ Subgroup.center G := (Subgroup.zpowers_le.mpr hz) hb
    exact Subgroup.mem_center_iff.mp this x
  have hcomm : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨h1, hh1, b1, hb1, rfl⟩ := hsur x
    obtain ⟨h2, hh2, b2, hb2, rfl⟩ := hsur y
    have c1 : ⁅b1, h2 * b2⁆ = 1 :=
      commutatorElement_eq_one_iff_commute.mpr (hcen b1 hb1 _).symm
    have c2 : ⁅h1, b2⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr (hcen b2 hb2 _)
    have e : ⁅h1 * b1, h2 * b2⁆ = ⁅h1, h2⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, c1, commutatorElement_mul_right_eq_mul_conj, c2]
      group
    rw [e]
    exact H.mul_mem (H.mul_mem (H.mul_mem hh1 hh2) (H.inv_mem hh1)) (H.inv_mem hh2)
  have hpow : ∀ x : G, ∃ h ∈ H, x ^ (p ^ n) = h := by
    intro x
    obtain ⟨h, hh, b, hb, rfl⟩ := hsur x
    refine ⟨h ^ (p ^ n), H.pow_mem hh _, ?_⟩
    have hc' : Commute h b := (hcen b hb h)
    rw [hc'.mul_pow]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have : (a ^ k) ^ (p ^ n) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hord,
        pow_orderOf_eq_one, one_zpow]
    rw [this, mul_one]
  obtain ⟨h, hh, hgh⟩ := hpow g
  have hmem : a ^ (p ^ (n - 1)) ∈ H := by
    rw [hg, hgh]
    exact H.mul_mem (hcomm hc) hh
  have hmem2 : a ^ (p ^ (n - 1)) ∈ Subgroup.zpowers a := Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _
  have hone : a ^ (p ^ (n - 1)) = 1 := by
    have := (Subgroup.disjoint_def.mp hH.disjoint) hmem hmem2
    exact this
  have hlt : p ^ (n - 1) < orderOf a := by
    rw [hord]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  exact pow_ne_one_of_lt_orderOf (pow_ne_zero _ hp.out.ne_zero) hlt hone

abbrev M (G : Type) [Group G] := Additive (Abelianization G)

lemma suf {G : Type} [Group G] (p : ℕ) [hp : Fact p.Prime] (a : G) (n : ℕ) (hn : 0 < n)
    (hord : orderOf a = p ^ n)
    (hno : ¬ ∃ c ∈ commutator G, ∃ g : G, a ^ (p ^ (n - 1)) = c * g ^ (p ^ n)) :
    ∃ H : Subgroup G, Subgroup.IsComplement' H (Subgroup.zpowers a) := by
  classical
  let E : G → M G := fun g => Additive.ofMul (Abelianization.of g)
  have hE_mul : ∀ g h : G, E (g * h) = E g + E h := by
    intro g h
    simp [E]
  have hE_one : E 1 = 0 := by simp [E]
  have hE_pow : ∀ (g : G) (k : ℕ), E (g ^ k) = k • E g := by
    intro g k
    simp [E, ofMul_pow]
  have hE_zpow : ∀ (g : G) (k : ℤ), E (g ^ k) = k • E g := by
    intro g k
    simp [E, ofMul_zpow]
  let S : AddSubgroup (M G) := (nsmulAddMonoidHom (α := M G) (p ^ n)).range
  let φ : M G →+ M G ⧸ S := QuotientAddGroup.mk' S
  let x : M G ⧸ S := φ (E a)
  have h1 : (p ^ n) • x = 0 := by
    have : (p ^ n) • E a = 0 := by
      rw [← hE_pow, ← hord, pow_orderOf_eq_one, hE_one]
    show (p ^ n) • φ (E a) = 0
    rw [← map_nsmul, this, map_zero]
  have h2 : ¬ (p ^ (n - 1)) • x = 0 := by
    intro h0
    have h0' : φ ((p ^ (n - 1)) • E a) = 0 := by rw [map_nsmul]; exact h0
    have hmemS : (p ^ (n - 1)) • E a ∈ S := (QuotientAddGroup.eq_zero_iff _).mp h0'
    obtain ⟨m, hm⟩ := hmemS
    obtain ⟨g, hg⟩ : ∃ g : G, Abelianization.of g = Additive.toMul m :=
      QuotientGroup.mk_surjective (s := commutator G) (Additive.toMul m)
    have hmg : m = E g := by simp [E, hg]
    apply hno
    have hm' : (p ^ n) • E g = (p ^ (n - 1)) • E a := by rw [← hmg]; exact hm
    rw [← hE_pow, ← hE_pow] at hm'
    have hm'' : Abelianization.of (g ^ (p ^ n)) = Abelianization.of (a ^ (p ^ (n - 1))) :=
      Additive.ofMul.injective hm'
    refine ⟨a ^ (p ^ (n - 1)) * (g ^ (p ^ n))⁻¹, ?_, g, by group⟩
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hm'', mul_inv_cancel]
  have h3 : addOrderOf x = p ^ n := by
    have hdvd : addOrderOf x ∣ p ^ n := addOrderOf_dvd_of_nsmul_eq_zero h1
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
    by_contra hne
    have hjn : j < n := by
      rcases lt_or_eq_of_le hj with h | h
      · exact h
      · exact absurd (by rw [hj', h]) hne
    apply h2
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hj']
    exact pow_dvd_pow p (by omega)
  let C := AddCircle (1 : ℚ)
  have hq : ((p ^ n : ℕ) : ℤ) • ((1 / (p ^ n : ℚ) : ℚ) : C) = 0 := by
    rw [← AddCircle.coe_zsmul]
    have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have : ((p ^ n : ℕ) : ℤ) • (1 / (p ^ n : ℚ)) = 1 := by
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    rw [this]
    exact AddCircle.coe_period (1 : ℚ)
  have h1' : ((p ^ n : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact h1
  let f : ZMod (p ^ n) →+ M G ⧸ S := lift1 (p ^ n) x h1'
  let g : ZMod (p ^ n) →+ C := lift1 (p ^ n) ((1 / (p ^ n : ℚ) : ℚ) : C) hq
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    have hk' : m • x = 0 := by rwa [show f (m : ZMod (p ^ n)) = m • x from lift1_intCast _ _ _ m] at hk
    have := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk'
    rw [h3] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m (p ^ n)).mpr this
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible C).extension_property_addMonoidHom f hf g
  let χ : M G →+ C := h.comp φ
  have hf1 : f 1 = x := by
    have := lift1_intCast (p ^ n) x h1' 1
    rw [Int.cast_one, one_zsmul] at this
    exact this
  have hg1 : g 1 = ((1 / (p ^ n : ℚ) : ℚ) : C) := by
    have := lift1_intCast (p ^ n) ((1 / (p ^ n : ℚ) : ℚ) : C) hq 1
    rw [Int.cast_one, one_zsmul] at this
    exact this
  have hχa : χ (E a) = ((1 / (p ^ n : ℚ) : ℚ) : C) := by
    have := congrArg (fun k => k 1) hh
    simp only [AddMonoidHom.comp_apply] at this
    rw [hf1, hg1] at this
    exact this
  have hχtor : ∀ m : M G, (p ^ n) • χ m = 0 := by
    intro m
    have : φ ((p ^ n) • m) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨m, rfl⟩
    show (p ^ n) • h (φ m) = 0
    rw [← map_nsmul, ← map_nsmul, this, map_zero]
  let ρ : G →* Multiplicative C :=
    { toFun := fun y => Multiplicative.ofAdd (χ (E y))
      map_one' := by simp [hE_one]
      map_mul' := by
        intro y z
        simp [hE_mul] }
  have hρ : ∀ y : G, y ∈ ρ.ker ↔ χ (E y) = 0 := by
    intro y
    rw [MonoidHom.mem_ker]
    exact Iff.rfl
  have hdisj : Disjoint ρ.ker (Subgroup.zpowers a) := by
    rw [Subgroup.disjoint_def]
    intro y hy hy'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy'
    rw [hρ, hE_zpow, map_zsmul, hχa, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hy
    obtain ⟨z, hz⟩ := hy
    have hz' : (z : ℚ) = j * (1 / (p ^ n : ℚ)) := by simpa using hz
    have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have hz'' : (j : ℚ) = z * (p ^ n : ℚ) := by
      rw [hz']
      field_simp
    have hz3 : j = z * ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hz''
    have hdvd : (orderOf a : ℤ) ∣ j := by
      rw [hord]
      exact ⟨z, by rw [hz3]; ring⟩
    exact orderOf_dvd_iff_zpow_eq_one.mp hdvd
  have hmul : (ρ.ker : Set G) * (Subgroup.zpowers a : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨q, hq'⟩ := QuotientAddGroup.mk_surjective (χ (E y))
    have htor := hχtor (E y)
    rw [← hq'] at htor
    have : (((p ^ n) • q : ℚ) : C) = 0 := by
      rw [AddCircle.coe_nsmul]
      exact htor
    rw [AddCircle.coe_eq_zero_iff] at this
    obtain ⟨z, hz⟩ := this
    have hz' : (z : ℚ) = (p ^ n : ℚ) * q := by simpa using hz
    have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have hq2 : q = z * (1 / (p ^ n : ℚ)) := by
      rw [hz']
      field_simp
    have hy1 : χ (E y) = χ (E (a ^ z)) := by
      rw [hE_zpow, map_zsmul, hχa, ← hq', hq2, ← AddCircle.coe_zsmul]
      simp
    have hy2 : y * (a ^ z)⁻¹ ∈ ρ.ker := by
      rw [hρ]
      have h3 : χ (E y) = χ (E (y * (a ^ z)⁻¹)) + χ (E (a ^ z)) := by
        rw [← map_add, ← hE_mul]
        congr 2
        group
      have h4 : χ (E (y * (a ^ z)⁻¹)) + χ (E (a ^ z)) = χ (E (a ^ z)) := by
        rw [← h3, hy1]
      exact add_eq_right.mp h4
    exact Set.mem_mul.mpr ⟨y * (a ^ z)⁻¹, hy2, a ^ z,
      Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) _, by group⟩
  exact ⟨ρ.ker, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj hmul⟩

end OMA.P347709

theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  intro G _ _ p _ _ a n hn hord hz
  constructor
  · rintro ⟨H, hH⟩
    exact OMA.P347709.nec p a n hn hord hz H hH
  · intro h
    exact OMA.P347709.suf p a n hn hord h
