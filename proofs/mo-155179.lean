import OMAStatements.S_mo_155179

open OMA.S_mo_155179

namespace OMA.P155179

lemma nec {A : Type} [AddCommGroup A] (x : A) (m : A → A → A)
    (hr : ∀ a b c, m (a + b) c = m a c + m b c) (hx : ∀ a, m x a = a) (a : A) :
    addOrderOf x • a = 0 := by
  let L : A →+ A := AddMonoidHom.mk' (fun u => m u a) (fun u v => hr u v a)
  have h1 : L (addOrderOf x • x) = addOrderOf x • L x := map_nsmul L _ _
  have h2 : L x = a := hx a
  rw [addOrderOf_nsmul_eq_zero, map_zero, h2] at h1
  exact h1.symm

lemma circ_cong (n : ℕ) (hn : 0 < n) (k l : ℤ)
    (h : (((k : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) = (((l : ℝ) / n : ℝ) : AddCircle (1 : ℝ))) :
    (n : ℤ) ∣ k - l := by
  have h0 : ((((k : ℝ) / n - (l : ℝ) / n : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨j, hj⟩ := h0
  refine ⟨j, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h3 : ((k - l : ℤ) : ℝ) = ((n * j : ℤ) : ℝ) := by
    push_cast
    rw [zsmul_eq_mul, mul_one] at hj
    field_simp at hj
    linarith
  exact_mod_cast h3

lemma exists_theta {A : Type} [AddCommGroup A] (x : A) (n : ℕ) (hn : 0 < n)
    (hxn : addOrderOf x = n) (hA : ∀ a : A, n • a = 0) :
    ∃ θ : A →+ ZMod n, θ x = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hx0 : n • x = 0 := hA x
  let f : ZMod n →+ A := ZMod.lift n ⟨zmultiplesHom A x, by simpa using hx0⟩
  have hf : ∀ k : ℤ, f (k : ZMod n) = k • x := fun k => by
    simp [f, ZMod.lift_coe]
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have h1 : f ((k.val : ℤ) : ZMod n) = (k.val : ℤ) • x := hf _
    have h2 : ((k.val : ℤ) : ZMod n) = k := by simp
    rw [h2, hk] at h1
    have h1' : k.val • x = 0 := by rw [← natCast_zsmul]; exact h1.symm
    have h3 : addOrderOf x ∣ @ZMod.val n k := addOrderOf_dvd_of_nsmul_eq_zero h1'
    rw [hxn] at h3
    have h4 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt h3 (ZMod.val_lt k)
    exact (ZMod.val_eq_zero k).mp h4
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible (AddCircle (1 : ℝ))) f finj (ZMod.toAddCircle (N := n))
  have hx1 : h x = ((((1 : ℤ) : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
    have h5 := congrArg (fun g => g ((1 : ℤ) : ZMod n)) hh
    simp only [AddMonoidHom.comp_apply] at h5
    rw [hf, one_zsmul, ZMod.toAddCircle_intCast] at h5
    exact h5
  have hex : ∀ a, ∃ k : ℤ, h a = (((k : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
    intro a
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h a)
    have h6 : (((n • t : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_nsmul]
      have : (t : AddCircle (1 : ℝ)) = h a := ht
      rw [this, ← map_nsmul, hA, map_zero]
    rw [AddCircle.coe_eq_zero_iff] at h6
    obtain ⟨j, hj⟩ := h6
    refine ⟨j, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have : t = (j : ℝ) / n := by
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hj
      field_simp
      linarith
    rw [← this]
    exact ht.symm
  choose r hr using hex
  refine ⟨AddMonoidHom.mk' (fun a => (r a : ZMod n)) ?_, ?_⟩
  · intro a b
    have key : (((r a + r b : ℤ) : ℝ) / n : ℝ) = (r a : ℝ) / n + (r b : ℝ) / n := by
      push_cast; ring
    have h' : ((((r (a + b) : ℤ) : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) =
        ((((r a + r b : ℤ) : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← hr (a + b), key, AddCircle.coe_add, ← hr a, ← hr b, map_add]
    have h6 := circ_cong n hn _ _ h'
    have h7 := (ZMod.intCast_eq_intCast_iff_dvd_sub (r a + r b) (r (a + b)) n).mpr h6
    push_cast at h7
    exact h7.symm
  · have h' : ((((r x : ℤ) : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) =
        (((((1 : ℤ) : ℝ) / n : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [← hr x, hx1]
    have h6 := circ_cong n hn _ _ h'
    have h7 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (r x) n).mpr h6
    simpa using h7.symm

end OMA.P155179

open OMA.P155179 in
theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ x hx
  constructor
  · rintro ⟨m, _, _, hr, hxl, _⟩
    have h1 : ∀ a : A, addOrderOf x • a = 0 := nec x m hr hxl
    exact Nat.dvd_antisymm (AddMonoid.addOrder_dvd_exponent x)
      (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h1)
  · intro h
    have h1 : ∀ a : A, addOrderOf x • a = 0 := by
      intro a
      rw [h]
      exact AddMonoid.exponent_nsmul_eq_zero a
    obtain ⟨θ, hθx⟩ := exists_theta x (addOrderOf x) hx rfl h1
    have : NeZero (addOrderOf x) := ⟨hx.ne'⟩
    let : Module (ZMod (addOrderOf x)) A := AddCommGroup.zmodModule h1
    have hθs : ∀ (c : ZMod (addOrderOf x)) (b : A), θ (c • b) = c * θ b := by
      intro c b
      have : c • b = c.val • b := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod (addOrderOf x)), ZMod.natCast_zmod_val]
      rw [this, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    refine ⟨fun a b => θ a • b + θ b • a - (θ a * θ b) • x, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      simp only [map_sub, map_add, hθs, hθx]
      module
    · intro a b c
      simp only [map_add]
      module
    · intro a b c
      simp only [map_add]
      module
    · intro a
      simp only [hθx]
      module
    · intro a
      simp only [hθx]
      module
