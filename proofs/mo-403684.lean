import OMAStatements.S_mo_403684

open Polynomial

namespace Kn

section Abstract

variable {A : Type} [CommRing A]

noncomputable def F (g : A) : A[X][X] := C (X : A[X]) * X + C (C g)

def Rq (g : A) : Type := A[X][X] ⧸ Ideal.span {F g}

noncomputable instance (g : A) : CommRing (Rq g) := Ideal.Quotient.commRing _

noncomputable instance (g : A) [IsNoetherianRing A] : IsNoetherianRing (Rq g) :=
  inferInstanceAs (IsNoetherianRing (A[X][X] ⧸ Ideal.span {F g}))

noncomputable abbrev Q (g : A) : A[X][X] →+* Rq g := Ideal.Quotient.mk _

noncomputable def ev : A[X][X] →+* A[X] := Polynomial.mapRingHom (Polynomial.evalRingHom 0)

theorem ev_F (g : A) : ev (F g) = C g := by
  simp [ev, F]

theorem ev_CX : ev (C (X : A[X])) = 0 := by
  simp [ev]

theorem lift_dvd (p : A[X][X]) :
    C (X : A[X]) ∣ p - Polynomial.mapRingHom (Polynomial.C : A →+* A[X]) (ev p) := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have := Polynomial.X_dvd_sub_C (p := p.coeff i)
  simpa [ev, Polynomial.coeff_zero_eq_eval_zero] using this

theorem nzd [IsDomain A] (g : A) (hg : g ≠ 0) (h : A[X][X])
    (hh : C (X : A[X]) * h ∈ Ideal.span {F g}) :
    h ∈ Ideal.span {F g} := by
  rw [Ideal.mem_span_singleton] at hh ⊢
  obtain ⟨q, hq⟩ := hh
  have h1 : ev (C (X : A[X])) * ev h = ev (F g) * ev q := by
    rw [← map_mul, ← map_mul, hq]
  rw [ev_CX, ev_F, zero_mul] at h1
  have hCg : (C g : A[X]) ≠ 0 := by simpa using hg
  have h2 : ev q = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hCg
    · exact h
  have h3 : C (X : A[X]) ∣ q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have := congrArg (fun p => p.coeff i) h2
    simpa [ev] using this
  obtain ⟨q', rfl⟩ := h3
  have hX : (C (X : A[X]) : A[X][X]) ≠ 0 := by simp
  refine ⟨q', ?_⟩
  apply mul_left_cancel₀ hX
  rw [hq]; ring

theorem Q_surj (g : A) : Function.Surjective (Q g) := Ideal.Quotient.mk_surjective

theorem Q_F (g : A) : Q g (F g) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem Q_CX_X (g : A) : Q g (C (X : A[X]) * X) = - Q g (C (C g)) := by
  have this : Q g (C (X : A[X]) * X + C (C g)) = 0 := Q_F g
  rw [map_add] at this
  exact eq_neg_of_add_eq_zero_left this

theorem pdiv (g : A) (r : A[X][X]) : ∃ (m : ℕ) (t : A[X]),
    (Q g (C (X : A[X])))^m * Q g r = Q g (C t) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m1, t1, h1⟩ := hp
    obtain ⟨m2, t2, h2⟩ := hq
    refine ⟨m1 + m2, X ^ m2 * t1 + X ^ m1 * t2, ?_⟩
    have e1 : (Q g (C (X : A[X])))^m2 = Q g (C (X ^ m2)) := by simp
    have e2 : (Q g (C (X : A[X])))^m1 = Q g (C (X ^ m1)) := by simp
    have k1 : (Q g (C (X : A[X])))^(m1 + m2) * Q g p
        = (Q g (C (X : A[X])))^m2 * ((Q g (C (X : A[X])))^m1 * Q g p) := by ring
    have k2 : (Q g (C (X : A[X])))^(m1 + m2) * Q g q
        = (Q g (C (X : A[X])))^m1 * ((Q g (C (X : A[X])))^m2 * Q g q) := by ring
    rw [map_add, mul_add, k1, k2, h1, h2, e1, e2]
    simp only [map_add, map_mul]
  | monomial n c =>
    refine ⟨n, c * (-(C g)) ^ n, ?_⟩
    have h := Q_CX_X g
    have : (monomial n c : A[X][X]) = C c * X ^ n := by rw [← C_mul_X_pow_eq_monomial]
    rw [this, map_mul, map_pow, map_mul, map_pow, map_neg, map_mul, map_pow, map_neg]
    calc _ = Q g (C c) * (Q g (C (X : A[X])) * Q g X) ^ n := by ring
      _ = _ := by
        rw [← map_mul, h]

theorem Q_mem (g : A) (a : A[X][X]) : Q g a = 0 ↔ a ∈ Ideal.span {F g} :=
  Ideal.Quotient.eq_zero_iff_mem

theorem not_unit [IsDomain A] (g : A) (hg : Prime g) : ¬ IsUnit (Q g (C (X : A[X]))) := by
  rintro ⟨u, hu⟩
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (Rq g)ˣ) : Rq g)
  have h1 : Q g (C (X : A[X]) * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, show Q g v = ((u⁻¹ : (Rq g)ˣ) : Rq g) from hv, ← hu,
      Units.mul_inv, sub_self]
  rw [Q_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨d, hd⟩ := h1
  have h2 := congrArg ev hd
  simp only [map_sub, map_mul, ev_CX, ev_F, map_one, zero_mul, zero_sub] at h2
  have h3 : IsUnit (C g : A[X]) := isUnit_iff_exists_inv.mpr ⟨-ev d, by
    rw [mul_neg, ← h2]; ring⟩
  exact hg.not_isUnit (Polynomial.isUnit_C.mp h3)

theorem dvd_x [IsDomain A] (g : A) (a : A[X][X]) (h : (C g : A[X]) ∣ ev a) :
    Q g (C (X : A[X])) ∣ Q g a := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a', ha'⟩ := lift_dvd a
  have hL : Polynomial.mapRingHom (Polynomial.C : A →+* A[X]) (ev a) =
      C (C g) * Polynomial.mapRingHom (Polynomial.C : A →+* A[X]) e := by
    rw [he, map_mul]; simp
  have h1 : a = C (C g) * Polynomial.mapRingHom (Polynomial.C : A →+* A[X]) e + C (X : A[X]) * a' := by
    rw [← hL, ← ha']; ring
  have h2 : Q g (C (C g)) = - (Q g (C (X : A[X])) * Q g X) := by
    rw [← map_mul, Q_CX_X, neg_neg]
  refine ⟨Q g a' - Q g X * Q g (Polynomial.mapRingHom (Polynomial.C : A →+* A[X]) e), ?_⟩
  conv_lhs => rw [h1]
  rw [map_add, map_mul, map_mul, h2]
  ring

theorem prime_x [IsDomain A] (g : A) (hg : Prime g) : Prime (Q g (C (X : A[X]))) := by
  have hCg : Prime (C g : A[X]) := Polynomial.prime_C_iff.mpr hg
  refine ⟨?_, not_unit g hg, ?_⟩
  · intro h0
    have h1 := nzd g hg.ne_zero 1 (by rw [mul_one]; exact (Q_mem g _).mp h0)
    have h2 : Q g 1 = 0 := (Q_mem g 1).mpr h1
    rw [map_one] at h2
    have : Subsingleton (Rq g) := subsingleton_of_zero_eq_one h2.symm
    exact not_unit g hg (isUnit_of_subsingleton _)
  · intro a b hab
    obtain ⟨a, rfl⟩ := Q_surj g a
    obtain ⟨b, rfl⟩ := Q_surj g b
    obtain ⟨c, hc⟩ := hab
    obtain ⟨c, rfl⟩ := Q_surj g c
    have h1 : Q g (a * b - C (X : A[X]) * c) = 0 := by
      rw [map_sub, map_mul, map_mul, hc, sub_self]
    rw [Q_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨d, hd⟩ := h1
    have h2 := congrArg ev hd
    rw [map_sub, map_mul, map_mul, map_mul, ev_CX, ev_F, zero_mul, sub_zero] at h2
    rcases hCg.dvd_or_dvd ⟨ev d, h2⟩ with h | h
    · exact Or.inl (dvd_x g a h)
    · exact Or.inr (dvd_x g b h)

theorem Q_x_mul_eq_zero [IsDomain A] (g : A) (hg : g ≠ 0) (a : Rq g)
    (h : Q g (C (X : A[X])) * a = 0) : a = 0 := by
  obtain ⟨a, rfl⟩ := Q_surj g a
  rw [← map_mul, Q_mem] at h
  exact (Q_mem g a).mpr (nzd g hg a h)

noncomputable def psi (S : Type) [CommRing S] [Algebra A[X] S]
    [IsLocalization.Away (X : A[X]) S] (g : A) : A[X][X] →+* S :=
  Polynomial.eval₂RingHom
    (algebraMap A[X] (S))
    (-(algebraMap A[X] (S) (C g)) *
      IsLocalization.Away.invSelf (X : A[X]))

theorem psi_F (S : Type) [CommRing S] [Algebra A[X] S]
    [IsLocalization.Away (X : A[X]) S] (g : A) : psi S g (F g) = 0 := by
  simp only [psi, F, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
  linear_combination (-(algebraMap A[X] (S) (C g))) *
    IsLocalization.Away.mul_invSelf (S := S) (X : A[X])

noncomputable def phi (S : Type) [CommRing S] [Algebra A[X] S]
    [IsLocalization.Away (X : A[X]) S] (g : A) : Rq g →+* S :=
  Ideal.Quotient.lift _ (psi S g) (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨d, rfl⟩ := ha
    rw [map_mul, psi_F, zero_mul])

theorem phi_C (S : Type) [CommRing S] [Algebra A[X] S]
    [IsLocalization.Away (X : A[X]) S] (g : A) (t : A[X]) :
    phi S g (Q g (C t)) = algebraMap A[X] (S) t := by
  exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp [psi])

theorem Q_xpow_mul_eq_zero [IsDomain A] (g : A) (hg : g ≠ 0) (m : ℕ) (a : Rq g)
    (h : (Q g (C (X : A[X])))^m * a = 0) : a = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply Q_x_mul_eq_zero g hg
    rw [← mul_assoc, ← pow_succ']
    exact h

theorem rq_main [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A] (g : A)
    (hg : Prime g) : IsDomain (Rq g) ∧ UniqueFactorizationMonoid (Rq g) := by
  let S := Localization.Away (X : A[X])
  have hle : Submonoid.powers (X : A[X]) ≤ nonZeroDivisors A[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero
  have hinj : Function.Injective (algebraMap A[X] S) :=
    IsLocalization.injective S hle
  have hTdom : IsDomain S :=
    IsLocalization.isDomain_localization hle
  have hex : ∀ a b : Rq g, phi S g a = phi S g b →
      ∃ m : ℕ, (Q g (C (X : A[X])))^m * a = (Q g (C (X : A[X])))^m * b := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Q_surj g a
    obtain ⟨b, rfl⟩ := Q_surj g b
    obtain ⟨m, t, h⟩ := pdiv g (a - b)
    refine ⟨m, ?_⟩
    have h2 : algebraMap A[X] S t = 0 := by
      rw [← phi_C, ← h, map_mul, map_sub, map_sub, hab, sub_self, mul_zero]
    have h3 : t = 0 := hinj (by rw [h2, map_zero])
    rw [h3, map_zero, map_zero, map_sub] at h
    rw [mul_sub] at h
    exact sub_eq_zero.mp h
  let _ : Algebra (Rq g) S := (phi S g).toAlgebra
  have hloc : IsLocalization.Away (Q g (C (X : A[X]))) S := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨y, n, rfl⟩
      change IsUnit (phi S g ((Q g (C (X : A[X])))^n))
      rw [map_pow, phi_C]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) (X : A[X])).pow n
    · intro s
      obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (X : A[X])) s
      refine ⟨(Q g (C t), ⟨Q g (C (X ^ n)), ⟨n, by simp⟩⟩), ?_⟩
      change s * phi S g (Q g (C (X ^ n))) = phi S g (Q g (C t))
      rw [phi_C, phi_C]
      simpa using h
    · intro a b hab
      obtain ⟨m, hm⟩ := hex a b hab
      exact ⟨⟨_, m, rfl⟩, hm⟩
  have hdom : IsDomain (Rq g) := by
    have : Nontrivial (Rq g) := ⟨⟨0, 1, fun h => ?_⟩⟩
    · have : NoZeroDivisors (Rq g) := ⟨fun {a b} hab => by
        have h0 : phi S g a * phi S g b = 0 := by rw [← map_mul, hab, map_zero]
        have key : ∀ c : Rq g, phi S g c = 0 → c = 0 := by
          intro c hc
          obtain ⟨m, hm⟩ := hex c 0 (by rw [hc, map_zero])
          rw [mul_zero] at hm
          exact Q_xpow_mul_eq_zero g hg.ne_zero m c hm
        rcases mul_eq_zero.mp h0 with h | h
        · exact Or.inl (key a h)
        · exact Or.inr (key b h)⟩
      exact IsDomain.mk
    · have : Subsingleton (Rq g) := subsingleton_of_zero_eq_one h
      exact not_unit g hg (isUnit_of_subsingleton _)
  have := hdom
  exact ⟨hdom, (UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime (prime_x g hg) S).mpr
    (UniqueFactorizationMonoid.of_isLocalization (S := Submonoid.powers (X : A[X])) S)⟩

end Abstract

section Quad

theorem quad_irreducible {D : Type} [CommRing D] [IsDomain D] (a h : D) (ha : IsUnit a)
    (hh : ∀ r : D, h ≠ -(a * r ^ 2)) : Irreducible (C a * X ^ 2 + C h : D[X]) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hdeg : (C a * X ^ 2 + C h : D[X]).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow 2 a ha0]
  have hP0 : (C a * X ^ 2 + C h : D[X]) ≠ 0 := fun h0 => by rw [h0] at hdeg; simp at hdeg
  have hc2 : (C a * X ^ 2 + C h : D[X]).coeff 2 = a := by
    simp [coeff_X_pow]
  refine ⟨fun hu => ?_, fun u v huv => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hu0 : u ≠ 0 := by
      rintro rfl
      exact hP0 (by rw [huv]; simp)
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hP0 (by rw [huv]; simp)
    have hd : u.natDegree + v.natDegree = 2 := by
      rw [← natDegree_mul hu0 hv0, ← huv, hdeg]
    rcases (by omega : (u.natDegree = 0 ∧ v.natDegree = 2) ∨
        (u.natDegree = 1 ∧ v.natDegree = 1) ∨ (u.natDegree = 2 ∧ v.natDegree = 0)) with
      ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
    · left
      rw [eq_C_of_natDegree_eq_zero h1] at huv ⊢
      have := congrArg (fun p => p.coeff 2) huv
      simp only [hc2, coeff_C_mul] at this
      rw [Polynomial.isUnit_C]
      exact isUnit_of_mul_isUnit_left (this ▸ ha)
    · exfalso
      have hu' := eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
      have hv' := eq_X_add_C_of_natDegree_le_one (le_of_eq h2)
      set u1 := u.coeff 1
      set u0 := u.coeff 0
      set v1 := v.coeff 1
      set v0 := v.coeff 0
      have hexp : (C a * X ^ 2 + C h : D[X]) =
          C (u1 * v1) * X ^ 2 + C (u1 * v0 + u0 * v1) * X + C (u0 * v0) := by
        rw [huv, hu', hv']
        simp only [map_mul, map_add]
        ring
      have e2 : u1 * v1 = a := by
        have := congrArg (fun p => p.coeff 2) hexp
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simpa using this.symm
      have e1 : u1 * v0 + u0 * v1 = 0 := by
        have := congrArg (fun p => p.coeff 1) hexp
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simpa using this.symm
      have e0 : u0 * v0 = h := by
        have := congrArg (fun p => p.coeff 0) hexp
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
        simpa using this.symm
      have hv1 : IsUnit v1 := isUnit_of_mul_isUnit_right (e2 ▸ ha)
      obtain ⟨w, hw⟩ := hv1
      refine hh (v0 * (↑w⁻¹ : D)) ?_
      have hw' : v1 * (↑w⁻¹ : D) = 1 := by rw [← hw]; exact Units.mul_inv w
      linear_combination (-1 : D) * e0 - (v0 ^ 2 * (↑w⁻¹ : D) ^ 2) * e2 +
        (v0 * (↑w⁻¹ : D)) * e1 + (-(u0 * v0) + u1 * v0 ^ 2 * (↑w⁻¹ : D)) * hw'
    · right
      rw [eq_C_of_natDegree_eq_zero h2] at huv ⊢
      have := congrArg (fun p => p.coeff 2) huv
      simp only [hc2, coeff_mul_C] at this
      rw [Polynomial.isUnit_C]
      exact isUnit_of_mul_isUnit_right (this ▸ ha)

theorem nonsq {D : Type} [CommRing D] [IsDomain D] (h2 : (2 : D) ≠ 0) (c a1 h' : D) (hc : c ≠ 0)
    (ha1 : a1 ≠ 0) (hh' : h' ≠ 0) (r : D[X]) :
    (C a1 * X ^ 2 + C h' : D[X]) ≠ -(C c * r ^ 2) := by
  intro heq
  have hdeg : (C a1 * X ^ 2 + C h' : D[X]).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow 2 a1 ha1]
  have hr : r.natDegree = 1 := by
    have := congrArg natDegree heq
    rw [hdeg, natDegree_neg, natDegree_C_mul hc, natDegree_pow] at this
    omega
  have hr' := eq_X_add_C_of_natDegree_le_one (le_of_eq hr)
  set r1 := r.coeff 1
  set r0 := r.coeff 0
  have hexp : (-(C c * r ^ 2) : D[X]) =
      C (-(c * r1 ^ 2)) * X ^ 2 + C (-(c * (2 * r0 * r1))) * X + C (-(c * r0 ^ 2)) := by
    rw [hr']
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  rw [hexp] at heq
  have e2 : a1 = -(c * r1 ^ 2) := by
    have := congrArg (fun p => p.coeff 2) heq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_C_mul] at this
    simpa using this
  have e1 : 0 = -(c * (2 * r0 * r1)) := by
    have := congrArg (fun p => p.coeff 1) heq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_C_mul] at this
    simpa using this
  have e0 : h' = -(c * r0 ^ 2) := by
    have := congrArg (fun p => p.coeff 0) heq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_C_mul] at this
    simpa using this
  have hr1 : r1 ≠ 0 := by
    rintro h0
    apply ha1
    rw [e2, h0]; ring
  have hr0 : r0 = 0 := by
    have : c * (2 * r0 * r1) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h2
        · exact h
      · exact absurd h hr1
  apply hh'
  rw [e0, hr0]; ring

end Quad

section GIrr

variable {k : Type} [Field k]

noncomputable def gq (n : ℕ) (a : Fin n → k) : MvPolynomial (Fin n) k :=
  ∑ j, MvPolynomial.C (a j) * MvPolynomial.X j ^ 2

theorem fse_C (n : ℕ) (c : k) :
    MvPolynomial.finSuccEquiv k n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [MvPolynomial.finSuccEquiv_apply]

theorem fse_gq (n : ℕ) (a : Fin (n + 1) → k) :
    MvPolynomial.finSuccEquiv k n (gq (n + 1) a) =
      Polynomial.C (MvPolynomial.C (a 0)) * Polynomial.X ^ 2 +
        Polynomial.C (gq n (fun j => a j.succ)) := by
  unfold gq
  rw [Fin.sum_univ_succ]
  simp [map_sum, fse_C, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

theorem gq_ne_zero (n : ℕ) (a : Fin (n + 1) → k) (ha : ∀ j, a j ≠ 0) : gq (n + 1) a ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (Pi.single (0 : Fin (n + 1)) (1 : k))) h
  simp [gq, map_sum, Pi.single_apply] at this
  exact ha 0 this

theorem two_ne (h2 : (2 : k) ≠ 0) (σ : Type) : (2 : MvPolynomial σ k) ≠ 0 := by
  intro h
  apply h2
  have h' : (MvPolynomial.C (2 : k) : MvPolynomial σ k) = 0 := by
    rw [show (MvPolynomial.C (2 : k) : MvPolynomial σ k) = 2 from map_ofNat _ 2]
    exact h
  exact (MvPolynomial.C_injective σ k) (by rw [h', map_zero])

theorem gq_irreducible (h2 : (2 : k) ≠ 0) (n : ℕ) (a : Fin (n + 3) → k) (ha : ∀ j, a j ≠ 0) :
    Irreducible (gq (n + 3) a) := by
  refine (MulEquiv.irreducible_iff
    (MvPolynomial.finSuccEquiv k (n + 2)).toRingEquiv.toMulEquiv).mp ?_
  show Irreducible (MvPolynomial.finSuccEquiv k (n + 2) (gq (n + 3) a))
  rw [fse_gq]
  apply quad_irreducible
  · exact (isUnit_iff_ne_zero.mpr (ha 0)).map MvPolynomial.C
  · intro r hr
    have h3 := congrArg (MvPolynomial.finSuccEquiv k (n + 1)) hr
    rw [fse_gq, map_neg, map_mul, map_pow, fse_C] at h3
    refine nonsq (two_ne h2 (Fin (n + 1))) (MvPolynomial.C (a 0))
      (MvPolynomial.C (a (Fin.succ 0))) (gq (n + 1) (fun j => a j.succ.succ)) ?_ ?_ ?_
      (MvPolynomial.finSuccEquiv k (n + 1) r) h3
    · exact fun h => ha 0 ((MvPolynomial.C_injective (Fin (n + 1)) k) (by rw [h, map_zero]))
    · exact fun h => ha _ ((MvPolynomial.C_injective (Fin (n + 1)) k) (by rw [h, map_zero]))
    · exact gq_ne_zero n _ (fun j => ha _)

end GIrr

end Kn

namespace Kn

section Final

variable {k : Type} [Field k]

theorem fse_X1 (N : ℕ) :
    MvPolynomial.finSuccEquiv k (N + 1) (MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X 0) := by
  rw [← Fin.succ_zero_eq_one, MvPolynomial.finSuccEquiv_X_succ]

noncomputable def EE (N : ℕ) :
    MvPolynomial (Fin (N + 2)) k ≃+* (MvPolynomial (Fin N) k)[X][X] :=
  (MvPolynomial.finSuccEquiv k (N + 1)).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.finSuccEquiv k N).toRingEquiv)

theorem EE_apply (N : ℕ) (p : MvPolynomial (Fin (N + 2)) k) :
    EE N p = Polynomial.map (MvPolynomial.finSuccEquiv k N : _ →+* _)
      (MvPolynomial.finSuccEquiv k (N + 1) p) := rfl

theorem EE_X0 (N : ℕ) : EE N (MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) k) = Polynomial.X := by
  rw [EE_apply, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

theorem EE_X1 (N : ℕ) :
    EE N (MvPolynomial.X 1 : MvPolynomial (Fin (N + 2)) k) =
      Polynomial.C (Polynomial.X : (MvPolynomial (Fin N) k)[X]) := by
  rw [EE_apply, fse_X1, Polynomial.map_C]
  simp [MvPolynomial.finSuccEquiv_X_zero]

theorem EE_Xs (N : ℕ) (j : Fin N) :
    EE N (MvPolynomial.X j.succ.succ : MvPolynomial (Fin (N + 2)) k) =
      Polynomial.C (Polynomial.C (MvPolynomial.X j)) := by
  rw [EE_apply, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.finSuccEquiv_X_succ]

theorem EE_C (N : ℕ) (c : k) :
    EE N (MvPolynomial.C c : MvPolynomial (Fin (N + 2)) k) =
      Polynomial.C (Polynomial.C (MvPolynomial.C c)) := by
  rw [EE_apply, fse_C, Polynomial.map_C]
  simp [fse_C]

theorem EE_f (N : ℕ) (a : Fin N → k) :
    EE N (MvPolynomial.X 0 * MvPolynomial.X 1 +
      ∑ j : Fin N, MvPolynomial.C (a j) * MvPolynomial.X j.succ.succ ^ 2) =
      F (gq N a) := by
  rw [map_add, map_mul, EE_X0, EE_X1, map_sum, F, gq, map_sum, map_sum, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow, EE_C, EE_Xs, map_mul, map_pow, map_mul, map_pow]

end Final

end Kn

theorem OMA.solution : type_of% @OMA.S_mo_403684.main := by
  intro k _ h2 m hm a ha
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hg : Prime (Kn.gq (n + 3) a) := (Kn.gq_irreducible h2 n a ha).prime
  obtain ⟨hd, hu⟩ := Kn.rq_main (Kn.gq (n + 3) a) hg
  let e : MvPolynomial (Fin (n + 3 + 2)) k ⧸ Ideal.span
      {(MvPolynomial.X 0 * MvPolynomial.X 1 +
        ∑ j : Fin (n + 3), MvPolynomial.C (a j) * MvPolynomial.X j.succ.succ ^ 2 :
        MvPolynomial (Fin (n + 3 + 2)) k)} ≃+* Kn.Rq (Kn.gq (n + 3) a) :=
    Ideal.quotientEquiv _ _ (Kn.EE (n + 3)) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x => Ideal.span {x}) (Kn.EE_f (n + 3) a).symm)
  have := hd
  exact ⟨MulEquiv.isDomain (Kn.Rq (Kn.gq (n + 3) a)) e.toMulEquiv, MulEquiv.uniqueFactorizationMonoid e.symm.toMulEquiv hu⟩
