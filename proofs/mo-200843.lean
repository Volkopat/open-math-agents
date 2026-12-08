import OMAStatements.S_mo_200843

open OMA.S_mo_200843

namespace OMA.S_mo_200843

theorem mem_Ahat_iff (k : Type) [Field k] (a : ∀ p : ℕ × ℕ, MvPolynomial ℕ k ⧸ Iid k p) :
    a ∈ Ahat k ↔ ∀ p q : ℕ × ℕ, ∀ h : p ≤ q, trans k p q h (a q) = a p := by
  unfold Ahat
  rw [Subring.mem_iInf]
  constructor
  · intro H p q h
    exact H ⟨((p, q)), h⟩
  · rintro H ⟨⟨p, q⟩, h⟩
    exact H p q h

/-- Evaluation of a family into the polynomial truncation. -/
noncomputable def psi (k : Type) [Field k] (N n : ℕ) :
    MvPolynomial ℕ k →+* Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)} :=
  (Ideal.Quotient.mk _).comp
    (MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k)
      (fun i => if i = N then (Polynomial.X : Polynomial k) else 0))

theorem psi_X (k : Type) [Field k] (N n i : ℕ) :
    psi k N n (MvPolynomial.X i) = if i = N then Ideal.Quotient.mk _ Polynomial.X else 0 := by
  unfold psi
  simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  split_ifs <;> simp

theorem psi_ker (k : Type) [Field k] (N n : ℕ) : Iid k (n, N + 1) ≤ RingHom.ker (psi k N n) := by
  refine Ideal.span_le.mpr ?_
  rintro f (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, psi_X]
    split_ifs with h
    · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    · simp
  · rw [SetLike.mem_coe, RingHom.mem_ker, psi_X]
    have : j ≠ N := by simp at hj; omega
    simp [this]

/-- The truncation ring hom `Â → k[T] / (T^(n+1))`. -/
noncomputable def Phi (k : Type) [Field k] (N n : ℕ) :
    Ahat k →+* Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)} :=
  (Ideal.Quotient.lift (Iid k (n, N + 1)) (psi k N n) (fun _ hx => RingHom.mem_ker.mp (psi_ker k N n hx))).comp
    ((Pi.evalRingHom (fun p : ℕ × ℕ => MvPolynomial ℕ k ⧸ Iid k p) (n, N + 1)).comp
      (Ahat k).subtype)

theorem Phi_apply (k : Type) [Field k] (N n : ℕ) (a : Ahat k) (x : MvPolynomial ℕ k)
    (hx : (a : ∀ p : ℕ × ℕ, MvPolynomial ℕ k ⧸ Iid k p) (n, N + 1) = Ideal.Quotient.mk _ x) :
    Phi k N n a = psi k N n x := by
  unfold Phi
  simp only [RingHom.comp_apply, Subring.coe_subtype, Pi.evalRingHom_apply]
  rw [hx, Ideal.Quotient.lift_mk]

theorem Phi_iota (k : Type) [Field k] (N n i : ℕ) :
    Phi k N n (iota k (MvPolynomial.X i)) = psi k N n (MvPolynomial.X i) :=
  Phi_apply k N n _ _ rfl

theorem Phi_mem_mhat (k : Type) [Field k] (N n : ℕ) (a : Ahat k) (ha : a ∈ mhat k) :
    Phi k N n a ∈ Ideal.span {(Ideal.Quotient.mk _ (Polynomial.X : Polynomial k) :
      Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})} := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((a : ∀ p : ℕ × ℕ, MvPolynomial ℕ k ⧸ Iid k p) (n, N + 1))
  rw [Phi_apply k N n a x hx.symm]
  have h0 : (a : ∀ p : ℕ × ℕ, MvPolynomial ℕ k ⧸ Iid k p) (0, 0) = 0 := ha
  have hcomp := (mem_Ahat_iff k _).mp a.2 (0, 0) (n, N + 1) ⟨Nat.zero_le _, Nat.zero_le _⟩
  rw [← hx] at hcomp
  unfold trans at hcomp
  rw [Ideal.Quotient.factor_mk, h0, Ideal.Quotient.eq_zero_iff_mem] at hcomp
  have key : Iid k (0, 0) ≤ Ideal.comap (psi k N n) (Ideal.span {(Ideal.Quotient.mk _ (Polynomial.X : Polynomial k) :
      Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})}) := by
    refine Ideal.span_le.mpr ?_
    rintro f (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · simp at hi
    · rw [SetLike.mem_coe, Ideal.mem_comap, psi_X]
      split_ifs
      · exact Ideal.subset_span rfl
      · exact Ideal.zero_mem _
  exact key hcomp

/-- The element `sum_i x_i` of `Â`. -/
noncomputable def uu (k : Type) [Field k] : Ahat k :=
  ⟨fun p => Ideal.Quotient.mk (Iid k p) (∑ i ∈ Finset.range p.2, MvPolynomial.X i), by
    rw [mem_Ahat_iff]
    intro p q h
    unfold trans
    rw [Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq]
    rw [← Finset.sum_range_add_sum_Ico _ h.2, add_sub_cancel_left]
    refine Ideal.sum_mem _ (fun i hi => ?_)
    exact Ideal.subset_span (Or.inr ⟨i, (Finset.mem_Ico.mp hi).1, rfl⟩)⟩

theorem uu_mem (k : Type) [Field k] : uu k ∈ mhat k := by
  show (uu k : ∀ p : ℕ × ℕ, MvPolynomial ℕ k ⧸ Iid k p) (0, 0) = 0
  show Ideal.Quotient.mk (Iid k (0, 0)) (∑ i ∈ Finset.range 0, MvPolynomial.X i) = 0
  simp

theorem Phi_uu (k : Type) [Field k] (N n : ℕ) :
    Phi k N n (uu k) = Ideal.Quotient.mk _ Polynomial.X := by
  rw [Phi_apply k N n (uu k) (∑ i ∈ Finset.range (N + 1), MvPolynomial.X i) rfl, map_sum]
  rw [Finset.sum_eq_single N]
  · simp [psi_X]
  · intro b _ hb
    simp [psi_X, hb]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

theorem Phi_pow_mhat (k : Type) [Field k] (N n j : ℕ) (a : Ahat k) (ha : a ∈ mhat k ^ j) :
    Phi k N n a ∈ Ideal.span {(Ideal.Quotient.mk _ (Polynomial.X : Polynomial k) :
      Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) ^ j} := by
  have h1 : Ideal.map (Phi k N n) (mhat k) ≤ Ideal.span {(Ideal.Quotient.mk _ (Polynomial.X : Polynomial k) :
      Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})} :=
    Ideal.map_le_iff_le_comap.mpr (fun a ha => Phi_mem_mhat k N n a ha)
  have h2 := Ideal.pow_right_mono h1 j
  rw [← Ideal.map_pow, Ideal.span_singleton_pow] at h2
  exact h2 (Ideal.mem_map_of_mem _ ha)

theorem Phi_mAhat (k : Type) [Field k] (z : Ahat k) (hz : z ∈ mAhat k) :
    ∃ F : Finset ℕ, ∀ N ∉ F, ∀ n, Phi k N n z = 0 := by
  unfold mAhat at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    refine ⟨{i}, fun N hN n => ?_⟩
    rw [Phi_iota, psi_X]
    have : i ≠ N := by
      intro h; apply hN; simp [h]
    simp [this]
  | zero => exact ⟨∅, fun N _ n => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨F ∪ G, fun N hN n => ?_⟩
    rw [map_add, hF N (fun h => hN (Finset.mem_union_left _ h)) n,
      hG N (fun h => hN (Finset.mem_union_right _ h)) n, add_zero]
  | smul a x _ hx =>
    obtain ⟨F, hF⟩ := hx
    refine ⟨F, fun N hN n => ?_⟩
    rw [smul_eq_mul, map_mul, hF N hN n, mul_zero]

theorem key (k : Type) [Field k] (n : ℕ) (h : Ahat k) (hh : h ∈ mhat k ^ (n + 1)) :
    uu k ^ n - h ∉ mAhat k := by
  intro hm
  obtain ⟨F, hF⟩ := Phi_mAhat k _ hm
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset F
  have h1 := hF N hN n
  rw [map_sub, map_pow, Phi_uu] at h1
  have h2 := Phi_pow_mhat k N n (n + 1) h hh
  have h3 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)})
      (Polynomial.X : Polynomial k)) ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [h3] at h2
  have h4 : Phi k N n h = 0 := by simpa using h2
  rw [h4, sub_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  have := (pow_dvd_pow_iff (Polynomial.X_ne_zero (R := k)) Polynomial.not_isUnit_X).mp h1
  omega

end OMA.S_mo_200843

theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k _ hart
  let Nsub : Submodule (Ahat k) ↥(mhat k) := Submodule.comap (mhat k).subtype (mAhat k)
  let S : ℕ → Submodule (Ahat k) (↥(mhat k) ⧸ Nsub) := fun m =>
    Submodule.map Nsub.mkQ (Submodule.comap (mhat k).subtype (mhat k ^ (m + 1)))
  have hanti : Antitone S := by
    refine antitone_nat_of_succ_le (fun m => ?_)
    refine Submodule.map_mono (Submodule.comap_mono ?_)
    exact Ideal.pow_le_pow_right (Nat.le_succ _)
  have hmem : ∀ m, uu k ^ (m + 1) ∈ mhat k := fun m => by
    have := Ideal.pow_mem_pow (uu_mem k) (m + 1)
    exact Ideal.pow_le_self (Nat.succ_ne_zero m) this
  have hstrict : StrictAnti S := by
    refine strictAnti_nat_of_succ_lt (fun m => lt_of_le_of_ne (hanti (Nat.le_succ m)) ?_)
    intro heq
    have hy : Nsub.mkQ ⟨uu k ^ (m + 1), hmem m⟩ ∈ S m :=
      Submodule.mem_map_of_mem (Submodule.mem_comap.mpr (Ideal.pow_mem_pow (uu_mem k) (m + 1)))
    rw [← heq] at hy
    obtain ⟨v, hv, hveq⟩ := hy
    have hsub : (⟨uu k ^ (m + 1), hmem m⟩ : ↥(mhat k)) - v ∈ Nsub :=
      (Submodule.Quotient.eq Nsub).mp hveq.symm
    have hv' : (v : Ahat k) ∈ mhat k ^ (m + 1 + 1) := hv
    have := key k (m + 1) v hv'
    exact this hsub
  exact not_strictAnti_of_wellFoundedLT S hstrict
