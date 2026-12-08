import OMAStatements.S_mo_79528

open OMA.S_mo_79528

namespace OMA.P79528

abbrev A : Type := ℤ × ℕ

def dd : Equiv.Perm A := Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℕ)

lemma dd_pow_apply (n : ℕ) (p : A) : (dd ^ n) p = (p.1 + n, p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : dd p = (p.1 + 1, p.2) := rfl
    rw [h1, ih]
    exact Prod.ext (by push_cast; ring) rfl

lemma dd_pow_inv_apply (n : ℕ) (p : A) : (dd ^ n)⁻¹ p = (p.1 - n, p.2) := by
  rw [Equiv.Perm.inv_eq_iff_eq, dd_pow_apply]
  simp

def X0 : Set A := {p | p.1 = 0 ∧ Even p.2}
def Y0 : Set A := {p | p.1 = 0 ∧ ¬ Even p.2}

lemma exists_equiv (s t : Set A) (hs : s.Infinite) (ht : t.Infinite) : Nonempty (s ≃ t) := by
  have : Countable s := (Set.to_countable s)
  have : Countable t := (Set.to_countable t)
  have : Infinite s := hs.to_subtype
  have : Infinite t := ht.to_subtype
  apply Cardinal.eq.1
  rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]

lemma X0_inf : X0.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℤ), 2 * n)) ?_ ?_
  · intro a b h
    simp only [Prod.mk.injEq, true_and] at h
    omega
  · intro n
    exact ⟨rfl, even_two_mul n⟩

lemma Y0_inf : Y0.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℤ), 2 * n + 1)) ?_ ?_
  · intro a b h
    simp only [Prod.mk.injEq, true_and] at h
    omega
  · intro n
    exact ⟨rfl, by simp⟩

lemma X0c_inf : X0ᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((1 : ℤ), n)) ?_ ?_
  · intro a b h
    simpa using h
  · intro n h
    exact absurd h.1 (by norm_num)

lemma Y0c_inf : Y0ᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((1 : ℤ), n)) ?_ ?_
  · intro a b h
    simpa using h
  · intro n h
    exact absurd h.1 (by norm_num)

lemma exists_y : ∃ y : Equiv.Perm A, ∀ p, p ∉ Y0 → y p ∈ X0 := by
  obtain ⟨e1⟩ := exists_equiv (Y0ᶜ : Set A) X0 Y0c_inf X0_inf
  obtain ⟨e2⟩ := exists_equiv Y0 (X0ᶜ : Set A) Y0_inf X0c_inf
  classical
  let y : Equiv.Perm A :=
    (Equiv.Set.sumCompl Y0).symm.trans
      (((Equiv.sumCongr e2 e1).trans (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl X0))
  refine ⟨y, fun p hp => ?_⟩
  have h : y p = (e1 ⟨p, hp⟩ : A) := by
    simp [y, Equiv.Set.sumCompl_symm_apply_of_notMem hp]
  rw [h]
  exact (e1 ⟨p, hp⟩).2

theorem inj_aux : ∃ f : FreeGroup ℕ →* FreeGroup (Fin 2), Function.Injective f := by
  obtain ⟨y, hy⟩ := exists_y
  let φ : FreeGroup ℕ →* FreeGroup (Fin 2) :=
    FreeGroup.lift (fun n : ℕ => (FreeGroup.of 0) ^ n * FreeGroup.of 1 * ((FreeGroup.of 0) ^ n)⁻¹)
  let ψ : FreeGroup (Fin 2) →* Equiv.Perm A := FreeGroup.lift ![dd, y]
  let a : ℕ → Equiv.Perm A := fun n => dd ^ n * y * (dd ^ n)⁻¹
  have hcomp : ψ.comp φ = FreeGroup.lift a := by
    apply FreeGroup.ext_hom
    intro n
    simp [φ, ψ, a]
  have hinj : Function.Injective (FreeGroup.lift a) := by
    let X : ℕ → Set A := fun n => {p | p.1 = n ∧ Even p.2}
    let Y : ℕ → Set A := fun n => {p | p.1 = n ∧ ¬ Even p.2}
    refine FreeGroup.injective_lift_of_ping_pong a X Y ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      exact ⟨((i : ℤ), 0), rfl, by simp⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro p hp hq
      exact hij (by exact_mod_cast hp.1.symm.trans hq.1)
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro p hp hq
      exact hij (by exact_mod_cast hp.1.symm.trans hq.1)
    · intro i j
      rw [Set.disjoint_left]
      intro p hp hq
      exact hq.2 hp.2
    · intro i
      rintro _ ⟨q, hq, rfl⟩
      have hq' : q ∈ (Y i)ᶜ := hq
      have hr : ((q.1 - i, q.2) : A) ∉ Y0 := by
        intro h
        apply hq'
        exact ⟨by simpa [sub_eq_zero] using h.1, h.2⟩
      obtain ⟨h1, h2⟩ := hy _ hr
      show (dd ^ i * y * (dd ^ i)⁻¹) q ∈ X i
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, dd_pow_inv_apply, dd_pow_apply]
      refine ⟨?_, ?_⟩
      · simp [h1]
      · exact h2
    · intro i
      rintro _ ⟨q, hq, rfl⟩
      have hq' : q ∈ (X i)ᶜ := hq
      have hr : y⁻¹ ((dd ^ i)⁻¹ q) ∈ Y0 := by
        by_contra hn
        have := hy _ hn
        have key : y (y⁻¹ ((dd ^ i)⁻¹ q)) = (dd ^ i)⁻¹ q := by simp
        rw [key, dd_pow_inv_apply] at this
        apply hq'
        exact ⟨by simpa [X0, sub_eq_zero] using this.1, this.2⟩
      show ((dd ^ i * y * (dd ^ i)⁻¹)⁻¹) q ∈ Y i
      rw [mul_inv_rev, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rw [dd_pow_apply]
      refine ⟨?_, hr.2⟩
      have h0 := hr.1
      simp only [Equiv.Perm.inv_def] at h0 ⊢
      simp [h0]
  refine ⟨φ, ?_⟩
  have : Function.Injective (ψ.comp φ) := by rw [hcomp]; exact hinj
  exact Function.Injective.of_comp this

end OMA.P79528

theorem OMA.solution : type_of% @OMA.S_mo_79528.main := by
  refine ⟨OMA.P79528.inj_aux, fun n => ?_⟩
  obtain ⟨f, hf⟩ := OMA.P79528.inj_aux
  exact ⟨f.comp (FreeGroup.map (fun i : Fin n => (i : ℕ))),
    hf.comp (FreeGroup.map_injective Fin.val_injective)⟩
