import OMAStatements.S_mo_38044

open OMA.S_mo_38044 Finset MvPolynomial

namespace OMA.S_mo_38044

def cnt {k n : ℕ} (f : Fin k → Fin n) (j : Fin n) : ℕ := (univ.filter fun i => f i = j).card

lemma mono_eq {n : ℕ} (c : Fin n → ℕ) :
    (∏ j, (X j : MvPolynomial (Fin n) ℕ) ^ c j) = monomial (Finsupp.equivFunOnFinite.symm c) 1 := by
  have h : Finsupp.equivFunOnFinite.symm c = ∑ j, Finsupp.single j (c j) := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h, monomial_sum_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [X_pow_eq_monomial]

lemma prodX {k n : ℕ} (f : Fin k → Fin n) :
    (∏ i, (X (f i) : MvPolynomial (Fin n) ℕ)) = ∏ j, X j ^ cnt f j := by
  rw [← Finset.prod_fiberwise univ f (fun i => (X (f i) : MvPolynomial (Fin n) ℕ))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ∀ i ∈ univ.filter (fun i => f i = j), (X (f i) : MvPolynomial (Fin n) ℕ) = X j := by
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.prod_congr rfl this, Finset.prod_const]
  rfl

lemma count_fibers {k n : ℕ} (c : Fin n → ℕ) (hc : c ∈ (univ : Finset (Fin n)).piAntidiag k) :
    (univ.filter fun f : Fin k → Fin n => cnt f = c).card = Nat.multinomial univ c := by
  have h1 : (∑ j, (X j : MvPolynomial (Fin n) ℕ)) ^ k = ∑ f : Fin k → Fin n, ∏ j, X j ^ cnt f j := by
    have := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset (Fin n))) (fun _ j => (X j : MvPolynomial (Fin n) ℕ))
    rw [Fintype.piFinset_univ] at this
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    exact Finset.sum_congr rfl fun f _ => prodX f
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm c)) h1
  rw [Finset.sum_pow_eq_sum_piAntidiag] at h2
  have hnat : ∀ (m : ℕ) (d : Fin n →₀ ℕ), ((m : MvPolynomial (Fin n) ℕ) * monomial d 1) = monomial d m := by
    intro m d
    rw [← map_natCast (C : ℕ →+* MvPolynomial (Fin n) ℕ) m, C_mul_monomial, mul_one, Nat.cast_id]
  simp only [mono_eq, hnat, coeff_sum, coeff_monomial, Equiv.apply_eq_iff_eq] at h2
  rw [Finset.sum_ite_eq', if_pos hc] at h2
  rw [h2, ← Finset.card_filter]

lemma sum_cnt {k n : ℕ} (f : Fin k → Fin n) : ∑ j, cnt f j = k := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin n)))
    (f := f) (fun _ _ => mem_univ _)
  simpa [cnt] using this.symm

lemma funcount (r k n : ℕ) :
    (univ.filter fun f : Fin k → Fin n => ∀ j, r ≤ cnt f j).card =
      ∑ c ∈ (univ : Finset (Fin n)).piAntidiag k with ∀ j, r ≤ c j, Nat.multinomial univ c := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cnt)
    (t := ((univ : Finset (Fin n)).piAntidiag k).filter fun c => ∀ j, r ≤ c j)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [← count_fibers c (Finset.mem_filter.1 hc).1]
    congr 1
    ext f
    simp only [Finset.mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun j => h ▸ (Finset.mem_filter.1 hc).2 j, h⟩
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, mem_univ, true_and] at hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_piAntidiag, mem_univ]
    exact ⟨⟨sum_cnt f, fun j _ => by simp⟩, hf⟩

lemma cls_card {k n : ℕ} (f : Fin k → Fin n) (x : Fin k) :
    Nat.card {y : Fin k // (Setoid.ker f) x y} = cnt f (f x) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cnt
  congr 1
  ext y
  simp [Setoid.ker_def, eq_comm]

lemma cnt_class {k n : ℕ} (s : Setoid (Fin k)) (e : Quotient s ≃ Fin n) (x : Fin k) :
    cnt (fun y => e (Quotient.mk s y)) (e (Quotient.mk s x)) = Nat.card {y : Fin k // s x y} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cnt
  congr 1
  ext y
  simp only [Finset.mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq]
  rw [Quotient.eq]
  exact ⟨fun h => s.symm h, fun h => s.symm h⟩

lemma surj_of {k n r : ℕ} (hr : 1 ≤ r) (f : Fin k → Fin n) (hf : ∀ j, r ≤ cnt f j) :
    Function.Surjective f := by
  intro j
  have h := hf j
  have : 0 < (univ.filter fun i => f i = j).card := lt_of_lt_of_le hr h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 this
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

lemma finite_setoid (k : ℕ) : Finite (Setoid (Fin k)) := by
  refine Finite.of_injective (fun s : Setoid (Fin k) => fun a b => s a b) ?_
  intro s t h
  ext a b
  exact Iff.of_eq (congrFun (congrFun h a) b)

lemma card_main (r k n : ℕ) (hr : 1 ≤ r) :
    n.factorial * Nat.card {s : Setoid (Fin k) //
        Nat.card (Quotient s) = n ∧ ∀ x : Fin k, r ≤ Nat.card {y : Fin k // s x y}} =
      (univ.filter fun f : Fin k → Fin n => ∀ j, r ≤ cnt f j).card := by
  classical
  set S := {s : Setoid (Fin k) //
        Nat.card (Quotient s) = n ∧ ∀ x : Fin k, r ≤ Nat.card {y : Fin k // s x y}} with hS
  have : Finite (Setoid (Fin k)) := finite_setoid k
  have : Finite S := Subtype.finite
  have : Fintype S := Fintype.ofFinite S
  set F := {f : Fin k → Fin n // ∀ j, r ≤ cnt f j} with hF
  have hFcard : Nat.card F = (univ.filter fun f : Fin k → Fin n => ∀ j, r ≤ cnt f j).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hFcard]
  let Φ : (Σ s : S, Quotient s.1 ≃ Fin n) → F := fun p =>
    ⟨fun y => p.2 (Quotient.mk p.1.1 y), by
      intro j
      obtain ⟨x, hx⟩ := (p.2.surjective j)
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      rw [← hx]
      show r ≤ cnt (fun y => p.2 (Quotient.mk p.1.1 y)) (p.2 (Quotient.mk p.1.1 y))
      rw [cnt_class]
      exact p.1.2.2 y⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨s, hs⟩, e⟩ ⟨⟨s', hs'⟩, e'⟩ h
      have h1 : (fun y => e (Quotient.mk s y)) = fun y => e' (Quotient.mk s' y) :=
        congrArg Subtype.val h
      have hker : s = s' := by
        ext a b
        have := congrFun h1 a
        have h2 : ∀ a b, e (Quotient.mk s a) = e (Quotient.mk s b) ↔ s a b := by
          intro a b
          rw [EmbeddingLike.apply_eq_iff_eq, Quotient.eq]
        have h3 : ∀ a b, e' (Quotient.mk s' a) = e' (Quotient.mk s' b) ↔ s' a b := by
          intro a b
          rw [EmbeddingLike.apply_eq_iff_eq, Quotient.eq]
        rw [← h2, ← h3, congrFun h1 a, congrFun h1 b]
      subst hker
      have : e = e' := by
        apply Equiv.ext
        intro x
        obtain ⟨y, rfl⟩ := Quotient.exists_rep x
        exact congrFun h1 y
      subst this
      rfl
    · rintro ⟨f, hf⟩
      have hs := surj_of hr f hf
      have hP : Nat.card (Quotient (Setoid.ker f)) = n ∧
          ∀ x : Fin k, r ≤ Nat.card {y : Fin k // (Setoid.ker f) x y} := by
        refine ⟨?_, fun x => ?_⟩
        · rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hs), Nat.card_eq_fintype_card,
            Fintype.card_fin]
        · rw [cls_card]
          exact hf _
      refine ⟨⟨⟨Setoid.ker f, hP⟩, Setoid.quotientKerEquivOfSurjective f hs⟩, ?_⟩
      apply Subtype.ext
      funext y
      rfl
  rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_sigma]
  have : ∀ s : S, Nat.card (Quotient s.1 ≃ Fin n) = n.factorial := by
    intro s
    have e0 : Quotient s.1 ≃ Fin n := Finite.equivFinOfCardEq s.2.1
    rw [Nat.card_congr (e0.equivCongr (Equiv.refl (Fin n))), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, mul_comm]

end OMA.S_mo_38044

theorem OMA.solution : type_of% @OMA.S_mo_38044.main := by
  intro r k n hr
  rw [OMA.S_mo_38044.card_main r k n hr, OMA.S_mo_38044.funcount]
