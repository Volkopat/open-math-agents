import OMAStatements.S_mo_371302

open OMA.S_mo_371302

namespace MO371302

section
variable (K L : Type) [Field K] [Fintype K] [Field L] [Algebra K L] [Module.Finite K L]

noncomputable def sig : L ≃ₐ[K] L := FiniteField.frobeniusAlgEquivOfAlgebraic K L

lemma sig_pow_apply (k : ℕ) (x : L) : (sig K L ^ k) x = x ^ (Fintype.card K ^ k) := by
  have h := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate K L k) x
  rw [AlgEquiv.coe_pow]
  exact h

noncomputable def Fk (k : ℕ) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers (sig K L ^ k))

lemma mem_Fk (k : ℕ) (x : L) : x ∈ Fk K L k ↔ x ^ (Fintype.card K ^ k) = x := by
  rw [Fk, IntermediateField.mem_fixedField_iff, ← sig_pow_apply]
  constructor
  · intro h
    exact h _ (Subgroup.mem_zpowers _)
  · intro h f hf
    have hle : Subgroup.zpowers (sig K L ^ k) ≤ MulAction.stabilizer (L ≃ₐ[K] L) x := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
      exact h
    have := hle hf
    rw [MulAction.mem_stabilizer_iff] at this
    exact this

lemma finrank_Fk (k : ℕ) (hk : 0 < k) (hkn : k ∣ Module.finrank K L) :
    Module.finrank K (Fk K L k) = k := by
  have : Finite L := Module.finite_of_finite K
  have h1 : Module.finrank (Fk K L k) L = Nat.card (Subgroup.zpowers (sig K L ^ k)) :=
    IntermediateField.finrank_fixedField_eq_card _
  rw [Nat.card_zpowers, orderOf_pow' _ hk.ne'] at h1
  have h2 : orderOf (sig K L) = Module.finrank K L :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  rw [h2, Nat.gcd_eq_right hkn] at h1
  have h3 := Module.finrank_mul_finrank K (Fk K L k) L
  obtain ⟨m, hm⟩ := hkn
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have := Module.finrank_pos (R := K) (M := L)
      rw [hm, h] at this
      simp at this
    · exact h
  rw [hm, Nat.mul_div_cancel_left _ hk] at h1
  rw [h1, hm] at h3
  exact Nat.eq_of_mul_eq_mul_right hm0 h3


lemma natCard_Fk (k : ℕ) (hk : 0 < k) (hkn : k ∣ Module.finrank K L) :
    Nat.card (Fk K L k) = Fintype.card K ^ k := by
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_Fk K L k hk hkn, Nat.card_eq_fintype_card]

lemma exists_prime_mem_Fk (a : L) (ha : IntermediateField.adjoin K {a} ≠ ⊤) :
    ∃ r, r.Prime ∧ r ∣ Module.finrank K L ∧ a ∈ Fk K L (Module.finrank K L / r) := by
  have : Finite L := Module.finite_of_finite K
  set E := IntermediateField.adjoin K {a} with hE
  have hdn : Module.finrank K E ∣ Module.finrank K L :=
    ⟨Module.finrank E L, (Module.finrank_mul_finrank K E L).symm⟩
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hne : Module.finrank K E ≠ Module.finrank K L := by
    intro h
    apply ha
    have h1 := Module.finrank_mul_finrank K E L
    rw [h] at h1
    have h2 : Module.finrank E L = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (h1.trans (mul_one _).symm)
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h2
  obtain ⟨e, he⟩ := hdn
  have he1 : e ≠ 1 := by
    rintro rfl
    exact hne (by rw [he, mul_one])
  have hr := Nat.minFac_prime he1
  have hrd := Nat.minFac_dvd e
  generalize e.minFac = r at hr hrd
  obtain ⟨f, rfl⟩ := hrd
  refine ⟨r, hr, ?_, ?_⟩
  · rw [he]
    exact ⟨Module.finrank K E * f, by ring⟩
  · have hdiv : Module.finrank K L / r = Module.finrank K E * f := by
      apply Nat.div_eq_of_eq_mul_left hr.pos
      rw [he]
      ring
    rw [hdiv, mem_Fk]
    have hmem : a ∈ E := IntermediateField.mem_adjoin_simple_self K a
    have : Fintype E := Fintype.ofFinite E
    have key : (⟨a, hmem⟩ : E) ^ (Fintype.card E ^ f) = ⟨a, hmem⟩ := FiniteField.pow_card_pow f _
    have key2 := congrArg (fun z : E => (z : L)) key
    simp only [IntermediateField.coe_pow] at key2
    have hcard : Fintype.card E = Fintype.card K ^ Module.finrank K E := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
        Nat.card_eq_fintype_card]
    rw [hcard, ← pow_mul] at key2
    exact key2

/-- The subspace of `L` underlying `Fk`. -/
noncomputable def Wk (k : ℕ) : Submodule K L := Subalgebra.toSubmodule (Fk K L k).toSubalgebra

lemma mem_Wk (k : ℕ) (x : L) : x ∈ Wk K L k ↔ x ∈ Fk K L k := Iff.rfl

lemma finrank_Wk (k : ℕ) (hk : 0 < k) (hkn : k ∣ Module.finrank K L) :
    Module.finrank K (Wk K L k) = k := by
  have h := Subalgebra.finrank_toSubmodule (Fk K L k).toSubalgebra
  rw [Wk, h]
  exact finrank_Fk K L k hk hkn

lemma finrank_le_of_prim (h : 1 < Module.finrank K L) (V : Submodule K L)
    (hV : ∀ x ∈ V, x ≠ 0 → IntermediateField.adjoin K {x} = ⊤) :
    Module.finrank K V ≤ Module.finrank K L - Module.finrank K L / (Module.finrank K L).minFac := by
  have : Finite L := Module.finite_of_finite K
  set n := Module.finrank K L with hn
  have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  set m := n / n.minFac with hm
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hmn : m ∣ n := Nat.div_dvd_of_dvd hpn
  have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
  have hdisj : V ⊓ Wk K L m = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxV, hxW⟩ := hx
    by_contra hx0
    have hx0' : x ≠ 0 := by simpa using hx0
    have h1 := hV x hxV hx0'
    have hle : IntermediateField.adjoin K {x} ≤ Fk K L m := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact hxW
    rw [h1] at hle
    have htop : Fk K L m = ⊤ := top_le_iff.mp hle
    have h2 := finrank_Fk K L m hmpos hmn
    rw [htop, IntermediateField.finrank_top'] at h2
    omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Wk K L m)
  rw [hdisj, finrank_bot, finrank_Wk K L m hmpos hmn] at hsup
  have hle := Submodule.finrank_le (V ⊔ Wk K L m)
  omega


lemma exists_avoid (h : 1 < Module.finrank K L) (V : Submodule K L)
    (hi : Module.finrank K V + 1 ≤
      Module.finrank K L - Module.finrank K L / (Module.finrank K L).minFac) :
    ∃ v : L, ∀ r, r.Prime → r ∣ Module.finrank K L → ∀ w ∈ V,
      ∀ f ∈ Fk K L (Module.finrank K L / r), v ≠ w + f := by
  classical
  have : Finite L := Module.finite_of_finite K
  have : Fintype L := Fintype.ofFinite L
  set n := Module.finrank K L with hn
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  set m := n / n.minFac with hm
  have hmn : m ≤ n := Nat.div_le_self _ _
  set B : Finset L := (n.primeFactors).biUnion (fun r =>
    ((Finset.univ.filter (· ∈ V)) ×ˢ (Finset.univ.filter (· ∈ Fk K L (n / r)))).image
      (fun z => z.1 + z.2)) with hB
  have hVcard : (Finset.univ.filter (· ∈ V)).card = q ^ Module.finrank K V := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
      Nat.card_eq_fintype_card]
  have hFcard : ∀ r ∈ n.primeFactors,
      (Finset.univ.filter (· ∈ Fk K L (n / r))).card = q ^ (n / r) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrn := Nat.dvd_of_mem_primeFactors hr
    have hpos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hrp.pos
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_Fk K L (n / r) hpos (Nat.div_dvd_of_dvd hrn)
  have hBcard : B.card ≤ ∑ r ∈ n.primeFactors, q ^ Module.finrank K V * q ^ (n / r) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun r hr => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, hVcard, hFcard r hr]
  have hsum : ∑ r ∈ n.primeFactors, q ^ (n / r) < q ^ (m + 1) := by
    have hinj : Set.InjOn (fun r => n / r) (n.primeFactors : Set ℕ) := by
      intro r hr s hs hrs
      have hrn := Nat.dvd_of_mem_primeFactors hr
      have hsn := Nat.dvd_of_mem_primeFactors hs
      have hpos : 0 < n / r := Nat.div_pos
        (Nat.le_of_dvd (by omega) hrn) (Nat.prime_of_mem_primeFactors hr).pos
      have h1 := Nat.mul_div_cancel' hrn
      have h2 := Nat.mul_div_cancel' hsn
      simp only at hrs
      rw [← hrs] at h2
      exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
    rw [← Finset.sum_image (f := fun k => q ^ k) hinj]
    apply Nat.geomSum_lt hq2
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrn := Nat.dvd_of_mem_primeFactors hr
    have hle : n.minFac ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrn
    have : n / r ≤ n / n.minFac := Nat.div_le_div_left hle hp.pos
    omega
  have hlt : B.card < Fintype.card L := by
    have h1 : Fintype.card L = q ^ n := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
        Nat.card_eq_fintype_card]
    rw [h1]
    calc B.card ≤ ∑ r ∈ n.primeFactors, q ^ Module.finrank K V * q ^ (n / r) := hBcard
      _ = q ^ Module.finrank K V * ∑ r ∈ n.primeFactors, q ^ (n / r) := by
          rw [Finset.mul_sum]
      _ < q ^ Module.finrank K V * q ^ (m + 1) :=
          Nat.mul_lt_mul_of_pos_left hsum (pow_pos (by omega) _)
      _ = q ^ (Module.finrank K V + (m + 1)) := by rw [← pow_add]
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ B := by
    by_contra hcon
    push Not at hcon
    have : B = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  refine ⟨v, fun r hr hrn w hw f hf hvwf => hv ?_⟩
  rw [hB, Finset.mem_biUnion]
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩, ?_⟩
  rw [Finset.mem_image]
  exact ⟨(w, f), Finset.mem_product.mpr ⟨by simpa using hw, by simpa using hf⟩, hvwf.symm⟩


lemma exists_of_le (h : 1 < Module.finrank K L) : ∀ i : ℕ,
    i ≤ Module.finrank K L - Module.finrank K L / (Module.finrank K L).minFac →
    ∃ V : Submodule K L, Module.finrank K V = i ∧
      ∀ x ∈ V, x ≠ 0 → IntermediateField.adjoin K {x} = ⊤ := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨⊥, finrank_bot K L, ?_⟩
    intro x hx hx0
    exact absurd (by simpa using hx) hx0
  | succ i ih =>
    intro hi
    obtain ⟨V, hVi, hV⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_avoid K L h V (by omega)
    have hp : (Module.finrank K L).minFac.Prime := Nat.minFac_prime (by omega)
    have hvV : v ∉ V := fun hvV => hv _ hp (Nat.minFac_dvd _) v hvV 0 (zero_mem _) (by simp)
    have hv0 : v ≠ 0 := fun h0 => hvV (h0 ▸ zero_mem _)
    have hdisj : V ⊓ (K ∙ v) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxV, hxs⟩ := hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxs
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hvV
        have := V.smul_mem c⁻¹ hxV
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    refine ⟨V ⊔ (K ∙ v), ?_, ?_⟩
    · have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (K ∙ v)
      rw [hdisj, finrank_bot, finrank_span_singleton hv0] at hsup
      omega
    · intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      by_cases hc : c = 0
      · subst hc
        rw [zero_smul, add_zero] at hx0 ⊢
        exact hV y hy hx0
      · by_contra hnp
        obtain ⟨r, hr, hrn, hmem⟩ := exists_prime_mem_Fk K L _ hnp
        apply hv r hr hrn (-c⁻¹ • y) (V.smul_mem _ hy) (c⁻¹ • (y + c • v))
        · exact SMulMemClass.smul_mem _ hmem
        · rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, neg_add_cancel_left]

end

end MO371302

open MO371302 in
theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  intro K L _ _ _ _ _ h
  have : Fintype K := Fintype.ofFinite K
  refine ⟨?_, ?_⟩
  · exact exists_of_le K L h _ le_rfl
  · rintro d ⟨V, rfl, hV⟩
    exact finrank_le_of_prim K L h V hV
