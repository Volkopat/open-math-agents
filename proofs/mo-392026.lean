import OMAStatements.S_mo_392026

open OMA.S_mo_392026

section core

variable {K : Type} [Field K] {s d : ℕ} {M : Type} [AddCommGroup M]
  [Module (MvPolynomial (Fin s) K) M] [Module K M]
  [IsScalarTower K (MvPolynomial (Fin s) K) M]
  {p l : ℕ} (φ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin s) K)
  (rt : Fin p → MvPolynomial (Fin s) K) (m : Fin l → M)

noncomputable def toF (N : ℕ) (c : Fin d → Fin (N + 1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (c i : ℕ)

lemma toF_apply (N : ℕ) (c : Fin d → Fin (N + 1)) (i : Fin d) : toF N c i = (c i : ℕ) := rfl

noncomputable def Wgen (N : ℕ) (q : (Fin d → Fin (N + 1)) × (Fin p × Fin l)) : M :=
  (φ (MvPolynomial.monomial (toF N q.1) (1 : K))) • (rt q.2.1 • m q.2.2)

noncomputable def WW (N : ℕ) : Submodule K M :=
  Submodule.span K (Set.range (Wgen φ rt m N))

omit [IsScalarTower K (MvPolynomial (Fin s) K) M] in
lemma mem_WW_of_le {N : ℕ} (b : Fin d →₀ ℕ) (hb : ∀ i, b i ≤ N) (t : Fin p × Fin l) :
    (φ (MvPolynomial.monomial b (1 : K))) • (rt t.1 • m t.2) ∈ WW φ rt m N := by
  apply Submodule.subset_span
  refine ⟨(fun i => ⟨b i, Nat.lt_succ_of_le (hb i)⟩, t), ?_⟩
  have : toF N (fun i => ⟨b i, Nat.lt_succ_of_le (hb i)⟩) = b := by
    ext i; rw [toF_apply]
  simp [Wgen, this]

omit [IsScalarTower K (MvPolynomial (Fin s) K) M] in
lemma WW_mono {N N' : ℕ} (h : N ≤ N') : WW φ rt m N ≤ WW φ rt m N' := by
  apply Submodule.span_le.2
  rintro _ ⟨q, rfl⟩
  have := mem_WW_of_le φ rt m (N := N') (toF N q.1) (fun i => by
    have := (q.1 i).isLt
    rw [toF_apply]
    omega) q.2
  simpa [Wgen] using this

lemma mulW {N e : ℕ} (b : Fin d →₀ ℕ) (hb : ∀ i, b i ≤ N) {w : M} (hw : w ∈ WW φ rt m e) :
    (φ (MvPolynomial.monomial b (1 : K))) • w ∈ WW φ rt m (N + e) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    have h1 := mem_WW_of_le φ rt m (N := N + e) (b + toF e q.1) (fun i => by
      have := (q.1 i).isLt
      have := hb i
      rw [Finsupp.coe_add, Pi.add_apply, toF_apply]
      omega) q.2
    have h2 : (φ (MvPolynomial.monomial (b + toF e q.1) (1 : K))) • (rt q.2.1 • m q.2.2)
        = (φ (MvPolynomial.monomial b (1 : K))) • Wgen φ rt m e q := by
      rw [Wgen, smul_smul (φ (MvPolynomial.monomial b (1 : K))) (φ (MvPolynomial.monomial (toF e q.1) (1 : K))), ← map_mul, MvPolynomial.monomial_mul, one_mul]
    rw [← h2]; exact h1
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_comm]; exact Submodule.smul_mem _ _ hx


omit [IsScalarTower K (MvPolynomial (Fin s) K) M] in
lemma good_add {u v : M} (hu : ∃ e, u ∈ WW φ rt m e) (hv : ∃ e, v ∈ WW φ rt m e) :
    ∃ e, u + v ∈ WW φ rt m e := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨e', he'⟩ := hv
  exact ⟨max e e', add_mem (WW_mono φ rt m (le_max_left _ _) he)
    (WW_mono φ rt m (le_max_right _ _) he')⟩

omit [IsScalarTower K (MvPolynomial (Fin s) K) M] in
lemma good_sum {ι : Type} (u : ι → M) (hu : ∀ i, ∃ e, u i ∈ WW φ rt m e) (S : Finset ι) :
    ∃ e, ∑ i ∈ S, u i ∈ WW φ rt m e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih => rw [Finset.sum_insert ha]; exact good_add φ rt m (hu a) ih

lemma good_smul (a : MvPolynomial (Fin d) K) (t : Fin p × Fin l) :
    ∃ e, (φ a) • (rt t.1 • m t.2) ∈ WW φ rt m e := by
  induction a using MvPolynomial.induction_on' with
  | monomial u c =>
    have h1 : MvPolynomial.monomial u c = c • MvPolynomial.monomial u (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    refine ⟨∑ i, u i, ?_⟩
    rw [h1, map_smul, smul_assoc]
    exact Submodule.smul_mem _ _ (mem_WW_of_le φ rt m u (fun i =>
      Finset.single_le_sum (f := fun i => u i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) t)
  | add a b ha hb => rw [map_add, add_smul]; exact good_add φ rt m ha hb


lemma good_of_star
    (hstar : ∀ x : MvPolynomial (Fin s) K, ∃ a : Fin p → MvPolynomial (Fin d) K,
      ∀ v : M, x • v = ∑ c, φ (a c) • (rt c • v))
    (x : MvPolynomial (Fin s) K) (j : Fin l) : ∃ e, x • m j ∈ WW φ rt m e := by
  obtain ⟨a, ha⟩ := hstar x
  rw [ha]
  exact good_sum φ rt m (fun c => φ (a c) • (rt c • m j))
    (fun c => good_smul φ rt m (a c) (c, j)) Finset.univ

lemma exists_e1
    (hstar : ∀ x : MvPolynomial (Fin s) K, ∃ a : Fin p → MvPolynomial (Fin d) K,
      ∀ v : M, x • v = ∑ c, φ (a c) • (rt c • v)) :
    ∃ e1 : ℕ, ∀ (k : Fin s) (t : Fin p × Fin l),
      (MvPolynomial.X k : MvPolynomial (Fin s) K) • (rt t.1 • m t.2) ∈ WW φ rt m e1 := by
  have h : ∀ (k : Fin s) (t : Fin p × Fin l),
      ∃ e, (MvPolynomial.X k : MvPolynomial (Fin s) K) • (rt t.1 • m t.2) ∈ WW φ rt m e := by
    intro k t
    rw [smul_smul]
    exact good_of_star φ rt m hstar _ t.2
  choose e he using h
  refine ⟨Finset.univ.sup (fun kt : Fin s × (Fin p × Fin l) => e kt.1 kt.2), fun k t => ?_⟩
  exact WW_mono φ rt m (Finset.le_sup (f := fun kt : Fin s × (Fin p × Fin l) => e kt.1 kt.2)
    (Finset.mem_univ (k, t))) (he k t)

lemma stepW {e1 : ℕ}
    (he1 : ∀ (k : Fin s) (t : Fin p × Fin l),
      (MvPolynomial.X k : MvPolynomial (Fin s) K) • (rt t.1 • m t.2) ∈ WW φ rt m e1)
    (k : Fin s) {N : ℕ} {w : M} (hw : w ∈ WW φ rt m N) :
    (MvPolynomial.X k : MvPolynomial (Fin s) K) • w ∈ WW φ rt m (N + e1) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    rw [Wgen, smul_comm]
    exact mulW φ rt m (toF N q.1) (fun i => by rw [toF_apply]; exact Nat.lt_succ_iff.mp (q.1 i).isLt)
      (he1 k q.2)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

lemma powW {e1 : ℕ}
    (he1 : ∀ (k : Fin s) (t : Fin p × Fin l),
      (MvPolynomial.X k : MvPolynomial (Fin s) K) • (rt t.1 • m t.2) ∈ WW φ rt m e1)
    (k : Fin s) (n : ℕ) {N : ℕ} {w : M} (hw : w ∈ WW φ rt m N) :
    ((MvPolynomial.X k : MvPolynomial (Fin s) K) ^ n) • w ∈ WW φ rt m (N + n * e1) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', mul_smul]
    have := stepW φ rt m he1 k ih
    have h2 : N + (n + 1) * e1 = N + n * e1 + e1 := by ring
    rw [h2]; exact this

lemma monW {e0 e1 : ℕ} (he0 : ∀ j, m j ∈ WW φ rt m e0)
    (he1 : ∀ (k : Fin s) (t : Fin p × Fin l),
      (MvPolynomial.X k : MvPolynomial (Fin s) K) • (rt t.1 • m t.2) ∈ WW φ rt m e1)
    (a : Fin s →₀ ℕ) (j : Fin l) :
    (MvPolynomial.monomial a (1 : K)) • m j ∈ WW φ rt m (e0 + (∑ k, a k) * e1) := by
  induction a using Finsupp.induction with
  | zero => simpa using he0 j
  | single_add k n f hk hn ih =>
    rw [MvPolynomial.monomial_single_add, mul_smul]
    have := powW φ rt m he1 k n ih
    have h2 : e0 + (∑ i, f i) * e1 + n * e1 = e0 + (∑ i, (Finsupp.single k n + f) i) * e1 := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [← h2]; exact this


omit [IsScalarTower K (MvPolynomial (Fin s) K) M] in
lemma rank_WW_le (N : ℕ) :
    Module.rank K (WW φ rt m N) ≤ (((N + 1) ^ d * (p * l) : ℕ) : Cardinal) := by
  refine (rank_span_le _).trans ?_
  refine (Cardinal.mk_range_le).trans ?_
  rw [Cardinal.mk_fintype]
  simp [Fintype.card_prod]

lemma core_bound
    (hstar : ∀ x : MvPolynomial (Fin s) K, ∃ a : Fin p → MvPolynomial (Fin d) K,
      ∀ v : M, x • v = ∑ c, φ (a c) • (rt c • v)) :
    ∃ E : ℕ, ∀ (r : ℕ) (part : Fin s → Fin r) (lam : Fin r → ℕ),
      Module.rank K (filt (K := K) part m lam) ≤
        ((p * l * E ^ d * (1 + ∑ i, lam i) ^ d : ℕ) : Cardinal) := by
  obtain ⟨e1, he1⟩ := exists_e1 φ rt m hstar
  have h0 : ∀ j, ∃ e, m j ∈ WW φ rt m e := by
    intro j
    have := good_of_star φ rt m hstar 1 j
    simpa using this
  choose e0f he0f using h0
  set e0 := Finset.univ.sup e0f with he0def
  have he0 : ∀ j, m j ∈ WW φ rt m e0 := fun j =>
    WW_mono φ rt m (Finset.le_sup (f := e0f) (Finset.mem_univ j)) (he0f j)
  refine ⟨e0 + e1 + 1, fun r part lam => ?_⟩
  set n := ∑ i, lam i with hn
  have hsub : filt (K := K) part m lam ≤ WW φ rt m (e0 + n * e1) := by
    apply Submodule.span_le.2
    rintro v ⟨j, a, ha, rfl⟩
    have hsum : ∑ k, a k ≤ n := by
      calc ∑ k, a k = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => part k = i), a k :=
            (Finset.sum_fiberwise Finset.univ part (fun k => a k)).symm
        _ ≤ n := Finset.sum_le_sum (fun i _ => ha i)
    exact WW_mono φ rt m (by nlinarith) (monW φ rt m he0 he1 a j)
  refine (Submodule.rank_mono hsub).trans ((rank_WW_le φ rt m _).trans ?_)
  rw [Nat.cast_le]
  have h1 : e0 + n * e1 + 1 ≤ (e0 + e1 + 1) * (1 + n) := by nlinarith
  calc (e0 + n * e1 + 1) ^ d * (p * l) ≤ ((e0 + e1 + 1) * (1 + n)) ^ d * (p * l) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 d)
    _ = p * l * (e0 + e1 + 1) ^ d * (1 + n) ^ d := by rw [mul_pow]; ring

end core


lemma mo392026_dim_ge {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R)
    (hf : Function.Injective f) (hi : f.IsIntegral) (d : ℕ) (hA : ringKrullDim A = d) :
    (d : WithBot ℕ∞) ≤ ringKrullDim R := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A R := ⟨hi⟩
  have hd : (d : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum A) := hA.symm.le
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hd
  obtain ⟨P, -, hP, hPo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
    (⊥ : Ideal R) (by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have hx' : f x = 0 := hx
      have : x = 0 := hf (by rw [hx', map_zero])
      simp [this])
  have : P.IsPrime := hP
  have : P.LiesOver l.head.asIdeal := ⟨hPo.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  calc (d : WithBot ℕ∞) = L.length := by rw [hL, hl]
    _ ≤ Order.krullDim (PrimeSpectrum R) := Order.LTSeries.length_le_krullDim L


lemma mo392026_gens {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (hf : f.Finite) :
    ∃ (p : ℕ) (rr : Fin p → R), ∀ x : R, ∃ a : Fin p → A, x = ∑ c, f (a c) * rr c := by
  let := f.toAlgebra
  have : Module.Finite A R := hf
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A R
  refine ⟨n, fun c => g (fun j => if c = j then 1 else 0), fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hg x
  refine ⟨a, ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ g a]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Algebra.smul_def]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_392026.main := by
  intro K _ s r part M _ _ _ _ l m hspan
  by_cases hM : Subsingleton M
  · refine ⟨0, fun lam e _ => ?_⟩
    have : Subsingleton (filt (K := K) part m lam) := inferInstance
    simp [rank_subsingleton']
  have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
  have hfin : Module.Finite (MvPolynomial (Fin s) K) M :=
    Module.finite_def.mpr (hspan ▸ Submodule.fg_span (Set.finite_range m))
  set I : Ideal (MvPolynomial (Fin s) K) := Module.annihilator (MvPolynomial (Fin s) K) M with hI
  have hnR : Nontrivial (MvPolynomial (Fin s) K ⧸ I) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro h
    have h1 : (1 : MvPolynomial (Fin s) K) ∈ I := by rw [h]; exact Submodule.mem_top
    have h2 := Module.mem_annihilator.mp h1
    apply hM
    refine ⟨fun x y => ?_⟩
    rw [← one_smul (MvPolynomial (Fin s) K) x, ← one_smul (MvPolynomial (Fin s) K) y, h2 x, h2 y]
  have hft : Algebra.FiniteType K (MvPolynomial (Fin s) K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K (MvPolynomial (Fin s) K ⧸ I)
  have hint : (g : MvPolynomial (Fin d) K →+* (MvPolynomial (Fin s) K ⧸ I)).IsIntegral :=
    RingHom.Finite.to_isIntegral hgfin
  have hdim : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin s) K ⧸ I) :=
    mo392026_dim_ge (g : MvPolynomial (Fin d) K →+* (MvPolynomial (Fin s) K ⧸ I)) hginj hint d (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp)
  have hsup : Module.supportDim (MvPolynomial (Fin s) K) M
      = ringKrullDim (MvPolynomial (Fin s) K ⧸ I) :=
    Module.supportDim_eq_ringKrullDim_quotient_annihilator _ _
  -- lifts of the images of the variables
  choose y hy using fun t : Fin d => Ideal.Quotient.mk_surjective (g (MvPolynomial.X t))
  set φ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin s) K := MvPolynomial.aeval y with hφ
  have hcomp : (Ideal.Quotient.mkₐ K I).comp φ = g := by
    apply MvPolynomial.algHom_ext
    intro t
    simp [hφ, hy t]
  have hmk : ∀ a, Ideal.Quotient.mk I (φ a) = g a := fun a => by
    have := congrArg (fun h => h a) hcomp
    simpa using this
  obtain ⟨p, rr, hrr⟩ : ∃ (p : ℕ) (rr : Fin p → MvPolynomial (Fin s) K ⧸ I),
      ∀ x : MvPolynomial (Fin s) K ⧸ I, ∃ a : Fin p → MvPolynomial (Fin d) K,
        x = ∑ c, g (a c) * rr c := by
    exact mo392026_gens (g : MvPolynomial (Fin d) K →+* (MvPolynomial (Fin s) K ⧸ I)) hgfin
  choose rt hrt using fun c => Ideal.Quotient.mk_surjective (rr c)
  have hstar : ∀ x : MvPolynomial (Fin s) K, ∃ a : Fin p → MvPolynomial (Fin d) K,
      ∀ v : M, x • v = ∑ c, φ (a c) • (rt c • v) := by
    intro x
    obtain ⟨a, ha⟩ := hrr (Ideal.Quotient.mk I x)
    refine ⟨a, fun v => ?_⟩
    have h1 : x - ∑ c, φ (a c) * rt c ∈ I := by
      rw [← Ideal.Quotient.eq, ha, map_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [map_mul, hmk, hrt]
    have h2 := Module.mem_annihilator.mp h1 v
    rw [sub_smul, sub_eq_zero] at h2
    rw [h2, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [mul_smul]
  obtain ⟨E, hE⟩ := core_bound φ rt m hstar
  refine ⟨p * l * E ^ d, fun lam e hle => ?_⟩
  have hde : d ≤ e := by
    have := hdim.trans (hsup ▸ hle)
    exact_mod_cast this
  refine (hE r part lam).trans ?_
  rw [Nat.cast_le]
  have : (1 + ∑ i, lam i) ^ d ≤ (1 + ∑ i, lam i) ^ e :=
    Nat.pow_le_pow_right (by omega) hde
  calc p * l * E ^ d * (1 + ∑ i, lam i) ^ d ≤ p * l * E ^ d * (1 + ∑ i, lam i) ^ e :=
        Nat.mul_le_mul_left _ this
