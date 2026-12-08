import OMAStatements.S_mo_296768

open OMA.S_mo_296768

theorem flat_rel {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (u : K) (hu : Module.Flat R (Algebra.adjoin R {u})) (a b : R)
    (hb : b ≠ 0) (h : algebraMap R K a = u * algebraMap R K b) :
    ∃ (n : ℕ) (j : ℕ → R), (∀ k, ∃ r : R, algebraMap R K (j k) * u = algebraMap R K r) ∧
      ∑ k ∈ Finset.range (n + 1), algebraMap R K (j k) * u ^ k = 1 := by
  classical
  have hb' : algebraMap R K b ≠ 0 := by
    intro h0
    exact hb ((IsFractionRing.injective R K) (by simpa using h0))
  let x : Fin 2 → Algebra.adjoin R {u} := ![1, ⟨u, Algebra.self_mem_adjoin_singleton R u⟩]
  let f : Fin 2 → R := ![a, -b]
  have hrel : ∑ i, f i • x i = 0 := by
    apply Subtype.ext
    simp [x, f, Fin.sum_univ_two, Algebra.smul_def, h]
    ring
  obtain ⟨k, A, y, hx, hA⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have hy : ∀ i, ∃ p : Polynomial R, Polynomial.aeval u p = (y i : K) := by
    intro i
    have h0 : (y i : K) ∈ (Polynomial.aeval (R := R) u).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (y i).2
    obtain ⟨p, hp⟩ := h0
    exact ⟨p, hp⟩
  choose p hp using hy
  have h1 : (1 : K) = ∑ i, algebraMap R K (A 0 i) * Polynomial.aeval u (p i) := by
    have := congrArg (fun z : Algebra.adjoin R {u} => (z : K)) (hx 0)
    simpa [x, Algebra.smul_def, hp] using this
  have h2 : ∀ i, algebraMap R K (A 0 i) * u = algebraMap R K (A 1 i) := by
    intro i
    have := hA i
    simp [Fin.sum_univ_two, f] at this
    have h3 : a * A 0 i = b * A 1 i := by linear_combination this
    have h4 : algebraMap R K a * algebraMap R K (A 0 i) = algebraMap R K b * algebraMap R K (A 1 i) := by
      rw [← map_mul, ← map_mul, h3]
    rw [h] at h4
    apply mul_left_cancel₀ hb'
    linear_combination h4
  set N : ℕ := (Finset.univ.sup fun i => (p i).natDegree) with hN
  have hdeg : ∀ i, (p i).natDegree < N + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  refine ⟨N, fun m => ∑ i, A 0 i * (p i).coeff m, ?_, ?_⟩
  · intro m
    refine ⟨∑ i, A 1 i * (p i).coeff m, ?_⟩
    simp only [map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h2 i]; ring
  · rw [h1]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_eq_sum_range' (hdeg i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Algebra.smul_def]; ring

theorem integral_step {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (n : ℕ) (c : ℕ → R) (u v : K) (huv : u * v = 1)
    (hsum : ∑ k ∈ Finset.range (n + 1), algebraMap R K (c k) * v ^ k = 1) :
    IsIntegral R (algebraMap R K (1 - c 0) * u) := by
  classical
  by_cases h0 : 1 - c 0 = 0
  · rw [h0, map_zero, zero_mul]; exact isIntegral_zero
  let q : Polynomial R := (∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ (n - k))
    - Polynomial.X ^ n
  have hq0 : Polynomial.aeval u q = 0 := by
    have key : ∑ k ∈ Finset.range (n + 1), algebraMap R K (c k) * u ^ (n - k) = u ^ n := by
      calc ∑ k ∈ Finset.range (n + 1), algebraMap R K (c k) * u ^ (n - k)
          = u ^ n * ∑ k ∈ Finset.range (n + 1), algebraMap R K (c k) * v ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add]; congr 1; omega
            have h1 : u ^ k * v ^ k = 1 := by rw [← mul_pow, huv, one_pow]
            calc algebraMap R K (c k) * u ^ (n - k)
                = algebraMap R K (c k) * u ^ (n - k) * (u ^ k * v ^ k) := by rw [h1, mul_one]
              _ = u ^ n * (algebraMap R K (c k) * v ^ k) := by rw [this]; ring
        _ = u ^ n := by rw [hsum, mul_one]
    simp only [q, map_sub, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    rw [key]; ring
  have hdeg : q.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le_of_le (m := n) (n := n) ?_ ?_).trans (by simp)
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    · simp
  have hcoef : q.coeff n = c 0 - 1 := by
    simp only [q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : ¬ (n = n - k) := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  have hne : q.coeff n ≠ 0 := by
    rw [hcoef]; intro h; apply h0; linear_combination -h
  have hnd : q.natDegree = n := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hne)
  have hlc : q.leadingCoeff = c 0 - 1 := by
    rw [Polynomial.leadingCoeff, hnd, hcoef]
  have := isIntegral_leadingCoeff_smul q u hq0
  rw [hlc, Algebra.smul_def] at this
  have h2 := this.neg
  have e : -(algebraMap R K (c 0 - 1) * u) = algebraMap R K (1 - c 0) * u := by
    rw [map_sub, map_sub, map_one]; ring
  rwa [e] at h2

theorem ch_general {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (J : Ideal R) (c : R) (y : M) (hy : ∀ r : R, r • y = 0 → r = 0)
    (hrange : LinearMap.range (c • (LinearMap.id : Module.End R M)) ≤ J • (⊤ : Submodule R M)) :
    ∃ N : ℕ, c ^ N ∈ J := by
  classical
  obtain ⟨p, hpm, -, hpc, hp0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R
      (c • (LinearMap.id : Module.End R M)) J hrange
  have hf : (c • (LinearMap.id : Module.End R M)) = algebraMap R (Module.End R M) c := by
    rw [Module.algebraMap_end_eq_smul_id]
  rw [hf, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hp0
  have h1 : p.eval c = 0 := by
    apply hy
    have := congrArg (fun g : Module.End R M => g y) hp0
    simpa [Module.algebraMap_end_eq_smul_id] using this
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, one_mul] at h1
  have h2 : c ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * c ^ i := by
    linear_combination h1
  rw [h2]
  refine J.neg_mem (Ideal.sum_mem _ fun i hi => ?_)
  have hi' : i < p.natDegree := Finset.mem_range.mp hi
  have : p.coeff i ∈ J := by
    refine Ideal.pow_le_self (n := p.natDegree - i) (by omega) (hpc i)
  exact J.mul_mem_right _ this

theorem ch_step {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (x : K) (hx : IsIntegral R x) (J : Ideal R) (c : R)
    (hc : ∀ q ∈ Algebra.adjoin R {x}, ∃ (m : ℕ) (j : ℕ → R) (z : ℕ → K),
      (∀ k, j k ∈ J) ∧ (∀ k, z k ∈ Algebra.adjoin R {x}) ∧
      algebraMap R K c * q = ∑ k ∈ Finset.range m, algebraMap R K (j k) * z k) :
    ∃ N : ℕ, c ^ N ∈ J := by
  classical
  have hfg : (Algebra.adjoin R {x}).toSubmodule.FG := hx.fg_adjoin_singleton
  have : Module.Finite R (Algebra.adjoin R {x}) := by
    rw [Module.finite_def]
    exact (Submodule.fg_top _).mpr hfg
  refine ch_general J c (1 : Algebra.adjoin R {x}) ?_ ?_
  · intro r hr
    have := congrArg (fun z : Algebra.adjoin R {x} => (z : K)) hr
    simp only [Algebra.smul_def] at this
    exact (IsFractionRing.injective R K) (by simpa using this)
  · rintro _ ⟨q, rfl⟩
    obtain ⟨m, j, z, hj, hz, heq⟩ := hc q q.2
    have : (c • (LinearMap.id : Module.End R (Algebra.adjoin R {x}))) q =
        ∑ k ∈ Finset.range m, j k • (⟨z k, hz k⟩ : Algebra.adjoin R {x}) := by
      apply Subtype.ext
      show ((c • q : Algebra.adjoin R {x}) : K) = _
      rw [Subalgebra.coe_smul]
      simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def]
      exact heq
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hj k) Submodule.mem_top

theorem key {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hflat : ∀ u : K, Module.Flat R (Algebra.adjoin R {u})) (a b : R)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c c' : R, c + c' = 1 ∧ (∃ d, c * a = b * d) ∧ ∃ d', c' * b = a * d' := by
  classical
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have ha' : algebraMap R K a ≠ 0 := fun h => ha (hinj (by simpa using h))
  have hb' : algebraMap R K b ≠ 0 := fun h => hb (hinj (by simpa using h))
  set u : K := algebraMap R K a / algebraMap R K b with hu
  set v : K := algebraMap R K b / algebraMap R K a with hv
  have huv : u * v = 1 := by rw [hu, hv]; field_simp
  have h1 : algebraMap R K a = u * algebraMap R K b := by rw [hu]; field_simp
  have h2 : algebraMap R K b = v * algebraMap R K a := by rw [hv]; field_simp
  obtain ⟨n, j, hjR, hjs⟩ := flat_rel u (hflat u) a b hb h1
  obtain ⟨n', j', hj'R, hj's⟩ := flat_rel v (hflat v) b a ha h2
  have hJ : ∀ k, ∃ d, j k * a = b * d := by
    intro k
    obtain ⟨r, hr⟩ := hjR k
    refine ⟨r, hinj ?_⟩
    rw [map_mul, map_mul, h1]
    have : algebraMap R K (j k) * u * algebraMap R K b = algebraMap R K r * algebraMap R K b := by
      rw [hr]
    linear_combination this
  have hJ' : ∀ k, ∃ d, j' k * b = a * d := by
    intro k
    obtain ⟨r, hr⟩ := hj'R k
    refine ⟨r, hinj ?_⟩
    rw [map_mul, map_mul, h2]
    have : algebraMap R K (j' k) * v * algebraMap R K a = algebraMap R K r * algebraMap R K a := by
      rw [hr]
    linear_combination this
  let J : Ideal R :=
    { carrier := {c | ∃ d, c * a = b * d}
      add_mem' := by
        rintro c₁ c₂ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
        exact ⟨d₁ + d₂, by linear_combination h₁ + h₂⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r c ⟨d, h⟩
        exact ⟨r * d, by simp only [smul_eq_mul]; linear_combination r * h⟩ }
  set s : R := 1 - j' 0 with hs
  have hx : IsIntegral R (algebraMap R K s * u) := integral_step n' j' u v huv hj's
  obtain ⟨N, hN⟩ := ch_step (algebraMap R K s * u) hx J (s ^ n) (by
    intro q hq
    refine ⟨n + 1, j, fun k => algebraMap R K s ^ (n - k) * (algebraMap R K s * u) ^ k * q,
      fun k => hJ k, fun k => ?_, ?_⟩
    · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) _)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R _) _)) hq
    · calc algebraMap R K (s ^ n) * q
          = (∑ k ∈ Finset.range (n + 1), algebraMap R K (j k) * u ^ k) *
              (algebraMap R K (s ^ n) * q) := by rw [hjs, one_mul]
        _ = ∑ k ∈ Finset.range (n + 1), algebraMap R K (j k) *
              (algebraMap R K s ^ (n - k) * (algebraMap R K s * u) ^ k * q) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have : algebraMap R K s ^ n = algebraMap R K s ^ (n - k) * algebraMap R K s ^ k := by
              rw [← pow_add]; congr 1; omega
            rw [map_pow, this, mul_pow]
            ring)
  obtain ⟨d, hd⟩ := hN
  refine ⟨(s ^ n) ^ N, 1 - (s ^ n) ^ N, by ring, ⟨d, hd⟩, ?_⟩
  obtain ⟨d0, hd0⟩ := hJ' 0
  have hdvd : (1 - s) ∣ 1 - (s ^ n) ^ N := by
    have := sub_dvd_pow_sub_pow 1 s (n * N)
    rwa [one_pow, pow_mul] at this
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨d0 * w, ?_⟩
  have h1s : 1 - s = j' 0 := by rw [hs]; ring
  rw [hw, h1s]
  linear_combination w * hd0

theorem loc_unit {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] (s : P.primeCompl) :
    IsUnit (IsLocalization.mk' (Localization.AtPrime P) (1 : R) s) := by
  refine IsUnit.of_mul_eq_one (algebraMap R (Localization.AtPrime P) s) ?_
  rw [mul_comm, IsLocalization.mk'_spec' (Localization.AtPrime P) (1 : R) s, map_one]

theorem loc_dvd {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] (a b : R)
    (s t : P.primeCompl) :
    IsLocalization.mk' (Localization.AtPrime P) a s ∣ IsLocalization.mk' (Localization.AtPrime P) b t ↔
      algebraMap R (Localization.AtPrime P) a ∣ algebraMap R (Localization.AtPrime P) b := by
  rw [IsLocalization.mk'_eq_mul_mk'_one (S := Localization.AtPrime P) a s,
    IsLocalization.mk'_eq_mul_mk'_one (S := Localization.AtPrime P) b t,
    (loc_unit P s).mul_right_dvd, (loc_unit P t).dvd_mul_right]

theorem loc_total {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (hflat : ∀ u : K, Module.Flat R (Algebra.adjoin R {u}))
    (P : Ideal R) [P.IsPrime] (a b : R) :
    algebraMap R (Localization.AtPrime P) a ∣ algebraMap R (Localization.AtPrime P) b ∨
      algebraMap R (Localization.AtPrime P) b ∣ algebraMap R (Localization.AtPrime P) a := by
  by_cases ha : a = 0
  · right; simp [ha]
  by_cases hb : b = 0
  · left; simp [hb]
  obtain ⟨c, c', hcc, ⟨d, hd⟩, ⟨d', hd'⟩⟩ := key hflat a b ha hb
  by_cases hc : c ∈ P.primeCompl
  · right
    have hu : IsUnit (algebraMap R (Localization.AtPrime P) c) :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨c, hc⟩ : P.primeCompl)
    rw [← hu.dvd_mul_left, ← map_mul, hd, map_mul]
    exact dvd_mul_right _ _
  · left
    have hcP : c ∈ P := by simpa [Ideal.primeCompl] using hc
    have hc'P : c' ∈ P.primeCompl := by
      intro hc'
      exact (Ideal.IsPrime.ne_top ‹P.IsPrime›)
        (P.eq_top_iff_one.mpr (hcc ▸ P.add_mem hcP hc'))
    have hu : IsUnit (algebraMap R (Localization.AtPrime P) c') :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨c', hc'P⟩ : P.primeCompl)
    rw [← hu.dvd_mul_left, ← map_mul, hd', map_mul]
    exact dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_296768.main := by
  intro R _ _ K _ _ _ hflat P _
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  simp only
  rw [loc_dvd, loc_dvd]
  exact loc_total hflat P a b
