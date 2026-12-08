import OMAStatements.S_mo_137738

open OMA.S_mo_137738

theorem mo137738_mem_pow_smul_top {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (J : Ideal R) (x : ι → R) :
    x ∈ J • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ J := by
  classical
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n _ i
      simpa using J.mul_mem_right (n i) hr
    · intro a b ha hb i
      exact J.add_mem (ha i) (hb i)
  · intro h
    have : x = ∑ i, x i • (Pi.single i (1 : R) : ι → R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem mo137738_key {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (a : R)
    (ha : a ∈ I) (hreg : ∀ x : R, x * a = 0 → x = 0) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ x : R, (∀ y ∈ I, x * y ∈ I ^ (n + 1)) → x ∈ I ^ n := by
  classical
  obtain ⟨S, hS⟩ := I.fg_of_isNoetherianRing
  set S' : Finset R := insert a S with hS'def
  have hSI : Ideal.span (S' : Set R) = I := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · rw [← hS]; exact Ideal.subset_span hz
    · rw [← hS]
      exact Ideal.span_mono (Finset.subset_insert _ _)
  let v : S' → R := fun s => (s : R)
  let φ : R →ₗ[R] (S' → R) := LinearMap.toSpanSingleton R (S' → R) v
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have h1 : (x - y) * a = 0 := by
      have := congrFun (sub_eq_zero.mpr hxy) ⟨a, Finset.mem_insert_self _ _⟩
      simpa [φ, v, sub_mul] using this
    exact sub_eq_zero.mp (hreg _ h1)
  let K : ℕ → Ideal R := fun n => (I ^ n • (⊤ : Submodule R (S' → R))).comap φ
  have hKmem : ∀ n x, x ∈ K n ↔ ∀ s ∈ S', x * s ∈ I ^ n := by
    intro n x
    simp only [K, Submodule.mem_comap]
    rw [mo137738_mem_pow_smul_top]
    constructor
    · intro h s hs
      simpa [φ, v] using h ⟨s, hs⟩
    · intro h i
      simpa [φ, v] using h i i.2
  have hKI : ∀ n, ∀ y ∈ K n, ∀ z ∈ I, y * z ∈ I ^ n := by
    intro n y hy z hz
    let T : Ideal R :=
      { carrier := {z | y * z ∈ I ^ n}
        add_mem' := by
          intro p q hp hq
          simp only [Set.mem_ofPred_eq, mul_add] at hp hq ⊢
          exact (I ^ n).add_mem hp hq
        zero_mem' := by simp
        smul_mem' := by
          intro c p hp
          simp only [Set.mem_ofPred_eq, smul_eq_mul] at hp ⊢
          rw [mul_left_comm]
          exact Ideal.mul_mem_left _ _ hp }
    have hle : Ideal.span (S' : Set R) ≤ T := by
      rw [Ideal.span_le]
      intro s hs
      exact (hKmem n y).mp hy s hs
    exact hle (hSI ▸ hz)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Submodule.span R {v})
  have hrange : Submodule.span R {v} = LinearMap.range φ := by
    simp [φ, LinearMap.span_singleton_eq_range]
  have hmap : ∀ n, I ^ n • (⊤ : Submodule R (S' → R)) ⊓ Submodule.span R {v} = Submodule.map φ (K n) := by
    intro n
    rw [hrange, Submodule.map_comap_eq, inf_comm]
  have hKrec : ∀ n ≥ k, K n = I ^ (n - k) • K k := by
    intro n hn
    have h1 := hk n hn
    rw [hmap, hmap, ← Submodule.map_smul''] at h1
    exact Submodule.map_injective_of_injective hφinj h1
  refine ⟨k, fun n hn x hx => ?_⟩
  have hxK : x ∈ K (n + 1) := by
    rw [hKmem]
    intro s hs
    exact hx s (hSI ▸ Ideal.subset_span hs)
  rw [hKrec (n + 1) (by omega)] at hxK
  have e : n + 1 - k = (n - k) + 1 := by omega
  rw [e, pow_succ', mul_smul, ← hKrec n hn] at hxK
  have hle : I • K n ≤ I ^ n := by
    rw [Submodule.smul_le]
    intro r hr s hs
    have := hKI n s hs r hr
    simpa [smul_eq_mul, mul_comm] using this
  exact hle hxK

theorem OMA.solution : type_of% @OMA.S_mo_137738.main := by
  intro K _ r I _ hne
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k, hk⟩ := mo137738_key I f hf (fun x hx => by
    rcases mul_eq_zero.mp hx with h | h
    · exact h
    · exact absurd h hf0)
  refine ⟨k, fun n hn => ?_⟩
  ext x
  rw [Submodule.mem_colon]
  constructor
  · intro h
    exact hk n hn x (fun y hy => by simpa [smul_eq_mul] using h y hy)
  · intro h y hy
    simp only [smul_eq_mul]
    rw [pow_succ']
    exact Ideal.mul_mem_mul hy h |> fun h' => by simpa [mul_comm] using h'
