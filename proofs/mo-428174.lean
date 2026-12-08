import OMAStatements.S_mo_428174

open OMA.S_mo_428174

open scoped NumberField

theorem mo428174_key {K : Type} [Field K] {m n d : ℕ} (v : Fin n → (Fin m → K))
    (a : Fin n → Fin d → K) (c : Fin n × Fin d → ℤ) :
    ∑ p : Fin n × Fin d, c p • (a p.1 p.2 • v p.1) =
      ∑ i, (∑ j, c (i, j) • a i j) • v i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n I v hv a ha
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [mo428174_key] at hg
    have h1 := Fintype.linearIndependent_iff.mp hv
    have h2 : ∀ i, (∑ j, g (i, j) • a i j) = 0 := by
      intro i
      have := h1 (fun i => ((∑ j, g (i, j) • a i j : K) : K)) ?_ i
      · simpa using this
      · simpa using hg
    rintro ⟨i, j⟩
    have := Fintype.linearIndependent_iff.mp (ha i).1 (fun j => g (i, j)) (h2 i) j
    simpa using this
  · ext w
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => ∑ j, c (i, j) • a i j, fun i => ?_, ?_⟩
      · have hx : (∑ j, c (i, j) • a i j) ∈ (Submodule.span ℤ (Set.range (a i)) : Set K) :=
          Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        rw [(ha i).2] at hx
        exact hx
      · exact mo428174_key v a c
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∀ i, ∃ c : Fin (Module.finrank ℚ K) → ℤ, ∑ j, c j • a i j = x i := by
        intro i
        have : x i ∈ (Submodule.span ℤ (Set.range (a i)) : Set K) := by
          rw [(ha i).2]; exact hx i
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp this
      choose c hc using hx'
      refine ⟨fun p => c p.1 p.2, ?_⟩
      rw [mo428174_key]
      exact Finset.sum_congr rfl (fun i _ => by rw [hc i])
