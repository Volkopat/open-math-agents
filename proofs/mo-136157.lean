import OMAStatements.S_mo_136157

open OMA.S_mo_136157

theorem OMA.solution : type_of% @OMA.S_mo_136157.main := by
  classical
  intro H hnorm hspace T
  constructor
  · intro h v hv
    let S : Submodule ℂ H := orbitSpan T v
    let P : Submodule ℂ H := S.topologicalClosure
    have hSinv : ∀ x ∈ S, T x ∈ S := by
      intro x hx
      dsimp [S, orbitSpan] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem y hy =>
          rcases hy with ⟨n, rfl⟩
          apply Submodule.subset_span
          refine ⟨n + 1, ?_⟩
          change (T : H → H)^[n + 1] v = T ((T : H → H)^[n] v)
          rw [Function.iterate_succ_apply']
      | zero =>
          simp
      | add x y hx hy ihx ihy =>
          simpa using
            (Submodule.add_mem
              (Submodule.span ℂ (Set.range fun n : ℕ => (T : H → H)^[n] v)) ihx ihy)
      | smul a x hx ih =>
          simpa using
            (Submodule.smul_mem
              (Submodule.span ℂ (Set.range fun n : ℕ => (T : H → H)^[n] v)) a ih)
    have hPclosed : IsClosed (P : Set H) := by
      change IsClosed (closure (S : Set H))
      exact isClosed_closure
    have hPinv : ∀ x ∈ P, T x ∈ P := by
      intro x hx
      have hxcl : x ∈ closure (S : Set H) := by
        change x ∈ closure (S : Set H) at hx
        exact hx
      have hpre : (S : Set H) ⊆ (T : H → H) ⁻¹' closure (S : Set H) := by
        intro y hy
        exact subset_closure (hSinv y hy)
      have hxpre : x ∈ (T : H → H) ⁻¹' closure (S : Set H) :=
        closure_minimal hpre (isClosed_closure.preimage T.continuous) hxcl
      change T x ∈ closure (S : Set H)
      exact hxpre
    have hvS : v ∈ S := by
      dsimp [S, orbitSpan]
      exact Submodule.subset_span ⟨0, by simp⟩
    have hvP : v ∈ P := by
      change v ∈ closure (S : Set H)
      exact subset_closure hvS
    have hPne : P ≠ ⊥ := by
      intro hbot
      have hvbot : v ∈ (⊥ : Submodule ℂ H) := by
        simpa [hbot] using hvP
      have hvzero : v = 0 := by
        simpa using hvbot
      exact hv hvzero
    rcases h P hPclosed hPinv with hbot | htop
    · exact (hPne hbot).elim
    · simpa [P, S] using htop
  · intro hR P hPclosed hPinv
    by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ v : H, v ∈ P ∧ v ≠ 0 := by
        by_contra h
        apply hbot
        rw [Submodule.eq_bot_iff]
        intro x hx
        by_contra hx0
        exact h ⟨x, hx, hx0⟩
      rcases hex with ⟨v, hvP, hv0⟩
      let S : Submodule ℂ H := orbitSpan T v
      have hiter : ∀ n : ℕ, (T : H → H)^[n] v ∈ P := by
        intro n
        induction n with
        | zero =>
            simpa using hvP
        | succ n ih =>
            simpa [Function.iterate_succ_apply'] using hPinv ((T : H → H)^[n] v) ih
      have hspan : S ≤ P := by
        dsimp [S, orbitSpan]
        rw [Submodule.span_le]
        rintro y ⟨n, rfl⟩
        exact hiter n
      have hclsub : S.topologicalClosure ≤ P := by
        intro x hx
        change x ∈ closure (S : Set H) at hx
        have hsub : (S : Set H) ⊆ (P : Set H) := by
          intro y hy
          exact hspan hy
        exact closure_minimal hsub hPclosed hx
      have htop_le : (⊤ : Submodule ℂ H) ≤ P := by
        rw [← hR v hv0]
        simpa [S] using hclsub
      exact le_antisymm le_top htop_le
