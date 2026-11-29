import Mathlib

namespace OMA.S_mo_361515

theorem main :
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (φ : ℕ → ℕ → V →L[ℝ] ℝ),
      ((∀ i : ℕ, ∃ f : V, ∀ n : ℕ, ∃ j : ℕ, (n : ℝ) < |φ i j f|) ↔
        (∃ f : V, ∀ i : ℕ, ∀ n : ℕ, ∃ j : ℕ, (n : ℝ) < |φ i j f|)) := by
  sorry

end OMA.S_mo_361515
