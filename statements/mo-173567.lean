import Mathlib

namespace OMA.S_mo_173567

/-- `HasMaximalInterval v x a b` says that the maximal interval of existence for the
solution of `γ' = v ∘ γ` with initial condition `γ 0 = x` is exactly `(a, b)`. -/
def HasMaximalInterval (v : ℝ → ℝ) (x a b : ℝ) : Prop :=
  (∃ γ : ℝ → ℝ, IsIntegralCurveOn γ (fun _ => v) (Set.Ioo a b) ∧ γ 0 = x) ∧
    ∀ (c d : ℝ) (γ : ℝ → ℝ),
      IsIntegralCurveOn γ (fun _ => v) (Set.Ioo c d) →
        0 ∈ Set.Ioo c d → γ 0 = x → Set.Ioo c d ⊆ Set.Ioo a b

/-- The open set `{(x,t) : |t| < exp(-x^2)}` is not the domain of the flow of any
smooth vector field on `ℝ`. -/
theorem main :
    ¬ ∃ v : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧
        ∀ x : ℝ,
          HasMaximalInterval v x
            (-(Real.exp (-(x ^ 2))))
            (Real.exp (-(x ^ 2))) := by
  sorry

end OMA.S_mo_173567
