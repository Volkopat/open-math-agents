import Mathlib

/-!
# Hormander's spaces E'_alpha equal the real interpolation space (E_0, E_1)_{alpha, infinity}
Source: https://mathoverflow.net/questions/344266

Setting: E_1 is continuously and injectively embedded (by `ι`) into E_0, both Banach spaces.
`θ` is a strictly increasing sequence with θ 0 = 1, θ (j+1) / θ j bounded, and (as is implicit in
Hormander's setting, and necessary since otherwise `E'_α ⊆ E_1`) θ j → ∞.
Δ_j = θ (j+1) - θ j.

* `InHormander ι θ α u M`: u has a decomposition u = ∑ Δ_j u_j in E_0 with u_j ∈ E_1,
  ‖u_j‖_0 ≤ M θ_j^(-α-1) and ‖u_j‖_1 ≤ M θ_j^(-α).  (So `‖u‖'_α ≤ M`.)
* `K ι t u` is the K-functional `inf {‖a‖_0 + t ‖b‖_1 : u = a + b}`.
  The interpolation norm of u is `sup_t t^(-α) K(t,u)`, so `∀ t > 0, K t u ≤ N t^α` says that
  `‖u‖_{(E_0,E_1)_{α,∞}} ≤ N`.

Claim (the converse embedding the asker could not prove, together with the easy one): the two spaces
coincide with equivalent norms: there is C ≥ 1 (depending only on α, the ratio bound of θ, and ‖ι‖) with
`‖u‖_{(E_0,E_1)_{α,∞}} ≤ C ‖u‖'_α` and `‖u‖'_α ≤ C ‖u‖_{(E_0,E_1)_{α,∞}}` (for N > 0; the case N = 0
only concerns u = 0).  In particular E'_α does not depend on the choice of θ.
The proof is the classical one (telescoping the near-optimal decompositions along a lacunary subsequence of θ).
-/

namespace OMA.S_mo_344266

/-- The K-functional of the couple `(E₀, E₁)` with `E₁ ↪ E₀` via `ι`. -/
noncomputable def K {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀) (t : ℝ) (u : E₀) : ℝ :=
  sInf {x : ℝ | ∃ (a : E₀) (b : E₁), u = a + ι b ∧ x = ‖a‖ + t * ‖b‖}

/-- Hormander's condition: `u ∈ E'_α` with constant `M`. -/
def InHormander {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀) (θ : ℕ → ℝ) (α : ℝ)
    (u : E₀) (M : ℝ) : Prop :=
  ∃ v : ℕ → E₁, HasSum (fun j => (θ (j + 1) - θ j) • ι (v j)) u ∧
    ∀ j, ‖ι (v j)‖ ≤ M * θ j ^ (-α - 1) ∧ ‖v j‖ ≤ M * θ j ^ (-α)

theorem main : ∀ (E₀ E₁ : Type) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    (ι : E₁ →L[ℝ] E₀), Function.Injective ι →
    ∀ (θ : ℕ → ℝ), θ 0 = 1 → StrictMono θ → (∃ r : ℝ, ∀ j, θ (j + 1) ≤ r * θ j) →
    Filter.Tendsto θ Filter.atTop Filter.atTop →
    ∀ α : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : E₀,
      (∀ M : ℝ, 0 ≤ M → InHormander ι θ α u M → ∀ t : ℝ, 0 < t → K ι t u ≤ C * M * t ^ α) ∧
      (∀ N : ℝ, 0 < N → (∀ t : ℝ, 0 < t → K ι t u ≤ N * t ^ α) → InHormander ι θ α u (C * N)) := by
  sorry

end OMA.S_mo_344266
