import OMAStatements.S_mo_228811
import Mathlib


open scoped BigOperators
open OMA.S_mo_228811

theorem OMA.solution : type_of% @OMA.S_mo_228811.main := by
  intro α R _ _ _ π1 X
  constructor
  · let e : Equiv.Perm α ≃ Equiv.Perm α :=
      { toFun := fun π => π * π1
        invFun := fun σ => σ * π1⁻¹
        left_inv := by intro π; group
        right_inv := by intro σ; group }
    have hsum : (∑ π : Equiv.Perm α, X ^ numCycles (π * π1)) =
        ∑ σ : Equiv.Perm α, X ^ numCycles σ := by
      simpa [e] using (Equiv.sum_comp e (fun σ : Equiv.Perm α => X ^ numCycles σ))
    have hmap : ∀ s : Multiset ℕ, (s.map (fun _ : ℕ => X)).prod = X ^ s.card := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · simp
      · intro a s ih
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, pow_succ]
        ring
    calc
      generalizedCycleIndex (α := α) (R := R) (M := Fin 1)
          (fun _ : Fin 1 => π1) (fun _ => X)
          = ∑ π : Equiv.Perm α, X ^ numCycles (π * π1) := by
            simp [generalizedCycleIndex]
      _ = ∑ σ : Equiv.Perm α, X ^ numCycles σ := hsum
      _ = cycleIndexEval (α := α) (R := R) (fun _ : ℕ => X) := by
            simp only [cycleIndexEval, numCycles]
            apply Finset.sum_congr rfl
            intro σ _
            exact (hmap σ.cycleType).symm
  · intro π2 c1 c2
    constructor
    · intro a b h
      apply Subtype.ext
      have h1 : a.1 * π1 = b.1 * π1 := by
        have := congrArg (fun x => x.1.1) h
        simpa [factorMap] using this
      calc
        a.1 = (a.1 * π1) * π1⁻¹ := by group
        _ = (b.1 * π1) * π1⁻¹ := by rw [h1]
        _ = b.1 := by group
    · intro y
      let x : {π : Equiv.Perm α // numCycles (π * π1) = c1 ∧ numCycles (π * π2) = c2} :=
        ⟨y.1.1 * π1⁻¹, by
          constructor
          · have h : (y.1.1 * π1⁻¹) * π1 = y.1.1 := by group
            rw [h, y.2.1]
          · have hrel : y.1.1⁻¹ * y.1.2 = π1⁻¹ * π2 := y.2.2.2
            have h : (y.1.1 * π1⁻¹) * π2 = y.1.2 := by
              calc
                (y.1.1 * π1⁻¹) * π2 = y.1.1 * (π1⁻¹ * π2) := by group
                _ = y.1.1 * (y.1.1⁻¹ * y.1.2) := by rw [hrel]
                _ = y.1.2 := by group
            rw [h, y.2.2.1]
        ⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change (y.1.1 * π1⁻¹) * π1 = y.1.1
        group
      · change (y.1.1 * π1⁻¹) * π2 = y.1.2
        have hrel : y.1.1⁻¹ * y.1.2 = π1⁻¹ * π2 := y.2.2.2
        calc
          (y.1.1 * π1⁻¹) * π2 = y.1.1 * (π1⁻¹ * π2) := by group
          _ = y.1.1 * (y.1.1⁻¹ * y.1.2) := by rw [hrel]
          _ = y.1.2 := by group
