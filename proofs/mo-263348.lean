import OMAStatements.S_mo_263348
import Mathlib

open CategoryTheory Opposite
open OMA.S_mo_263348

theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  let AY := A.op ⋙ yoneda.obj (A.obj X)
  let α : yoneda.obj X ⟶ AY :=
    (yonedaEquiv (X := X) (F := AY)).symm (𝟙 (A.obj X))
  let η : F ⟶ AY := e.hom ≫ α
  refine ⟨η, ?_⟩
  intro G
  let E1 := yonedaEquiv (X := A.obj X) (F := G)
  let E2 := yonedaEquiv (X := X) (F := A.op ⋙ G)
  let T := fun φ : yoneda.obj (A.obj X) ⟶ G => α ≫ Functor.whiskerLeft A.op φ
  have hα : α.app (op X) (𝟙 X) = 𝟙 (A.obj X) := by
    have hα' : yonedaEquiv (X := X) (F := AY) α = 𝟙 (A.obj X) := by
      dsimp [α]
      apply Equiv.apply_symm_apply
    exact hα'
  have hM : ∀ φ : yoneda.obj (A.obj X) ⟶ G, E2 (T φ) = E1 φ := by
    intro φ
    change φ.app (op (A.obj X)) (α.app (op X) (𝟙 X)) =
      φ.app (op (A.obj X)) (𝟙 (A.obj X))
    rw [hα]
  have hT : Function.Bijective T := by
    constructor
    · intro φ ψ h
      have hE : E2 (T φ) = E2 (T ψ) := congrArg E2 h
      rw [hM φ, hM ψ] at hE
      exact E1.injective hE
    · intro ψ
      refine ⟨E1.symm (E2 ψ), ?_⟩
      apply E2.injective
      rw [hM]
      exact E1.apply_symm_apply (E2 ψ)
  have hLeft : Function.Bijective (fun ψ : yoneda.obj X ⟶ A.op ⋙ G => e.hom ≫ ψ) := by
    constructor
    · intro ψ1 ψ2 h
      have h' := congrArg (fun θ => e.inv ≫ θ) h
      simpa [← Category.assoc, e.inv_hom_id] using h'
    · intro θ
      refine ⟨e.inv ≫ θ, ?_⟩
      simpa [← Category.assoc, e.hom_inv_id]
  have hEq : (fun φ : yoneda.obj (A.obj X) ⟶ G => η ≫ Functor.whiskerLeft A.op φ)
      = fun φ => e.hom ≫ T φ := by
    funext φ
    simp [η, T, Category.assoc]
  rw [hEq]
  constructor
  · intro φ ψ h
    have h' : T φ = T ψ := hLeft.1 h
    exact hT.1 h'
  · intro θ
    rcases hLeft.2 θ with ⟨ψ, hψ⟩
    rcases hT.2 ψ with ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    calc
      e.hom ≫ T φ = e.hom ≫ ψ := by rw [hφ]
      _ = θ := hψ
