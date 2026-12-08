import OMAStatements.S_mo_421756

open OMA.S_mo_421756

universe u

theorem mo421756_flat_sym (A : Type u) [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Projective A M] : Module.Flat A (SymmetricAlgebra A M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective A M)
  let i : SymmetricAlgebra A M →ₐ[A] SymmetricAlgebra A (M →₀ A) :=
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι A (M →₀ A)) ∘ₗ s)
  let r : SymmetricAlgebra A (M →₀ A) →ₐ[A] SymmetricAlgebra A M :=
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι A M) ∘ₗ Finsupp.linearCombination A (fun m : M => m))
  have hcomp : r.comp i = AlgHom.id A (SymmetricAlgebra A M) := by
    apply SymmetricAlgebra.algHom_ext
    ext m
    have h := congrArg (fun f => f m) hs
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    show r (i (SymmetricAlgebra.ι A M m)) = SymmetricAlgebra.ι A M m
    rw [show i (SymmetricAlgebra.ι A M m) = SymmetricAlgebra.ι A (M →₀ A) (s m) from
      SymmetricAlgebra.lift_ι_apply _ _]
    rw [show r (SymmetricAlgebra.ι A (M →₀ A) (s m)) = SymmetricAlgebra.ι A M
      (Finsupp.linearCombination A (fun m : M => m) (s m)) from SymmetricAlgebra.lift_ι_apply _ _]
    exact congrArg (SymmetricAlgebra.ι A M) h
  have : Module.Flat A (SymmetricAlgebra A (M →₀ A)) := inferInstance
  exact Module.Flat.of_retract i.toLinearMap r.toLinearMap (by
    ext x
    exact congrArg (fun f => f x) hcomp)

theorem OMA.solution : type_of% @OMA.S_mo_421756.main := by
  intro A _ _ M _ _ _
  constructor
  · intro hP
    refine ⟨SymmetricAlgebra A M, inferInstance, inferInstance, mo421756_flat_sym A M,
      fun B _ _ => SymmetricAlgebra.lift, ?_⟩
    intro B C _ _ _ _ g f
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp
  · rintro ⟨R, _, _, hF, φ, hnat⟩
    let _ : Module Aᵐᵒᵖ M := Module.compHom M (RingHom.fromOpposite (RingHom.id A)
      (fun x y => Commute.all x y))
    have : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    let ι : M →ₗ[A] R := (φ R _ _).symm (AlgHom.id A R)
    let ψ : R →ₐ[A] TrivSqZeroExt A M := φ (TrivSqZeroExt A M) _ _ (TrivSqZeroExt.inrHom A M)
    have h1 : ψ.toLinearMap ∘ₗ ι = TrivSqZeroExt.inrHom A M := by
      apply (φ (TrivSqZeroExt A M) _ _).injective
      rw [hnat R (TrivSqZeroExt A M) _ _ _ _ ψ ι]
      simp [ι, ψ]
    let r : R →ₗ[A] M := TrivSqZeroExt.sndHom A M ∘ₗ ψ.toLinearMap
    have h2 : r ∘ₗ ι = LinearMap.id := by
      ext m
      have h3 : ψ (ι m) = TrivSqZeroExt.inr m := congrArg (fun f => f m) h1
      show (ψ (ι m)).snd = m
      rw [h3]
      rfl
    have : Module.Flat A M := Module.Flat.of_retract ι r h2
    have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    exact Module.Flat.projective_of_finitePresentation
