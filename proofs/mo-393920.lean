import OMAStatements.S_mo_393920

open OMA.S_mo_393920

theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun p : G × G => f (p.1⁻¹ * p.2)
    fun_prop
  · intro G _ _ _ _
    have hT : Continuous fun g : G => (⟨fun x => g⁻¹ * x, by fun_prop⟩ : C(G, G)) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      show Continuous fun p : G × G => p.1⁻¹ * p.2
      fun_prop
    have h := Continuous.compCM (g := fun p : G × C(G, ℂ) => p.2)
      (f := fun p : G × C(G, ℂ) => (⟨fun x => p.1⁻¹ * x, by fun_prop⟩ : C(G, G)))
      continuous_snd (hT.comp continuous_fst)
    exact h
