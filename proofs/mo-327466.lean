import OMAStatements.S_mo_327466

open OMA.S_mo_327466

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  classical
  constructor
  · intro A G R a
    constructor
    · rintro ⟨t⟩ C hGC hC
      induction t with
      | ax ha => exact hGC ha
      | step hr _ ih => exact hC _ _ _ hr ih
    · intro h
      apply h {b | Nonempty (ProofTree G R b)}
      · intro b hb
        exact ⟨ProofTree.ax hb⟩
      · intro n p b hr hp
        exact ⟨ProofTree.step hr (fun i => Classical.choice (hp i))⟩
  · intro A G Op arity act a
    constructor
    · rintro ⟨e, rfl⟩
      induction e with
      | primitive g => exact ⟨ProofTree.ax g.property⟩
      | apply o es ih =>
          change Nonempty (ProofTree G (OperationRule act)
            (act o (fun i => (es i).value act)))
          exact ⟨ProofTree.step
            (OperationRule.intro o (fun i => (es i).value act))
            (fun i => Classical.choice (ih i))⟩
    · rintro ⟨t⟩
      induction t with
      | @ax b hb =>
          exact ⟨DefExpr.primitive ⟨b, hb⟩, rfl⟩
      | step hr _ ih =>
          cases hr with
          | intro o p =>
              choose e he using ih
              refine ⟨DefExpr.apply o e, ?_⟩
              change act o (fun i => (e i).value act) = act o p
              exact congrArg (act o) (funext he)
