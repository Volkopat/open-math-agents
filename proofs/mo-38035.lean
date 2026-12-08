import OMAStatements.S_mo_38035

open OMA.S_mo_38035
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K H A _ _ _ _ _ _ _ _ _ hcos M
  obtain ⟨lam, hlam1, hint⟩ := hcos
  let base : A ⊗[K] H →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ lam.lTensor A
  let e : Module.Dual K H →ₗ[K] K :=
    { toFun := fun q => q 1
      map_add' := by
        intro q r
        simp
      map_smul' := by
        intro c q
        simp }
  let π : DoubleSmash K H A →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ
      e.lTensor A ∘ₗ base.rTensor (Module.Dual K H)
  have π_tensor (u : A ⊗[K] H) (q : Module.Dual K H) :
      π (u ⊗ₜ[K] q) = q 1 • base u := by
    simp [π, e]
  have π_pure (a : A) (h : H) (q : Module.Dual K H) :
      π ((a ⊗ₜ[K] h) ⊗ₜ[K] q) = q 1 • (lam h • a) := by
    simp [π_tensor, base]
  have hcontract (h : H) :
      (TensorProduct.rid K H)
          ((lam.lTensor H) (Coalgebra.comul (R := K) h)) =
        lam h • (1 : H) := by
    calc
      _ = (Algebra.linearMap K H) (lam h) := by
        have hh := congrArg (fun L : H →ₗ[K] H => L h) hint
        simpa using hh
      _ = lam h • (1 : H) := by
        simp [Algebra.smul_def]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro a
    simp [π_pure, hlam1]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
        simp [hu, hv, mul_add]
    | tmul u q =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv =>
            simp [TensorProduct.add_tmul, hu, hv, mul_add]
        | tmul a h =>
            have hla :
                leftAction x (((a ⊗ₜ[K] h) ⊗ₜ[K] q)) =
                  (((x * a) ⊗ₜ[K] h) ⊗ₜ[K] q) := by
              simp [leftAction, mulLeftK]
            rw [hla]
            simp [π_pure]
  · intro x m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
        simp [hu, hv, add_mul]
    | tmul u q =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv =>
            simp [TensorProduct.add_tmul, hu, hv, add_mul]
        | tmul a h =>
            have hact :
                M.act
                    ((TensorProduct.rid K H)
                      ((lam.lTensor H) (Coalgebra.comul (R := K) h))) x =
                  lam h • x := by
              rw [hcontract]
              simp [M.act_one]
            let actx : H →ₗ[K] A :=
              { toFun := fun k => M.act k x
                map_add' := by
                  intro k l
                  simp
                map_smul' := by
                  intro c k
                  simp }
            let f : H →ₗ[K] A := (mulLeftK (K := K) a) ∘ₗ actx
            let T : H ⊗[K] H →ₗ[K] A ⊗[K] H :=
              TensorProduct.map f LinearMap.id
            let F : H ⊗[K] H →ₗ[K] A := base ∘ₗ T
            have hFG (t : H ⊗[K] H) :
                F t =
                  a * M.act
                    ((TensorProduct.rid K H) ((lam.lTensor H) t)) x := by
              induction t using TensorProduct.induction_on with
              | zero => simp
              | add s t hs ht =>
                  simp [hs, ht, mul_add]
              | tmul k l =>
                  simp [F, T, f, actx, base, mulLeftK]
            have hRB (t : H ⊗[K] H) :
                base
                    (((rightActionStep M x).rTensor H)
                      ((TensorProduct.assoc K A H H).symm
                        (a ⊗ₜ[K] t))) = F t := by
              induction t using TensorProduct.induction_on with
              | zero => simp
              | add s t hs ht =>
                  simp [TensorProduct.tmul_add, hs, ht]
              | tmul k l =>
                  simp [F, T, f, actx, base, rightActionStep, mulLeftK]
            have hright_base :
                base (rightActionAH M x (a ⊗ₜ[K] h)) =
                  F (Coalgebra.comul (R := K) h) := by
              simpa [rightActionAH] using
                (hRB (Coalgebra.comul (R := K) h))
            have hF :
                F (Coalgebra.comul (R := K) h) = lam h • (a * x) := by
              rw [hFG, hact]
              simp
            have hra :
                rightAction M x (((a ⊗ₜ[K] h) ⊗ₜ[K] q)) =
                  (rightActionAH M x (a ⊗ₜ[K] h)) ⊗ₜ[K] q := by
              simp [rightAction]
            rw [hra]
            simp only [π_tensor]
            rw [hright_base, hF]
            simp [base]
