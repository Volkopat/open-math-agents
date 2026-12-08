import OMAStatements.S_mo_176867

open OMA.S_mo_176867 TensorProduct

/-- Diagonal endomorphism of `(ZMod 4)^2`. -/
def dg (c : Fin 2 → ZMod 4) : Module.End (ZMod 4) (Fin 2 → ZMod 4) where
  toFun v := fun i => c i * v i
  map_add' v w := by funext i; simp [mul_add]
  map_smul' r v := by funext i; simp [mul_left_comm]

/-- coordinate pairing `v ⊗ w ↦ v i * w i`. -/
def pp (i : Fin 2) : ((Fin 2 → ZMod 4) ⊗[ZMod 4] (Fin 2 → ZMod 4)) →ₗ[ZMod 4] ZMod 4 :=
  TensorProduct.lift ((LinearMap.mul (ZMod 4) (ZMod 4)).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))

lemma pp_tmul (i : Fin 2) (v w : Fin 2 → ZMod 4) : pp i (v ⊗ₜ w) = v i * w i := by
  simp [pp]

/-- the witness endomorphism. -/
def Tm : Module.End (ZMod 4) ((Fin 2 → ZMod 4) ⊗[ZMod 4] (Fin 2 → ZMod 4)) :=
  (2 : ZMod 4) • ((LinearMap.toSpanSingleton (ZMod 4) _
    ((Pi.single 1 1 : Fin 2 → ZMod 4) ⊗ₜ[ZMod 4] (Pi.single 1 1 : Fin 2 → ZMod 4))) ∘ₗ pp 0)

lemma Tm_tmul (v w : Fin 2 → ZMod 4) :
    Tm (v ⊗ₜ w) = (2 * (v 0 * w 0)) • ((Pi.single 1 1 : Fin 2 → ZMod 4) ⊗ₜ[ZMod 4]
      (Pi.single 1 1 : Fin 2 → ZMod 4)) := by
  simp [Tm, pp_tmul, mul_smul]

lemma dg_apply (c : Fin 2 → ZMod 4) (v : Fin 2 → ZMod 4) (i : Fin 2) : dg c v i = c i * v i := rfl

lemma two_mul_zero (u v : ZMod 4) (hu : 2 * u = 0) (hv : 2 * v = 0) : u * v = 0 := by
  revert u v; decide

lemma dg_single (c : Fin 2 → ZMod 4) (i : Fin 2) :
    dg c (Pi.single i 1) = c i • (Pi.single i 1 : Fin 2 → ZMod 4) := by
  funext j
  by_cases h : j = i
  · subst h; simp [dg_apply]
  · simp [dg_apply, h]

lemma sc1 (a : ZMod 4) : 2 * (3 * a) = 2 * a := by revert a; decide

lemma sc2 (a : ZMod 4) : 2 * a * 2 = 0 := by revert a; decide

theorem OMA.solution : type_of% @OMA.S_mo_176867.main := by
  refine ⟨{dg ![3, 1]}, {dg ![0, 2]}, Tm, ?_, ?_⟩
  · rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [Module.End.mul_apply, map_add] at ha hb ⊢; rw [ha, hb]
    | tmul v w =>
      rcases hg with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx
        simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, Tm_tmul, map_smul, dg_single,
          dg_apply, smul_tmul']
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
        rw [mul_assoc 3 (v 0), sc1]
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        subst hy
        simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, Tm_tmul, map_smul, dg_single,
          dg_apply, tmul_smul]
        simp [smul_smul, sc2]
  · rintro ⟨z, hz⟩
    have key : ∀ z, pp 1 (canon (V := Fin 2 → ZMod 4) (W := Fin 2 → ZMod 4)
        (↑({dg ![3, 1]} : Finset _)) (↑({dg ![0, 2]} : Finset _)) z (Pi.single 0 1 ⊗ₜ Pi.single 0 1)) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_zero]
      | tmul a b =>
        obtain ⟨a, ha⟩ := a
        obtain ⟨b, hb⟩ := b
        rw [Subalgebra.mem_centralizer_iff] at ha hb
        have ha' := ha (dg ![3, 1]) (by simp)
        have hb' := hb (dg ![0, 2]) (by simp)
        have h1 := congrArg (fun f => (f (Pi.single 0 1)) 1) ha'
        have h2 := congrArg (fun f => (f (Pi.single 0 1)) 1) hb'
        simp only [Module.End.mul_apply, dg_single, dg_apply, map_smul, Pi.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h1 h2
        have hu : 2 * a (Pi.single 0 1) 1 = 0 := by
          revert h1; generalize a (Pi.single 0 1) 1 = u; revert u; decide
        have hv : 2 * b (Pi.single 0 1) 1 = 0 := by
          revert h2; generalize b (Pi.single 0 1) 1 = u; revert u; decide
        simp only [canon, LinearMap.comp_apply, TensorProduct.map_tmul, homTensorHomMap_apply,
          AlgHom.toLinearMap_apply, Subalgebra.coe_val, pp_tmul]
        exact two_mul_zero _ _ hu hv
    have h := key z
    rw [hz] at h
    simp only [Tm_tmul, map_smul, pp_tmul] at h
    simp at h
    revert h; decide
