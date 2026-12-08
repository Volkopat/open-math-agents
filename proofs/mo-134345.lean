import OMAStatements.S_mo_134345

open OMA.S_mo_134345

namespace OMA.P134345

theorem isOpenMap_mk (m n : ℕ) :
    IsOpenMap (Quotient.mk (symSetoid m n)) := by
  intro U hU
  show IsOpen (Quotient.mk (symSetoid m n) ⁻¹' (Quotient.mk (symSetoid m n) '' U))
  have : Quotient.mk (symSetoid m n) ⁻¹' (Quotient.mk (symSetoid m n) '' U) =
      ⋃ σ : Equiv.Perm (Fin m), {y : Fin m → Fin n → ℂ | (fun i => y (σ⁻¹ i)) ∈ U} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact hxy
      refine ⟨σ, ?_⟩
      have : (fun i => y (σ⁻¹ i)) = x := by
        funext i
        rw [hσ]
        simp
      rw [this]; exact hx
    · rintro ⟨σ, hσ⟩
      refine ⟨_, hσ, Quotient.sound ⟨σ, fun i => ?_⟩⟩
      simp
  rw [this]
  refine isOpen_iUnion fun σ => ?_
  exact hU.preimage (by fun_prop)

theorem contractible (m n : ℕ) : ContractibleSpace (SymProd m n) := by
  rw [contractible_iff_id_nullhomotopic]
  let π : (Fin m → Fin n → ℂ) → SymProd m n := Quotient.mk (symSetoid m n)
  have hq : IsOpenQuotientMap π := ⟨Quotient.mk_surjective, continuous_quot_mk, isOpenMap_mk m n⟩
  let sc : ℂ → (Fin m → Fin n → ℂ) → (Fin m → Fin n → ℂ) := fun s x i j => s * x i j
  have hsc : ∀ (s : ℂ) (x y : Fin m → Fin n → ℂ), symSetoid m n x y →
      symSetoid m n (sc s x) (sc s y) := by
    rintro s x y ⟨σ, hσ⟩
    exact ⟨σ, fun i => by simp only [sc, hσ i]⟩
  let H : unitInterval × SymProd m n → SymProd m n := fun p =>
    Quotient.liftOn p.2 (fun x => π (sc (1 - (p.1 : ℝ) : ℂ) x))
      (fun x y h => Quotient.sound (hsc _ x y h))
  have hH : H ∘ Prod.map id π = fun p => π (sc (1 - (p.1 : ℝ) : ℂ) p.2) := by
    funext p; rfl
  have hc : Continuous H := by
    have hq2 : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) π) :=
      (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
    rw [hq2.continuous_iff, hH]
    refine continuous_quot_mk.comp ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : Continuous fun p : unitInterval × (Fin m → Fin n → ℂ) => ((1 : ℂ) - ((p.1 : ℝ) : ℂ)) := by
      fun_prop
    have h2 : Continuous fun p : unitInterval × (Fin m → Fin n → ℂ) => p.2 i j := by
      fun_prop
    exact Continuous.mul h1 h2
  refine ⟨π 0, ⟨{ toFun := H, continuous_toFun := hc, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      show π (sc (1 - ((0 : unitInterval) : ℝ) : ℂ) x) = π x
      congr 1
      funext i j
      simp [sc]
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      show π (sc (1 - ((1 : unitInterval) : ℝ) : ℂ) x) = π 0
      congr 1
      funext i j
      simp [sc]

end OMA.P134345

theorem OMA.solution : type_of% @OMA.S_mo_134345.main := by
  intro m n
  have := OMA.P134345.contractible m n
  infer_instance
