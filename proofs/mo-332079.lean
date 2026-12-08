import OMAStatements.S_mo_332079

open OMA.S_mo_332079 MvPolynomial

lemma card_degSet (d : ℕ) :
    Nat.card {s : Fin 3 →₀ ℕ | s.degree = d} = Nat.choose (d + 2) 2 := by
  have h1 : Nat.card {s : Fin 3 →₀ ℕ | s.degree = d} =
      ((Finset.univ : Finset (Fin 3)).finsuppAntidiag d).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro s
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [h1, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + d - 1 = 2 + d by omega, ← Nat.choose_symm_add, add_comm]

lemma natCard_H (F : Type) [Field F] [Fintype F] (d : ℕ) :
    Nat.card (homogeneousSubmodule (Fin 3) F d) = Fintype.card F ^ Nat.choose (d + 2) 2 := by
  have e : homogeneousSubmodule (Fin 3) F d ≃ₗ[F] ({s : Fin 3 →₀ ℕ | s.degree = d} →₀ F) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact AddMonoidAlgebra.supportedEquivFinsupp _
  have hfin : Finite {s : Fin 3 →₀ ℕ | s.degree = d} := by
    apply Nat.finite_of_card_ne_zero
    rw [card_degSet]
    exact (Nat.choose_pos (by omega)).ne'
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (Finsupp.equivFunOnFinite),
    Nat.card_fun, card_degSet, Nat.card_eq_fintype_card]
lemma det_ne {F : Type} [Field F] {d : ℕ} (pts : Fin d → Projectivization F (Fin 3 → F))
    (hinj : Function.Injective pts) (hline : ∀ i, (pts i).rep 2 = 0) {i j : Fin d} (hij : i ≠ j) :
    (pts i).rep 0 * (pts j).rep 1 - (pts j).rep 0 * (pts i).rep 1 ≠ 0 := by
  intro h
  apply hij
  apply hinj
  rw [← Projectivization.mk_rep (pts i), ← Projectivization.mk_rep (pts j),
    Projectivization.mk_eq_mk_iff' F _ _ (Projectivization.rep_nonzero _)
      (Projectivization.rep_nonzero _)]
  have hu := Projectivization.rep_nonzero (pts i)
  have hv := Projectivization.rep_nonzero (pts j)
  set u := (pts i).rep with hu_def
  set v := (pts j).rep with hv_def
  have hu2 := hline i
  have hv2 := hline j
  rw [← hu_def] at hu2
  rw [← hv_def] at hv2
  have h' : u 0 * v 1 = v 0 * u 1 := by linear_combination h
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext k
      fin_cases k <;> simp [hv0, h1, hv2]
    refine ⟨u 1 / v 1, ?_⟩
    have hu0 : u 0 = 0 := by
      rw [hv0, zero_mul] at h'
      exact (mul_eq_zero.mp h').resolve_right hv1
    funext k
    fin_cases k
    · simp [hv0, hu0]
    · simp [hv1]
    · simp [hv2, hu2]
  · refine ⟨u 0 / v 0, ?_⟩
    funext k
    fin_cases k
    · simp [hv0]
    · simp
      field_simp
      linear_combination h'
    · simp [hv2, hu2]

lemma exists_form {F : Type} [Field F] {d : ℕ} (pts : Fin d → Projectivization F (Fin 3 → F))
    (hinj : Function.Injective pts) (hline : ∀ i, (pts i).rep 2 = 0) (k : Fin d) :
    ∃ P : MvPolynomial (Fin 3) F, P.IsHomogeneous d ∧ eval (pts k).rep P ≠ 0 ∧
      ∀ l, l ≠ k → eval (pts l).rep P = 0 := by
  classical
  let L : Fin d → MvPolynomial (Fin 3) F := fun j =>
    C ((pts j).rep 1) * X 0 - C ((pts j).rep 0) * X 1
  have hL : ∀ j, (L j).IsHomogeneous 1 := by
    intro j
    have h1 : (C ((pts j).rep 1) * (X 0 : MvPolynomial (Fin 3) F)).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) ((pts j).rep 1)).mul (isHomogeneous_X F (0 : Fin 3))
    have h2 : (C ((pts j).rep 0) * (X 1 : MvPolynomial (Fin 3) F)).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) ((pts j).rep 0)).mul (isHomogeneous_X F (1 : Fin 3))
    exact h1.sub h2
  have hLev : ∀ j l, eval (pts l).rep (L j) =
      (pts l).rep 0 * (pts j).rep 1 - (pts j).rep 0 * (pts l).rep 1 := by
    intro j l
    simp [L]
    ring
  let M : MvPolynomial (Fin 3) F := if (pts k).rep 0 ≠ 0 then X 0 else X 1
  have hM : M.IsHomogeneous 1 := by
    show (if (pts k).rep 0 ≠ 0 then (X 0 : MvPolynomial (Fin 3) F) else X 1).IsHomogeneous 1
    split_ifs <;> exact isHomogeneous_X F _
  have hMev : eval (pts k).rep M ≠ 0 := by
    by_cases h : (pts k).rep 0 ≠ 0
    · simp [M, h]
    · simp only [M, h, if_false, eval_X]
      intro h1
      apply Projectivization.rep_nonzero (pts k)
      funext i
      have h0 : (pts k).rep 0 = 0 := by simpa using h
      fin_cases i <;> simp [h0, h1, hline k]
  refine ⟨(∏ j ∈ Finset.univ.erase k, L j) * M, ?_, ?_, ?_⟩
  · have := (IsHomogeneous.prod (Finset.univ.erase k) L (fun _ => 1) (fun j _ => hL j)).mul hM
    have hc : (∑ _j ∈ Finset.univ.erase k, 1) + 1 = d := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k)]
      have := k.pos
      simp
      omega
    rwa [hc] at this
  · rw [map_mul, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) hMev
    intro j hj
    rw [hLev]
    have := det_ne pts hinj hline (Finset.ne_of_mem_erase hj).symm
    exact this
  · intro l hl
    rw [map_mul, map_prod]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩) ?_) _
    rw [hLev]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  intro F _ _ d pts hinj hline
  classical
  let H := homogeneousSubmodule (Fin 3) F d
  let ev : H →ₗ[F] (Fin d → F) :=
    LinearMap.pi (fun i => (MvPolynomial.aeval (pts i).rep).toLinearMap ∘ₗ H.subtype)
  have hev : ∀ (x : H) i, ev x i = eval (pts i).rep x.1 := by
    intro x i
    simp [ev]
  have hsurj : Function.Surjective ev := by
    intro v
    choose P hP using exists_form pts hinj hline
    refine ⟨∑ k, (v k / eval (pts k).rep (P k)) • (⟨P k, (hP k).1⟩ : H), ?_⟩
    funext i
    rw [hev]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum]
    rw [Finset.sum_eq_single i]
    · simp only [smul_eval]
      have := (hP i).2.1
      field_simp
    · intro l _ hl
      simp [smul_eval, (hP l).2.2 i (Ne.symm hl)]
    · simp
  have hker : Nat.card (LinearMap.ker ev) = Nat.card (curveSpace F d pts) := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, (Submodule.mem_inf.mp y.2).1⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · refine Submodule.mem_inf.mpr ⟨x.1.2, ?_⟩
      rw [Submodule.mem_iInf]
      intro i
      have := congrFun (LinearMap.mem_ker.mp x.2) i
      rw [hev] at this
      simpa using this
    · rw [LinearMap.mem_ker]
      funext i
      rw [hev]
      have := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp y.2).2 i
      simpa using this
  have hmul : Nat.card H = Nat.card (LinearMap.ker ev) * Fintype.card F ^ d := by
    have h1 := (LinearMap.ker ev).toAddSubgroup.card_mul_index
    have e : (LinearMap.ker ev).toAddSubgroup = (ev : H →+ (Fin d → F)).ker := by
      ext x
      simp
    rw [e, AddSubgroup.index_ker] at h1
    have h2 : Nat.card (ev : H →+ (Fin d → F)).range = Fintype.card F ^ d := by
      rw [AddMonoidHom.range_eq_top.mpr hsurj, Nat.card_congr AddSubgroup.topEquiv.toEquiv,
        Nat.card_fun]
      simp
    rw [h2] at h1
    rw [← h1]
    have e2 : Nat.card ↥(ev : H →+ (Fin d → F)).ker = Nat.card (LinearMap.ker ev) := by
      rw [← e]
      rfl
    rw [e2]
  have hC : d ≤ Nat.choose (d + 2) 2 := by
    rw [Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    nlinarith
  have hq : 0 < Fintype.card F ^ d := pow_pos Fintype.card_pos d
  have hS : Nat.card (curveSpace F d pts) = Fintype.card F ^ (Nat.choose (d + 2) 2 - d) := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [← hker, ← hmul, natCard_H, ← pow_add, Nat.sub_add_cancel hC]
  have := Projectivization.card'' F (curveSpace F d pts)
  rw [hS, Nat.card_eq_fintype_card (α := F)] at this
  exact this
