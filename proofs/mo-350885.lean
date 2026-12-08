import OMAStatements.S_mo_350885
import Mathlib

open OMA.S_mo_350885
open scoped ContDiff

private noncomputable def badE : OpenPartialHomeomorph Plane Plane where
  toFun p := (Real.exp p.2 * p.1, p.2)
  invFun q := (Real.exp (-q.2) * q.1, q.2)
  source := Set.univ
  target := Set.univ
  map_source' := by simp
  map_target' := by simp
  left_inv' := by
    intro p _
    apply Prod.ext
    · dsimp
      rw [← mul_assoc, ← Real.exp_add]
      simp
    · rfl
  right_inv' := by
    intro q _
    apply Prod.ext
    · dsimp
      rw [← mul_assoc, ← Real.exp_add]
      simp
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

private def badB : Plane → ℝ := fun _ => 1

private noncomputable def badC : Plane → ℝ := fun q => Real.exp q.2

private noncomputable def badDE (p : Plane) : Plane →L[ℝ] Plane :=
  ((badC p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      p.1 • (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma hasFDerivAt_badC (p : Plane) :
    HasFDerivAt badC (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsnd : HasFDerivAt (fun q : Plane => q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  unfold badC
  apply HasFDerivAt.exp
  exact hsnd

private lemma hasFDerivAt_badE (p : Plane) :
    HasFDerivAt badE (badDE p) p := by
  have hfst : HasFDerivAt (fun q : Plane => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : Plane => q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hc : HasFDerivAt badC (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_badC p
  have hmul : HasFDerivAt (fun q : Plane => badC q * q.1)
      (badC p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hc.mul hfst
  change HasFDerivAt (fun q : Plane => (badC q * q.1, q.2)) (badDE p) p
  unfold badDE
  apply HasFDerivAt.prodMk
  · exact hmul
  · exact hsnd

private lemma fderiv_badE (p : Plane) : fderiv ℝ badE p = badDE p :=
  (hasFDerivAt_badE p).fderiv

private lemma fderiv_badC (p : Plane) :
    fderiv ℝ badC p = Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_badC p).fderiv

private lemma fderiv_badB (p : Plane) : fderiv ℝ badB p = 0 := by
  unfold badB
  exact (hasFDerivAt_const (1 : ℝ) p).fderiv

private lemma area_badE (p : Plane) :
    areaFactor (fderiv ℝ badE p) = Real.exp p.2 := by
  rw [fderiv_badE]
  simp [areaFactor, badDE, badC]

private lemma badE_smooth : ContDiffOn ℝ ∞ badE badE.source := by
  change ContDiffOn ℝ ∞
    (fun p : Plane => (Real.exp p.2 * p.1, p.2)) Set.univ
  fun_prop

private lemma badE_symm_smooth : ContDiffOn ℝ ∞ badE.symm badE.target := by
  change ContDiffOn ℝ ∞
    (fun q : Plane => (Real.exp (-q.2) * q.1, q.2)) Set.univ
  fun_prop

private lemma badB_smooth : ContDiffOn ℝ ∞ badB Set.univ := by
  unfold badB
  fun_prop

private lemma badC_smooth : ContDiffOn ℝ ∞ badC Set.univ := by
  unfold badC
  fun_prop

private lemma bad_compat : ∀ p ∈ badE.source,
    badC (badE p) = areaFactor (fderiv ℝ badE p) * badB p := by
  intro p _
  rw [area_badE]
  simp [badE, badB, badC]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  have H := h badE badB badC badE_smooth badE_symm_smooth
    badB_smooth badC_smooth bad_compat (0, 0) (Set.mem_univ _)
  have H0 := congrArg (fun L : Plane →L[ℝ] ℝ => L (0, 1)) H
  rw [area_badE, fderiv_badC, fderiv_badE, fderiv_badB] at H0
  simp [badDE, badE] at H0
