import OMAStatements.S_mo_52643

open OMA.S_mo_52643
open Polynomial

lemma eig_pow_52643 {V : Type} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) (x : V)
    (hx : f x = -x) (k : ℕ) : (f ^ k) x = ((-1 : ℝ) ^ k) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, hx, map_neg, ih, pow_succ]
    simp

lemma proj_52643 {n M : ℕ} (hM : 0 < M) (hE : Even M) (f : Module.End ℝ (Fin n → ℝ))
    (hf : f ^ M = 1) :
    (M : ℝ) * (Module.finrank ℝ (Module.End.eigenspace f (-1)) : ℝ) =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * LinearMap.trace ℝ (Fin n → ℝ) (f ^ k) := by
  set S : Module.End ℝ (Fin n → ℝ) := ∑ k ∈ Finset.range M, ((-1 : ℝ) ^ k) • f ^ k with hS
  have h1 : f * S = -S := by
    have e1 : f * S = ∑ k ∈ Finset.range M, ((-1 : ℝ) ^ k) • f ^ (k + 1) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, pow_succ']
    have e2 := Finset.sum_range_succ' (fun k => ((-1 : ℝ) ^ k) • f ^ k) M
    have e3 := Finset.sum_range_succ (fun k => ((-1 : ℝ) ^ k) • f ^ k) M
    have e5 : (∑ k ∈ Finset.range M, ((-1 : ℝ) ^ (k + 1)) • f ^ (k + 1)) + 1 = S + 1 := by
      have := e2.symm.trans e3
      simpa [hS, hf, hE.neg_one_pow] using this
    have e6 : (∑ k ∈ Finset.range M, ((-1 : ℝ) ^ (k + 1)) • f ^ (k + 1)) = S :=
      add_right_cancel e5
    have e7 : ∀ k : ℕ, ((-1 : ℝ) ^ (k + 1)) • f ^ (k + 1) = -(((-1 : ℝ) ^ k) • f ^ (k + 1)) := by
      intro k
      rw [pow_succ', mul_smul, neg_one_smul]
    rw [e1, ← e6, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e7 k, neg_neg]
  have h2 : ∀ x, f x = -x → S x = (M : ℝ) • x := by
    intro x hx
    rw [hS, LinearMap.sum_apply]
    have : ∀ k ∈ Finset.range M, (((-1 : ℝ) ^ k) • f ^ k) x = x := by
      intro k _
      rw [LinearMap.smul_apply, eig_pow_52643 f x hx k, smul_smul, ← mul_pow]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set P : Module.End ℝ (Fin n → ℝ) := (1 / (M : ℝ)) • S with hP
  have hproj : LinearMap.IsProj (Module.End.eigenspace f (-1)) P := by
    constructor
    · intro x
      rw [Module.End.mem_eigenspace_iff]
      have : f (S x) = -(S x) := by
        have := congrArg (fun T => T x) h1
        simpa using this
      simp only [hP, LinearMap.smul_apply, map_smul, this, smul_neg]
      simp
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx' : f x = -x := by simpa using hx
      simp only [hP, LinearMap.smul_apply, h2 x hx', smul_smul]
      simp [hMne]
  have htr := hproj.trace
  rw [hP, map_smul] at htr
  have hS' : LinearMap.trace ℝ (Fin n → ℝ) S =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * LinearMap.trace ℝ (Fin n → ℝ) (f ^ k) := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hS'] at htr
  simp only [smul_eq_mul] at htr
  field_simp at htr
  linarith

lemma maxgen_52643 {n M : ℕ} (hM : 0 < M) (hE : Even M) (f : Module.End ℝ (Fin n → ℝ))
    (hf : f ^ M = 1) :
    Module.End.maxGenEigenspace f (-1) ≤ Module.End.eigenspace f (-1) := by
  intro x hx
  obtain ⟨j, hj⟩ := (Module.End.mem_maxGenEigenspace f (-1) x).1 hx
  set h : ℝ[X] := ∑ i ∈ Finset.range M, X ^ i * (C (-1 : ℝ)) ^ (M - 1 - i) with hh
  have hmul : h * (X - C (-1 : ℝ)) = X ^ M - 1 := by
    rw [hh, geom_sum₂_mul, ← C_pow, hE.neg_one_pow]
    simp
  have hev : h.eval (-1) ≠ 0 := by
    have : h.eval (-1) = (M : ℝ) * (-1) ^ (M - 1) := by
      rw [hh, eval_finsetSum]
      have : ∀ i ∈ Finset.range M,
          ((X : ℝ[X]) ^ i * (C (-1 : ℝ)) ^ (M - 1 - i)).eval (-1) = (-1) ^ (M - 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl this]
      simp
    rw [this]
    exact mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ (by norm_num))
  have hcop : IsCoprime (X - C (-1 : ℝ)) h := by
    rw [(irreducible_X_sub_C (-1 : ℝ)).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact hev
  obtain ⟨a, b, hab⟩ := hcop.pow_left (m := j)
  have hpoly : (X - C (-1 : ℝ)) =
      (X - C (-1 : ℝ)) * a * (X - C (-1 : ℝ)) ^ j + b * (h * (X - C (-1 : ℝ))) := by
    calc (X - C (-1 : ℝ)) = (X - C (-1 : ℝ)) * (a * (X - C (-1 : ℝ)) ^ j + b * h) := by
          rw [hab, mul_one]
      _ = _ := by ring
  have hφ : (aeval f (X - C (-1 : ℝ))) x =
      (aeval f ((X - C (-1 : ℝ)) * a * (X - C (-1 : ℝ)) ^ j + b * (h * (X - C (-1 : ℝ))))) x := by
    rw [← hpoly]
  have hu : aeval f (X - C (-1 : ℝ)) = f - (-1 : ℝ) • (1 : Module.End ℝ (Fin n → ℝ)) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hX : aeval f (X ^ M - 1 : ℝ[X]) = 0 := by simp [hf]
  rw [hmul] at hφ
  simp only [map_add, map_mul, map_pow, LinearMap.add_apply, Module.End.mul_apply, hX, hu, hj,
    LinearMap.zero_apply, map_zero, add_zero] at hφ
  rw [Module.End.mem_eigenspace_iff]
  rw [LinearMap.sub_apply, sub_eq_zero] at hφ
  simpa using hφ

lemma roots_52643 {n M : ℕ} (hM : 0 < M) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ^ M = 1) (r : ℝ) (hr : A.charpoly.IsRoot r) : r = 1 ∨ r = -1 := by
  have h1 : r ∈ spectrum ℝ A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hr
  have h2 := spectrum.subset_polynomial_aeval A (X ^ M : ℝ[X]) ⟨r, h1, rfl⟩
  simp only [aeval_X_pow, hA, eval_pow, eval_X] at h2
  by_contra hne
  have hrM : r ^ M ≠ 1 := by
    intro h
    rcases pow_eq_one_iff_cases.1 h with h | h | h
    · omega
    · exact hne (Or.inl h)
    · exact hne (Or.inr h.1)
  rw [spectrum.mem_iff] at h2
  apply h2
  have : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (r ^ M) - 1 =
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (r ^ M - 1) := by
    rw [map_sub, map_one]
  rw [this]
  exact (IsUnit.mk0 _ (sub_ne_zero.2 hrM)).map _

lemma sign_52643 (q : ℝ[X]) (hq : q.Monic) (hroot : ∀ r : ℝ, q.eval r = 0 → r = 1) :
    0 < (-1 : ℝ) ^ q.natDegree * q.eval 0 := by
  have hq0 : q.eval 0 ≠ 0 := fun h => by simpa using hroot 0 h
  rcases Nat.eq_zero_or_pos q.natDegree with hd | hd
  · have h1 := (hq.natDegree_eq_zero).1 hd
    rw [h1]
    simp
  set d := q.natDegree with hd'
  set s : ℝ[X] := C ((-1 : ℝ) ^ d) * q.comp (-X) with hs
  have hcl : (q.comp (-X)).leadingCoeff = (-1) ^ d := by
    rw [leadingCoeff_comp (by simp), hq.leadingCoeff]
    simp [← hd']
  have hnd : (q.comp (-X)).natDegree = d := by
    rw [natDegree_comp]
    simp [← hd']
  have hsl : s.leadingCoeff = 1 := by
    rw [hs, leadingCoeff_mul, leadingCoeff_C, hcl, ← mul_pow]
    simp
  have hsd : 0 < s.degree := by
    rw [← natDegree_pos_iff_degree_pos, hs, natDegree_C_mul (pow_ne_zero _ (by norm_num)), hnd]
    exact hd
  have hev : ∀ x : ℝ, s.eval x = (-1 : ℝ) ^ d * q.eval (-x) := by
    intro x
    simp [hs, eval_comp]
  have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg s hsd (by rw [hsl]; norm_num)
  obtain ⟨x0, hx0, hx0'⟩ := ((htend.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop 0)).exists
  by_contra hneg
  have hs0 : s.eval 0 < 0 := by
    rw [hev]
    simp only [neg_zero]
    rcases lt_or_gt_of_ne (mul_ne_zero (pow_ne_zero d (by norm_num : (-1 : ℝ) ≠ 0)) hq0) with h | h
    · exact h
    · exact absurd h hneg
  have hivt := intermediate_value_Icc hx0'
    (s.continuous.continuousOn : ContinuousOn (fun x => s.eval x) (Set.Icc 0 x0))
  obtain ⟨x, hx, hxz⟩ := hivt (⟨hs0.le, hx0.le⟩ : (0 : ℝ) ∈ Set.Icc (s.eval 0) (s.eval x0))
  have hxz : s.eval x = 0 := hxz
  rw [hev] at hxz
  have : q.eval (-x) = 0 := by
    rcases mul_eq_zero.1 hxz with h | h
    · exact absurd h (pow_ne_zero d (by norm_num))
    · exact h
  have := hroot _ this
  linarith [hx.1]


lemma det_52643 {n M : ℕ} (hM : 0 < M) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ^ M = 1) :
    A.det = (-1 : ℝ) ^ (A.charpoly.rootMultiplicity (-1)) := by
  have hpm : A.charpoly.Monic := Matrix.charpoly_monic A
  obtain ⟨q, hpq, hndvd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hpm.ne_zero (-1)
  set N := A.charpoly.rootMultiplicity (-1) with hN
  have hpm' : ((X - C (-1 : ℝ)) ^ N * q).Monic := by rw [← hpq]; exact hpm
  have hqm : q.Monic := ((monic_X_sub_C (-1 : ℝ)).pow N).of_mul_monic_left hpm'
  have hroot : ∀ r : ℝ, q.eval r = 0 → r = 1 := by
    intro r hr
    have h1 : A.charpoly.IsRoot r := by
      rw [Polynomial.IsRoot.def, hpq, eval_mul, hr, mul_zero]
    rcases roots_52643 hM A hA r h1 with h | h
    · exact h
    · exfalso
      apply hndvd
      rw [dvd_iff_isRoot, Polynomial.IsRoot.def, ← h]
      exact hr
  have hsign := sign_52643 q hqm hroot
  have hnat : A.charpoly.natDegree = N + q.natDegree := by
    rw [hpq, ((monic_X_sub_C (-1 : ℝ)).pow N).natDegree_mul hqm, natDegree_pow, natDegree_X_sub_C]
    simp
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hnat
  have hdet : A.det = (-1 : ℝ) ^ N * ((-1 : ℝ) ^ q.natDegree * q.eval 0) := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, coeff_zero_eq_eval_zero, hpq, eval_mul,
      hnat, pow_add]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    norm_num
    ring
  have habs : |A.det| = 1 := by
    have h1 : A.det ^ M = 1 := by rw [← Matrix.det_pow, hA, Matrix.det_one]
    have h2 : |A.det| ^ M = 1 := by rw [← abs_pow, h1, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hM.ne').1 h2
  rw [hdet] at habs ⊢
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hsign] at habs
  rw [habs, mul_one]

lemma main_52643 {n m : ℕ} (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ^ (2 * m) = 1) :
    ∃ N : ℕ, (2 * (m : ℝ) * N = ∑ k ∈ Finset.range (2 * m),
        (-1 : ℝ) ^ k * Matrix.trace (A ^ k)) ∧ A.det = (-1 : ℝ) ^ N := by
  have hM : 0 < 2 * m := by omega
  have hE : Even (2 * m) := even_two_mul m
  set f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' A with hf
  have hfM : f ^ (2 * m) = 1 := by
    rw [hf, ← Matrix.toLin'_pow, hA, Matrix.toLin'_one, Module.End.one_eq_id]
  have hp := proj_52643 hM hE f hfM
  have hle := maxgen_52643 hM hE f hfM
  have hrank : Module.finrank ℝ (Module.End.eigenspace f (-1)) =
      A.charpoly.rootMultiplicity (-1) := by
    rw [← Matrix.charpoly_toLin' A, ← LinearMap.finrank_maxGenEigenspace_eq]
    exact le_antisymm (Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace)
      (Submodule.finrank_mono hle)
  refine ⟨Module.finrank ℝ (Module.End.eigenspace f (-1)), ?_, ?_⟩
  · have : ∀ k : ℕ, LinearMap.trace ℝ (Fin n → ℝ) (f ^ k) = Matrix.trace (A ^ k) := by
      intro k
      rw [hf, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]
    simp only [this] at hp
    push_cast at hp
    linarith
  · rw [hrank]
    exact det_52643 hM A hA

theorem OMA.solution : type_of% @OMA.S_mo_52643.main := by
  intro G _ _ n ρ g
  have hm : 0 < orderOf g := orderOf_pos g
  have hA : ((ρ g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ^ (2 * orderOf g) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_mul', pow_orderOf_eq_one]
    simp
  obtain ⟨N, h1, h2⟩ := main_52643 hm _ hA
  refine ⟨N, ?_, h2⟩
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, Units.val_pow_eq_pow_val]
