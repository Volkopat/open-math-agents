import OMAStatements.S_mo_272110

open Polynomial LaurentPolynomial Matrix

namespace SnfAux

lemma smith {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ[X]) (hP : P.det ≠ 0) :
    ∃ (V C : Matrix (Fin n) (Fin n) ℂ[X]) (a : Fin n → ℂ[X]),
      IsUnit V ∧ IsUnit C ∧ P = V * diagonal a * C := by
  classical
  have hinj : Function.Injective P.mulVecLin := by
    intro x y hxy
    have h1 : P.adjugate *ᵥ (P *ᵥ x) = P.adjugate *ᵥ (P *ᵥ y) := by
      have : P *ᵥ x = P *ᵥ y := hxy
      rw [this]
    rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul] at h1
    have h2 : P.det • x = P.det • y := by
      simpa [smul_mulVec, one_mulVec] using h1
    exact smul_right_injective _ hP h2
  set N : Submodule ℂ[X] (Fin n → ℂ[X]) := LinearMap.range P.mulVecLin with hN
  have hrank : Module.finrank ℂ[X] N = Module.finrank ℂ[X] (Fin n → ℂ[X]) := by
    rw [hN, LinearMap.finrank_range_of_inj hinj]
  obtain ⟨b', a, u, hu⟩ := N.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℂ[X] (Fin n)) hrank
  have hmem : ∀ j, (fun r => P r j) ∈ N := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext r
    simp
  let C : Matrix (Fin n) (Fin n) ℂ[X] := fun i j => u.repr ⟨fun r => P r j, hmem j⟩ i
  have hPC : ∀ r j, P r j = ∑ i, C i j * (u i : Fin n → ℂ[X]) r := by
    intro r j
    have h := congrArg (fun w : N => (w : Fin n → ℂ[X]) r) (u.sum_repr ⟨fun r => P r j, hmem j⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  have hx : ∀ i, ∃ x : Fin n → ℂ[X], P *ᵥ x = (u i : Fin n → ℂ[X]) := fun i => (u i).2
  choose x hx using hx
  let Q : Matrix (Fin n) (Fin n) ℂ[X] := fun r i => x i r
  let V : Matrix (Fin n) (Fin n) ℂ[X] := fun r i => b' i r
  let U : Matrix (Fin n) (Fin n) ℂ[X] := fun r i => (u i : Fin n → ℂ[X]) r
  have hV : V = (Pi.basisFun ℂ[X] (Fin n)).toMatrix b' := by
    refine Matrix.ext fun r i => ?_
    simp [V, Module.Basis.toMatrix_apply]
  have hVu : IsUnit V := by
    rw [hV, isUnit_iff_isUnit_det]
    exact (Pi.basisFun ℂ[X] (Fin n)).isUnit_det b'
  have hU : U = V * diagonal a := by
    refine Matrix.ext fun r i => ?_
    rw [mul_diagonal]
    have := congrFun (hu i) r
    simp only [Pi.smul_apply, smul_eq_mul] at this
    show (u i : Fin n → ℂ[X]) r = _
    rw [this, mul_comm]
  have hPQ : P * Q = V * diagonal a := by
    rw [← hU]
    refine Matrix.ext fun r i => ?_
    have := congrFun (hx i) r
    rw [show U r i = (u i : Fin n → ℂ[X]) r from rfl, ← this]
    rfl
  have hPVC : P = V * diagonal a * C := by
    refine Matrix.ext fun r j => ?_
    rw [hPC r j, ← hU, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQC : Q * C = 1 := by
    have h1 : P * (Q * C) = P := by
      rw [← Matrix.mul_assoc, hPQ]; exact hPVC.symm
    have h2 : P.det • (Q * C) = P.det • 1 := by
      have := congrArg (fun z => P.adjugate * z) h1
      simp only [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, Matrix.one_mul] at this
      exact this
    exact smul_right_injective _ hP h2
  have hCu : IsUnit C := by
    have hCQ : C * Q = 1 := mul_eq_one_comm.mp hQC
    exact ⟨⟨C, Q, hCQ, hQC⟩, rfl⟩
  exact ⟨V, C, a, hVu, hCu, hPVC⟩

lemma smith2 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ[X]) (k : ℕ) (q : ℂ[X])
    (hq : P.det * q = X ^ k) :
    ∃ (A B : Matrix (Fin n) (Fin n) ℂ[X]) (j : Fin n → ℕ),
      IsUnit A ∧ IsUnit B ∧ P = A * diagonal (fun i => (X : ℂ[X]) ^ (j i)) * B := by
  classical
  have hP : P.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    exact (pow_ne_zero k Polynomial.X_ne_zero) hq.symm
  obtain ⟨V, C, a, hV, hC, hPe⟩ := smith P hP
  have hdet : P.det = V.det * (∏ i, a i) * C.det := by
    rw [hPe, det_mul, det_mul, det_diagonal]
  have hdvd : ∀ i, a i ∣ (X : ℂ[X]) ^ k := by
    intro i
    have h1 : a i ∣ ∏ i, a i := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    have h2 : (∏ i, a i) ∣ P.det := by
      rw [hdet]
      exact ⟨V.det * C.det, by ring⟩
    exact (h1.trans h2).trans (Dvd.intro q hq)
  have hj : ∀ i, ∃ j : ℕ, ∃ w : ℂ[X]ˣ, a i = X ^ j * (w : ℂ[X]) := by
    intro i
    obtain ⟨j, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X k).1 (hdvd i)
    refine ⟨j, w⁻¹, ?_⟩
    rw [← hw]
    simp
  choose j w hw using hj
  have hD : diagonal a = diagonal (fun i => (X : ℂ[X]) ^ (j i)) *
      diagonal (fun i => ((w i : ℂ[X]ˣ) : ℂ[X])) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact hw i
  have hWu : IsUnit (diagonal (fun i => ((w i : ℂ[X]ˣ) : ℂ[X]))) := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact (w i).isUnit
  refine ⟨V, diagonal (fun i => ((w i : ℂ[X]ˣ) : ℂ[X])) * C, j, hV, hWu.mul hC, ?_⟩
  rw [hPe, hD]
  simp only [Matrix.mul_assoc]

lemma clearDen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) :
    ∃ (N : ℕ) (P : Matrix (Fin n) (Fin n) ℂ[X]),
      ∀ i j, toLaurent (P i j) = M i j * T (N : ℤ) := by
  classical
  have h : ∀ ij : Fin n × Fin n, ∃ (m : ℕ) (f : ℂ[X]), toLaurent f = M ij.1 ij.2 * T (m : ℤ) :=
    fun ij => exists_T_pow _
  choose m f hf using h
  set N : ℕ := Finset.univ.sup m with hN
  have hd : ∀ ij : Fin n × Fin n, ∃ d : ℕ, N = m ij + d := fun ij =>
    Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ ij))
  choose d hd using hd
  refine ⟨N, fun i j => f (i, j) * X ^ (d (i, j)), fun i j => ?_⟩
  rw [map_mul, hf, toLaurent_X_pow, mul_assoc, ← T_add, hd (i, j)]
  push_cast
  rfl

lemma dcomm {n : ℕ} {R : Type*} [CommRing R] (c : R) (Y : Matrix (Fin n) (Fin n) R) :
    diagonal (fun _ => c) * Y = Y * diagonal (fun _ => c) := by
  refine Matrix.ext fun r s => ?_
  rw [diagonal_mul, mul_diagonal, mul_comm]

lemma permAux {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    A.submatrix id σ * diagonal (d ∘ σ) * B.submatrix σ id = A * diagonal d * B := by
  have h1 : diagonal (d ∘ σ) = (diagonal d).submatrix σ σ := by
    rw [submatrix_diagonal_equiv]
  rw [h1, Matrix.submatrix_mul_equiv A (diagonal d) id σ σ,
    Matrix.submatrix_mul_equiv (A * diagonal d) B id σ id]
  rfl

lemma permUnit {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A)
    (σ : Equiv.Perm (Fin n)) : IsUnit (A.submatrix id σ) ∧ IsUnit (A.submatrix σ id) := by
  have hd := (isUnit_iff_isUnit_det A).1 hA
  constructor
  · rw [isUnit_iff_isUnit_det, det_permute']
    exact (((Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom R))).mul hd
  · rw [isUnit_iff_isUnit_det, det_permute]
    exact (((Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom R))).mul hd

end SnfAux

open SnfAux in
theorem OMA.solution : type_of% @OMA.S_mo_272110.main := by
  classical
  intro n M hM
  obtain ⟨N, P, hP⟩ := clearDen M
  have hPM : P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) = M * diagonal (fun _ => (T (N : ℤ) : ℂ[T;T⁻¹])) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal]
    exact hP i j
  have hdetP : toLaurent P.det = M.det * (T (N : ℤ)) ^ n := by
    have h1 : toLaurent P.det = (P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹])).det :=
      RingHom.map_det _ _
    rw [h1, hPM, det_mul, det_diagonal]
    simp
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det M).1 hM
  obtain ⟨s, q, hq⟩ := exists_T_pow (((u⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]))
  have hq2 : P.det * q = X ^ (N * n + s) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hdetP, hq, toLaurent_X_pow]
    have e : M.det * T (N : ℤ) ^ n * (((u⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * T (s : ℤ)) =
        (M.det * ((u⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * (T (N : ℤ) ^ n * T (s : ℤ)) := by ring
    rw [e, ← hu, Units.mul_inv, one_mul, T_pow, ← T_add]
    push_cast
    ring_nf
  obtain ⟨A, B, j, hA, hB, hPe⟩ := smith2 P _ q hq2
  have hmap := congrArg (RingHom.mapMatrix (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹])) hPe
  simp only [map_mul, RingHom.mapMatrix_apply] at hmap
  rw [diagonal_map (by simp)] at hmap
  simp only [toLaurent_X_pow] at hmap
  have hM1 : M = P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) * diagonal (fun _ => (T (-(N : ℤ)) : ℂ[T;T⁻¹])) := by
    rw [hPM, Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun _ : Fin n => (T (N : ℤ) : ℂ[T;T⁻¹]) * T (-(N : ℤ))) = fun _ => 1 := by
      funext _
      rw [← T_add]
      simp
    rw [this]
    simp
  set A' := A.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) with hA'
  set B' := B.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) with hB'
  have key : diagonal (fun i => (T (j i : ℤ) : ℂ[T;T⁻¹])) *
      diagonal (fun _ => (T (-(N : ℤ)) : ℂ[T;T⁻¹])) =
      diagonal (fun i => (T ((j i : ℤ) - N) : ℂ[T;T⁻¹])) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← T_add, sub_eq_add_neg]
  have hc : B' * diagonal (fun _ => (T (-(N : ℤ)) : ℂ[T;T⁻¹])) =
      diagonal (fun _ => (T (-(N : ℤ)) : ℂ[T;T⁻¹])) * B' := (dcomm _ _).symm
  have hM2 : M = A' * diagonal (fun i => (T ((j i : ℤ) - N) : ℂ[T;T⁻¹])) * B' := by
    rw [hM1, hmap, ← key]
    simp only [Matrix.mul_assoc]
    rw [hc]
  set lam0 : Fin n → ℤ := fun i => (j i : ℤ) - N with hlam0
  have hmono : Monotone ((fun i => -lam0 i) ∘ Tuple.sort (fun i => -lam0 i)) :=
    Tuple.monotone_sort _
  refine ⟨lam0 ∘ Tuple.sort (fun i => -lam0 i), A.submatrix id (Tuple.sort (fun i => -lam0 i)),
    B.submatrix (Tuple.sort (fun i => -lam0 i)) id, ?_,
    (permUnit A hA _).1, (permUnit B hB _).2, ?_⟩
  · intro a b hab
    have := hmono hab
    simp only [Function.comp_apply] at this ⊢
    omega
  · rw [hM2, ← permAux A' B' (fun i => (T (lam0 i) : ℂ[T;T⁻¹])) (Tuple.sort (fun i => -lam0 i))]
    rfl
