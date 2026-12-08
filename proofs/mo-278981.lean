import OMAStatements.S_mo_278981

open OMA.S_mo_278981

private def auxP {m : ℕ} : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      ![![1, 1], ![-Complex.I, Complex.I]] p.2 q.2
    else
      0

noncomputable def auxQ {m : ℕ} : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      ![![(2 : ℂ)⁻¹, Complex.I / 2], ![(2 : ℂ)⁻¹, -Complex.I / 2]] p.2 q.2
    else
      0

private def auxS {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  H.map (starRingEnd ℂ)

private def auxC {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q => (Hreal H p q : ℂ)

private def auxD {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ :=
  fun p q =>
    if p.2 = q.2 then
      ![![H p.1 q.1, 0], ![0, auxS H p.1 q.1]] p.2 q.2
    else
      0

set_option maxHeartbeats 1000000 in
private lemma auxP_mul_auxQ {m : ℕ} :
    (auxP (m := m)) * (auxQ (m := m)) = 1 := by
  ext p q
  rcases p with ⟨j, a⟩
  rcases q with ⟨k, b⟩
  by_cases hjk : j = k
  · subst k
    fin_cases a <;> fin_cases b <;>
      simp [auxP, auxQ, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;>
      ring_nf <;>
      norm_num [Complex.I_sq]
  · fin_cases a <;> fin_cases b <;>
      simp [auxP, auxQ, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, hjk]

set_option maxHeartbeats 1000000 in
private lemma auxQ_mul_auxC {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (auxQ (m := m)) * auxC H = auxD H * (auxQ (m := m)) := by
  ext p q
  rcases p with ⟨j, a⟩
  rcases q with ⟨k, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [auxQ, auxC, auxD, auxS, Hreal, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    ring

private def sumProdEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun x :=
    match x with
    | Sum.inl j => (j, 0)
    | Sum.inr j => (j, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by
    cases x <;> simp
  right_inv p := by
    rcases p with ⟨j, a⟩
    fin_cases a <;> simp

set_option maxHeartbeats 1000000 in
private lemma auxD_det {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (auxD H).det = H.det * (auxS H).det := by
  have hEq :
      auxD H =
        Matrix.reindex (sumProdEquiv m) (sumProdEquiv m)
          (Matrix.fromBlocks H 0 0 (auxS H)) := by
    ext p q
    rcases p with ⟨j, a⟩
    rcases q with ⟨k, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [auxD, auxS, sumProdEquiv, Matrix.reindex, Matrix.fromBlocks]
  calc
    (auxD H).det =
        (Matrix.reindex (sumProdEquiv m) (sumProdEquiv m)
          (Matrix.fromBlocks H 0 0 (auxS H))).det := by rw [hEq]
    _ = (Matrix.fromBlocks H 0 0 (auxS H)).det :=
      Matrix.det_reindex_self (sumProdEquiv m) _
    _ = H.det * (auxS H).det := by rw [Matrix.det_fromBlocks_zero₂₁]

set_option maxHeartbeats 1000000 in
private lemma auxC_det_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (auxC H).det = H.det * (auxS H).det := by
  have hmul := congrArg
    (fun M : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ => M.det)
    (auxQ_mul_auxC H)
  simp only [Matrix.det_mul] at hmul
  have hPQdet :
      (auxP (m := m)).det * (auxQ (m := m)).det = 1 := by
    have h := congrArg
      (fun M : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ => M.det)
      (auxP_mul_auxQ (m := m))
    simpa only [Matrix.det_mul, Matrix.det_one] using h
  have hQ : (auxQ (m := m)).det ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hPQdet
    exact zero_ne_one hPQdet
  apply mul_right_cancel₀ hQ
  calc
    (auxC H).det * (auxQ (m := m)).det =
        (auxQ (m := m)).det * (auxC H).det := mul_comm _ _
    _ = (auxD H).det * (auxQ (m := m)).det := hmul
    _ = (H.det * (auxS H).det) * (auxQ (m := m)).det := by rw [auxD_det]

set_option maxHeartbeats 1000000 in
private lemma auxC_det_cast {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    (auxC H).det = ((Hreal H).det : ℂ) := by
  have h : auxC H = (Hreal H).map Complex.ofRealHom := by
    ext i j
    rfl
  rw [h]
  exact (RingHom.map_det Complex.ofRealHom (Hreal H)).symm

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  change H.conjTranspose = H at hH
  have hST : (auxS H).transpose = H := by
    calc
      (auxS H).transpose = H.conjTranspose := by
        ext i j
        simp [auxS, Matrix.conjTranspose_apply]
      _ = H := hH
  have hdetS : (auxS H).det = H.det := by
    calc
      (auxS H).det = (auxS H).transpose.det := (Matrix.det_transpose _).symm
      _ = H.det := by rw [hST]
  have hmap : (auxS H).det = (starRingEnd ℂ) H.det := by
    change (H.map (starRingEnd ℂ)).det = (starRingEnd ℂ) H.det
    exact (RingHom.map_det (starRingEnd ℂ) H).symm
  have hz : (starRingEnd ℂ) H.det = H.det := hmap.symm.trans hdetS
  have him : H.det.im = 0 := by
    have hi := congrArg Complex.im hz
    simp at hi
    linarith
  refine ⟨him, ?_⟩
  have hCdet : (auxC H).det = H.det * (starRingEnd ℂ) H.det := by
    rw [auxC_det_eq, hmap]
  have hdet_re : H.det = (H.det.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hstar : (starRingEnd ℂ) H.det = (H.det.re : ℂ) := by
    rw [hdet_re]
    apply Complex.ext <;> simp
  have hcast : ((Hreal H).det : ℂ) = (H.det.re : ℂ) ^ 2 := by
    rw [← auxC_det_cast, hCdet]
    calc
      H.det * (starRingEnd ℂ) H.det =
          (H.det.re : ℂ) * (starRingEnd ℂ) H.det :=
        congrArg (fun z : ℂ => z * (starRingEnd ℂ) H.det) hdet_re
      _ = (H.det.re : ℂ) * (H.det.re : ℂ) := by rw [hstar]
      _ = (H.det.re : ℂ) ^ 2 := by ring
  have hcast' : ((Hreal H).det : ℂ) = (((H.det.re) ^ 2 : ℝ) : ℂ) := by
    simpa using hcast
  exact (Complex.ofReal_inj).mp hcast'
