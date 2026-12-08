import OMAStatements.S_mo_377511

open OMA.S_mo_377511

namespace MO377511

/-- row expansion of the determinant over all index functions -/
lemma det_expand {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M.det = ∑ i : Fin N → Fin N, (∏ k : Fin N, M k (i k)) *
      (Matrix.of fun k l => if i k = l then (1 : ℂ) else 0).det := by
  have h1 : M.det = Matrix.detRowAlternating (fun k => M k) := rfl
  have h2 : (fun k => M k) = fun k => ∑ l : Fin N, M k l • (fun l' : Fin N => if l = l' then (1 : ℂ) else 0) := by
    funext k
    exact pi_eq_sum_univ (M k)
  have h3 := (Matrix.detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum
    (g := fun k l => M k l • (fun l' : Fin N => if l = l' then (1 : ℂ) else 0))
  rw [h1, h2]
  refine h3.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [AlternatingMap.coe_multilinearMap, AlternatingMap.map_smul_univ]
  rfl

/-- the alternating tensor -/
noncomputable def eps {N : ℕ} (i : Fin N → Fin N) : ℂ :=
  (Matrix.of fun k l => if i k = l then (1 : ℂ) else 0).det

lemma eps_id (N : ℕ) : eps (N := N) id = 1 := by
  have : (Matrix.of fun k l : Fin N => if id k = l then (1 : ℂ) else 0) = 1 := by
    ext k l
    simp [Matrix.one_apply]
  unfold eps
  rw [this, Matrix.det_one]

lemma act_eps {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det = 1) (j : Fin N → Fin N) :
    act g N eps j = eps j := by
  have h1 := det_expand (Matrix.of fun k l => g (j k) l)
  have h2 : (Matrix.of fun k l => g (j k) l) =
      (Matrix.of fun k l : Fin N => if j k = l then (1 : ℂ) else 0) * g := by
    ext k l
    simp [Matrix.mul_apply]
  have h3 : (Matrix.of fun k l => g (j k) l).det = eps j := by
    rw [h2, Matrix.det_mul, hg, mul_one]
    rfl
  unfold act
  exact (h3.symm.trans h1).symm

lemma act_scalar {N : ℕ} (c : ℂ) (n : ℕ) (v : (Fin n → Fin N) → ℂ) :
    act (c • (1 : Matrix (Fin N) (Fin N) ℂ)) n v = c ^ n • v := by
  funext j
  unfold act
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : ∃ k, j k ≠ i k := by
      by_contra h
      push Not at h
      exact hij (funext fun k => (h k).symm)
    obtain ⟨k, hk⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · simp
    · simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- tensor product of two tensors -/
def tens {N m1 m2 : ℕ} (v : (Fin m1 → Fin N) → ℂ) (w : (Fin m2 → Fin N) → ℂ) :
    (Fin (m1 + m2) → Fin N) → ℂ :=
  fun i => v (fun a => i (Fin.castAdd m2 a)) * w (fun b => i (Fin.natAdd m1 b))

lemma act_tens {N m1 m2 : ℕ} (g : Matrix (Fin N) (Fin N) ℂ)
    (v : (Fin m1 → Fin N) → ℂ) (w : (Fin m2 → Fin N) → ℂ) (j : Fin (m1 + m2) → Fin N) :
    act g (m1 + m2) (tens v w) j =
      act g m1 v (fun a => j (Fin.castAdd m2 a)) * act g m2 w (fun b => j (Fin.natAdd m1 b)) := by
  unfold act tens
  rw [← Equiv.sum_comp (Fin.appendEquiv m1 m2), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  ring

lemma tens_ne {N m1 m2 : ℕ} (v : (Fin m1 → Fin N) → ℂ) (w : (Fin m2 → Fin N) → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) : tens v w ≠ 0 := by
  intro h
  obtain ⟨i1, h1⟩ := Function.ne_iff.mp hv
  obtain ⟨i2, h2⟩ := Function.ne_iff.mp hw
  have := congrFun h (Fin.append i1 i2)
  simp only [tens, Fin.append_left, Fin.append_right, Pi.zero_apply] at this
  rcases mul_eq_zero.mp this with h3 | h3
  · exact h1 h3
  · exact h2 h3

lemma exists_inv {N : ℕ} (k : ℕ) :
    ∃ v : (Fin (N * k) → Fin N) → ℂ, v ≠ 0 ∧
      ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → act g (N * k) v = v := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun h => ?_, fun g _ => ?_⟩
    · exact one_ne_zero (congrFun h (fun i => i.elim0))
    · funext j
      simp [act]
  | succ k ih =>
    obtain ⟨v, hv, hinv⟩ := ih
    refine ⟨tens v eps, tens_ne v eps hv ?_, fun g hg => ?_⟩
    · intro h
      exact one_ne_zero ((eps_id N).symm.trans (congrFun h id))
    · funext j
      show act g (N * k + N) (tens v eps) j = tens v eps j
      rw [act_tens, act_eps g hg, show act g (N * k) v = v from hinv g hg]
      rfl

lemma scalar_mem {N : ℕ} (hN : 0 < N) :
    (Complex.exp (2 * Real.pi * Complex.I / N) • (1 : Matrix (Fin N) (Fin N) ℂ)) ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hp := Complex.isPrimitiveRoot_exp N hN.ne'
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]
    have h : Complex.exp (2 * Real.pi * Complex.I / N) *
        (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / N)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp.norm'_eq_one hN.ne']
      simp
    simp [h]
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact hp.pow_eq_one

end MO377511

open MO377511 in
theorem OMA.solution : type_of% @OMA.S_mo_377511.main := by
  intro N hN n hn
  constructor
  · rintro ⟨v, hv, hinv⟩
    have hp := Complex.isPrimitiveRoot_exp N hN.ne'
    have h1 := hinv _ (scalar_mem hN)
    rw [act_scalar] at h1
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : Complex.exp (2 * Real.pi * Complex.I / N) ^ n = 1 := by
      have : (Complex.exp (2 * Real.pi * Complex.I / N) ^ n - 1) * v i = 0 := by
        rw [sub_mul, h2, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hi
    exact hp.dvd_of_pow_eq_one n h3
  · rintro ⟨k, rfl⟩
    obtain ⟨v, hv, hinv⟩ := exists_inv (N := N) k
    exact ⟨v, hv, fun g hg => hinv g hg.2⟩
