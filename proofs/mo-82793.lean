import OMAStatements.S_mo_82793

open OMA.S_mo_82793

namespace OMA.P82793

variable {R : Type} [CommRing R]

def S (N : ℕ → Matrix (Fin 2) (Fin 2) R) : ℕ → ℕ → Matrix (Fin 2) (Fin 2) R
  | _, 0 => 1
  | m, j + 1 => N (m + j) * S N m j

lemma S_succ_right (N : ℕ → Matrix (Fin 2) (Fin 2) R) (m j : ℕ) :
    S N m (j + 1) = S N (m + 1) j * N m := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have h1 : S N m (j + 1 + 1) = N (m + (j + 1)) * S N m (j + 1) := rfl
    have h2 : S N (m + 1) (j + 1) = N (m + 1 + j) * S N (m + 1) j := rfl
    rw [h1, ih, h2, Matrix.mul_assoc]
    have : m + (j + 1) = m + 1 + j := by omega
    rw [this]

lemma S_periodic (N : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hper : ∀ m, N (m + k) = N m)
    (m j : ℕ) : S N (m + k) j = S N m j := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have h1 : S N (m + k) (j + 1) = N (m + k + j) * S N (m + k) j := rfl
    have h2 : S N m (j + 1) = N (m + j) * S N m j := rfl
    rw [h1, h2, ih]
    have : m + k + j = (m + j) + k := by omega
    rw [this, hper]

lemma S_tr_det (N : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hper : ∀ m, N (m + k) = N m)
    (hk : 1 ≤ k) (m : ℕ) :
    (S N (m + 1) k).trace = (S N m k).trace ∧ (S N (m + 1) k).det = (S N m k).det := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : S N m (j + 1) = S N (m + 1) j * N m := S_succ_right N m j
  have h2 : S N (m + 1) (j + 1) = N m * S N (m + 1) j := by
    have : S N (m + 1) (j + 1) = N (m + 1 + j) * S N (m + 1) j := rfl
    rw [this]
    have e : m + 1 + j = m + (j + 1) := by omega
    rw [e, hper]
  rw [h1, h2]
  exact ⟨Matrix.trace_mul_comm _ _, Matrix.det_mul_comm _ _⟩

lemma S_tr_det0 (N : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hper : ∀ m, N (m + k) = N m)
    (hk : 1 ≤ k) (m : ℕ) :
    (S N m k).trace = (S N 0 k).trace ∧ (S N m k).det = (S N 0 k).det := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have := S_tr_det N k hper hk m
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

lemma sq_fin2 (P : Matrix (Fin 2) (Fin 2) R) :
    P * P = P.trace • P - P.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

def Nm (a b : R) (k : ℕ) (m : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![(if (m + 2) % k = 1 then a else 1),
     (if (m + 2) % k = 1 then b else if (m + 2) % k = 2 % k then a * b else b); 1, 0]

lemma Nm_periodic (a b : R) (k : ℕ) (m : ℕ) : Nm a b k (m + k) = Nm a b k m := by
  have : (m + k + 2) % k = (m + 2) % k := by
    rw [show m + k + 2 = (m + 2) + k by omega, Nat.add_mod_right]
  simp [Nm, this]

lemma det_S (a b : R) (k : ℕ) (hk : 2 ≤ k) :
    (S (Nm a b k) 0 k).det = (-1) ^ k * (a * b ^ k) := by
  have key : ∀ j : ℕ, j ≤ k → (S (Nm a b k) 0 j).det =
      ∏ i ∈ Finset.range j, (-(if (i + 2) % k = 1 then b else if (i + 2) % k = 2 % k then a * b else b)) := by
    intro j
    induction j with
    | zero => intro _; simp [S]
    | succ j ih =>
      intro hj
      have h : S (Nm a b k) 0 (j + 1) = Nm a b k (0 + j) * S (Nm a b k) 0 j := rfl
      rw [h, Matrix.det_mul, ih (by omega), Finset.prod_range_succ, mul_comm]
      congr 1
      simp [Nm, Matrix.det_fin_two]
  rw [key k le_rfl]
  have hd : ∀ i ∈ Finset.range k, (-(if (i + 2) % k = 1 then b else if (i + 2) % k = 2 % k then a * b else b))
      = (-b) * (if i = 0 then a else 1) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have h2k : 2 % k ≠ 1 := by
      by_cases h : k = 2
      · subst h; decide
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hiff : (i + 2) % k = 2 % k ↔ i = 0 := by
      constructor
      · intro h
        have h' : i ≡ 0 [MOD k] := Nat.ModEq.add_right_cancel' 2 h
        have h'' : i % k = 0 % k := h'
        rw [Nat.mod_eq_of_lt hik, Nat.zero_mod] at h''
        exact h''
      · intro h; subst h; simp
    by_cases h1 : (i + 2) % k = 1
    · have hi0 : i ≠ 0 := by
        intro h; subst h; exact h2k (by simpa using h1)
      rw [if_pos h1, if_neg hi0]; ring
    · by_cases h2 : i = 0
      · have : (i + 2) % k = 2 % k := hiff.mpr h2
        rw [if_neg h1, if_pos this, if_pos h2]; ring
      · have : ¬ (i + 2) % k = 2 % k := fun h => h2 (hiff.mp h)
        rw [if_neg h1, if_neg this, if_neg h2]; ring
  rw [Finset.prod_congr rfl hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have : ∏ i ∈ Finset.range k, (if i = 0 then a else 1) = a := by
    rw [Finset.prod_ite_eq' (Finset.range k) 0 (fun _ => a)]
    simp; omega
  rw [this, neg_pow]
  ring

end OMA.P82793

open OMA.P82793

theorem OMA.solution : type_of% @OMA.S_mo_82793.main := by
  intro R _ a b k hk
  set N : ℕ → Matrix (Fin 2) (Fin 2) R := Nm a b k with hN
  have hper : ∀ m, N (m + k) = N m := fun m => Nm_periodic a b k m
  refine ⟨(S N 0 k).trace, -(S N 0 k).det, ?_, ?_⟩
  · rw [hN, det_S a b k hk]; ring
  · intro f hf n hn
    set w : ℕ → Fin 2 → R := fun m => ![f (m + 1), f m] with hw
    have hstep : ∀ m, w (m + 1) = (N m).mulVec (w m) := by
      intro m
      have h := hf (m + 2) (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h
      ext i
      fin_cases i
      · simp [hw, hN, Nm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
      · simp [hw, hN, Nm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hS : ∀ m j, w (m + j) = (S N m j).mulVec (w m) := by
      intro m j
      induction j with
      | zero => simp [S]
      | succ j ih =>
        rw [← add_assoc, hstep, ih, Matrix.mulVec_mulVec]
        rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * k := ⟨n - 2 * k, by omega⟩
    have e1 : m + 2 * k - k = m + k := by omega
    have e2 : m + 2 * k - 2 * k = m := by omega
    rw [e1, e2]
    have htd := S_tr_det0 N k hper (by omega) m
    have hA : w (m + k) = (S N m k).mulVec (w m) := hS m k
    have hB : w (m + k + k) = (S N m k).mulVec (w (m + k)) := by
      rw [hS (m + k) k, S_periodic N k hper m k]
    have hC : w (m + k + k) = (S N m k).trace • w (m + k) - (S N m k).det • w m := by
      rw [hB, hA, Matrix.mulVec_mulVec, sq_fin2, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have := congrFun hC 1
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [htd.1, htd.2] at this
    have e3 : m + 2 * k = m + k + k := by omega
    rw [e3]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linear_combination this
