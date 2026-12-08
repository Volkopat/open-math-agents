import OMAStatements.S_mo_303633

open OMA.S_mo_303633

section aux
variable {G : Type}

lemma snoc_cs {p : ℕ} (x : Fin (p + 1) → G) (h : G) (i : Fin p) :
    (Fin.snoc (α := fun _ => G) x h : Fin (p + 2) → G) i.castSucc.succ = x i.succ := by
  rw [Fin.succ_castSucc, Fin.snoc_castSucc]

lemma snoc_succ_aux {p : ℕ} (x : Fin (p + 1) → G) (h : G) :
    (fun i : Fin (p + 1) => (Fin.snoc (α := fun _ => G) x h : Fin (p + 2) → G) i.succ)
      = Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.succ) h := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp
  · rw [snoc_cs, Fin.snoc_castSucc]

lemma snoc_init_aux {p : ℕ} (x : Fin (p + 1) → G) (h : G) :
    (fun i : Fin (p + 1) => (Fin.snoc (α := fun _ => G) x h : Fin (p + 2) → G) i.castSucc) = x := by
  funext k
  simp

lemma snoc_contract_aux [Group G] {p : ℕ} (x : Fin (p + 1) → G) (h : G) (k : Fin p) :
    Fin.contractNth k.castSucc.castSucc (· * ·) (Fin.snoc (α := fun _ => G) x h : Fin (p + 2) → G)
      = Fin.snoc (α := fun _ => G) (Fin.contractNth k.castSucc (· * ·) x) h := by
  funext m
  refine Fin.lastCases ?_ (fun m => ?_) m
  · rw [Fin.contractNth_apply_of_gt]
    · simp
    · simp
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (m : ℕ) k with hm | hm | hm
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hm),
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hm)]
      simp
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using hm),
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using hm)]
      simp only [Fin.snoc_castSucc, snoc_cs]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hm),
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hm)]
      simp only [snoc_cs]

lemma snoc_contract_last [Group G] {p : ℕ} (x : Fin (p + 1) → G) (h : G) :
    Fin.contractNth (Fin.last p).castSucc (· * ·) (Fin.snoc (α := fun _ => G) x h : Fin (p + 2) → G)
      = Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) (x (Fin.last p) * h) := by
  funext m
  refine Fin.lastCases ?_ (fun m => ?_) m
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
    simp
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
    simp

end aux

theorem OMA.solution : type_of% @OMA.S_mo_303633.main := by
  intro G _ _ p σ
  funext x
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hrev : ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc)
      (x (Fin.last p) * h)) = ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) h) :=
    Equiv.sum_comp (Equiv.mulLeft (x (Fin.last p)))
      (fun h => σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) h))
  have hconst : ∑ _h : G, σ x = (Fintype.card G : ℚ) * σ x := by
    simp
  have key : ∑ h : G, cobar G (p + 1) σ (Fin.snoc (α := fun _ => G) x h)
      = ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.succ) h)
        + ∑ k : Fin p, (-1 : ℚ) ^ (k.val + 1) * ∑ h : G, σ (Fin.snoc (α := fun _ => G)
            (Fin.contractNth k.castSucc (· * ·) x) h)
        + (-1 : ℚ) ^ (p + 1) * ∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) h)
        + (-1 : ℚ) ^ (p + 2) * ((Fintype.card G : ℚ) * σ x) := by
    simp only [cobar, snoc_succ_aux, snoc_init_aux, Finset.sum_add_distrib,
      Fin.sum_univ_castSucc, snoc_contract_aux, snoc_contract_last, Fin.val_castSucc, Fin.val_last,
      ← Finset.mul_sum, ← hrev, hconst]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    ring
  simp only [Pi.add_apply, hom]
  rw [key]
  simp only [cobar]
  simp only [hom]
  have e : ∑ i : Fin p, (-1 : ℚ) ^ (i.val + 1) * ((-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) *
      ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth i.castSucc (· * ·) x) h))
      = (-1 : ℚ) ^ (p + 1) * (1 / (Fintype.card G : ℚ)) * ∑ k : Fin p, (-1 : ℚ) ^ (k.val + 1) *
        ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth k.castSucc (· * ·) x) h) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  have hsq : (-1 : ℚ) ^ (p + 1) * (-1 : ℚ) ^ (p + 1) = 1 := by
    rw [← pow_add, ← two_mul]
    exact Even.neg_one_pow (even_two_mul _)
  have h2 : (-1 : ℚ) ^ (p + 1 + 1) = -(-1 : ℚ) ^ (p + 1) := by ring
  rw [h2]
  generalize (-1 : ℚ) ^ (p + 1) = u at *
  generalize (∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.succ) h)) = A
  generalize (∑ k : Fin p, (-1 : ℚ) ^ (k.val + 1) *
        ∑ h : G, σ (Fin.snoc (α := fun _ => G) (Fin.contractNth k.castSucc (· * ·) x) h)) = B
  generalize (∑ h : G, σ (Fin.snoc (α := fun _ => G) (fun i : Fin p => x i.castSucc) h)) = C
  generalize (Fintype.card G : ℚ) = c at *
  field_simp
  linear_combination (σ x * c) * hsq
