import OMAStatements.S_mo_219176

open OMA.S_mo_219176 Equiv

section Refl

variable {α : Type*} [DecidableEq α]

lemma mo219176_entry (σ : Perm α) (i j : α) :
    (σ.permMatrix ℂ - 1) i j = (if σ i = j then (1 : ℂ) else 0) - (if i = j then 1 else 0) := by
  simp [Matrix.sub_apply, PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.Perm.permMatrix]

lemma mo219176_swap_mat (x y : α) (hxy : x ≠ y) :
    (swap x y).permMatrix ℂ - 1 =
      Matrix.vecMulVec (-(Pi.single x (1 : ℂ) - Pi.single y 1)) (Pi.single x (1 : ℂ) - Pi.single y 1) := by
  ext i j
  rw [mo219176_entry]
  simp only [Matrix.vecMulVec_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hi : i = x <;> by_cases hj : j = x <;> by_cases hi' : i = y <;> by_cases hj' : j = y <;>
    simp_all [swap_apply_def] <;> aesop

variable [Fintype α]

lemma mo219176_col_mem (σ : Perm α) (j : α) :
    (fun i => (if σ i = j then (1 : ℂ) else 0) - (if i = j then 1 else 0)) ∈
      LinearMap.range (σ.permMatrix ℂ - 1).mulVecLin := by
  refine ⟨Pi.single j 1, ?_⟩
  ext i
  simp [Pi.single_apply]

lemma mo219176_refl_swap {n : ℕ} (x y : Fin n) (hxy : x ≠ y) : OMA.S_mo_219176.IsRefl (swap x y) := by
  unfold OMA.S_mo_219176.IsRefl
  apply le_antisymm
  · rw [mo219176_swap_mat x y hxy]
    exact Matrix.rank_vecMulVec_le _ _
  · have hm := mo219176_col_mem (swap x y) x
    have hne : (fun i => (if swap x y i = x then (1 : ℂ) else 0) - (if i = x then 1 else 0)) ≠ 0 := by
      intro h
      have := congrFun h x
      simp [hxy.symm, swap_apply_left] at this
    have : LinearMap.range ((swap x y).permMatrix ℂ - 1).mulVecLin ≠ ⊥ := by
      intro h
      rw [h] at hm
      exact hne (by simpa using hm)
    exact Submodule.one_le_finrank_iff.mpr this


lemma mo219176_two_moved (σ : Perm α) (h : (σ.permMatrix ℂ - 1).rank = 1) (j k : α) (hjk : j ≠ k)
    (hj : σ j ≠ j) (hk : σ k ≠ k) : σ j = k ∧ σ k = j := by
  have hjs : σ.symm j ≠ j := by
    intro e
    apply hj
    have := congrArg σ e
    simpa using this.symm
  have hks : σ.symm k ≠ k := by
    intro e
    apply hk
    have := congrArg σ e
    simpa using this.symm
  have h1 : Module.finrank ℂ (LinearMap.range (σ.permMatrix ℂ - 1).mulVecLin) = 1 := h
  have hnz : (⟨_, mo219176_col_mem σ j⟩ : LinearMap.range (σ.permMatrix ℂ - 1).mulVecLin) ≠ 0 := by
    intro e
    have := congrFun (congrArg Subtype.val e) (σ.symm j)
    simp [hjs] at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp h1 ⟨_, mo219176_col_mem σ k⟩
  have hc' : ∀ i, c * ((if σ i = j then (1 : ℂ) else 0) - (if i = j then 1 else 0)) =
      (if σ i = k then (1 : ℂ) else 0) - (if i = k then 1 else 0) := by
    intro i
    have := congrFun (congrArg Subtype.val hc) i
    simpa using this
  have e1 := hc' j
  have e2 := hc' (σ.symm j)
  have e3 := hc' (σ.symm k)
  simp [hj, hjk, hjs] at e1 e2
  simp [hks, hjk.symm] at e3
  have hc1 : σ.symm k = j := by
    by_contra hne
    simp [hne] at e3
  rw [if_pos hc1] at e3
  have hcm : c = -1 := by linear_combination -e3
  have hA : σ j = k := by
    by_contra hne
    rw [if_neg hne, hcm] at e1
    norm_num at e1
  have hB : σ.symm j = k := by
    by_contra hne
    rw [if_neg hne, hcm] at e2
    norm_num at e2
  refine ⟨hA, ?_⟩
  rw [← hB]
  simp


lemma mo219176_swap_of_rank (σ : Perm α) (h : (σ.permMatrix ℂ - 1).rank = 1) :
    ∃ x y, x ≠ y ∧ σ = swap x y := by
  have hne : ∃ j, σ j ≠ j := by
    by_contra hall
    push Not at hall
    have h1 : σ = 1 := by
      ext x
      exact hall x
    rw [h1, Matrix.permMatrix_one, sub_self, Matrix.rank_zero] at h
    exact absurd h (by norm_num)
  obtain ⟨j, hj⟩ := hne
  have hjk : j ≠ σ j := fun e => hj e.symm
  have hk : σ (σ j) ≠ σ j := fun e => hjk (σ.injective e).symm
  obtain ⟨-, hB⟩ := mo219176_two_moved σ h j (σ j) hjk hj hk
  refine ⟨j, σ j, hjk, ?_⟩
  ext x
  by_cases hx1 : x = j
  · subst hx1
    simp
  by_cases hx2 : x = σ j
  · rw [hx2, hB]
    simp
  rw [swap_apply_of_ne_of_ne hx1 hx2]
  by_contra hmov
  obtain ⟨hA, -⟩ := mo219176_two_moved σ h j x (Ne.symm hx1) hj hmov
  exact hx2 hA.symm

end Refl


section Grp

lemma mo219176_v1 (m : ℕ) : ((1 : Fin (m + 4)) : ℕ) = 1 := by
  simp

lemma mo219176_v2 (m : ℕ) : ((2 : Fin (m + 4)) : ℕ) = 2 := by
  simp

lemma mo219176_v3 (m : ℕ) : ((3 : Fin (m + 4)) : ℕ) = 3 := by
  simp

lemma mo219176_swap_props (m : ℕ) (a b : Fin (m + 4)) (ha : a.val < 4) (hb : b.val < 4)
    (hab : a.val < 2 ↔ b.val < 2) :
    (∀ x : Fin (m + 4), 4 ≤ x.val → swap a b x = x) ∧
    (∀ x : Fin (m + 4), (swap a b x).val < 2 ↔ x.val < 2) ∧
    (∀ x : Fin (m + 4), (2 ≤ (swap a b x).val ∧ (swap a b x).val < 4) ↔ (2 ≤ x.val ∧ x.val < 4)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x <;>
  · by_cases hxa : x = a
    · subst hxa
      simp [swap_apply_left]
      omega
    by_cases hxb : x = b
    · subst hxb
      simp [swap_apply_right]
      omega
    rw [swap_apply_of_ne_of_ne hxa hxb]
    try exact fun _ => rfl


lemma mo219176_H_props (m : ℕ) (σ : Perm (Fin (m + 4))) (hσ : σ ∈ H m) :
    (∀ x : Fin (m + 4), 4 ≤ x.val → σ x = x) ∧
    (∀ x : Fin (m + 4), (σ x).val < 2 ↔ x.val < 2) ∧
    (∀ x : Fin (m + 4), (2 ≤ (σ x).val ∧ (σ x).val < 4) ↔ (2 ≤ x.val ∧ x.val < 4)) := by
  have hv1 := mo219176_v1 m
  have hv2 := mo219176_v2 m
  have hv3 := mo219176_v3 m
  have hv0 : ((0 : Fin (m + 4)) : ℕ) = 0 := by simp
  unfold H at hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact mo219176_swap_props m 0 1 (by omega) (by omega) (by omega)
    · exact mo219176_swap_props m 2 3 (by omega) (by omega) (by omega)
  | one => exact ⟨fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun z hz => ?_, fun z => ?_, fun z => ?_⟩
    · simp [Perm.mul_apply, hy.1 z hz, hx.1 z hz]
    · simp only [Perm.mul_apply]
      rw [hx.2.1, hy.2.1]
    · simp only [Perm.mul_apply]
      rw [hx.2.2, hy.2.2]
  | inv x _ hx =>
    refine ⟨fun z hz => ?_, fun z => ?_, fun z => ?_⟩
    · rw [Perm.inv_eq_iff_eq]
      exact (hx.1 z hz).symm
    · rw [← hx.2.1 (x⁻¹ z)]
      simp
    · rw [← hx.2.2 (x⁻¹ z)]
      simp


lemma mo219176_conj (m : ℕ) (f : Perm (Fin (m + 4))) (h0 : f 0 = 2) (h1 : f 1 = 3) (h2 : f 2 = 0)
    (h3 : f 3 = 1) (σ : Perm (Fin (m + 4))) (hσ : σ ∈ H m) : f * σ * f⁻¹ ∈ H m := by
  unfold H at hσ ⊢
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [← swap_apply_apply, h0, h1]
      exact Subgroup.subset_closure (Or.inr rfl)
    · rw [← swap_apply_apply, h2, h3]
      exact Subgroup.subset_closure (Or.inl rfl)
  | one => simp
  | mul x y _ _ hx hy =>
    have : f * (x * y) * f⁻¹ = (f * x * f⁻¹) * (f * y * f⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : f * x⁻¹ * f⁻¹ = (f * x * f⁻¹)⁻¹ := by group
    rw [this]
    exact Subgroup.inv_mem _ hx

/-- the double transposition `(0 2)(1 3)` -/
def mo219176_c (m : ℕ) : Perm (Fin (m + 4)) := swap 0 2 * swap 1 3

lemma mo219176_c_vals (m : ℕ) : mo219176_c m 0 = 2 ∧ mo219176_c m 1 = 3 ∧ mo219176_c m 2 = 0 ∧
    mo219176_c m 3 = 1 := by
  have hv1 := mo219176_v1 m
  have hv2 := mo219176_v2 m
  have hv3 := mo219176_v3 m
  have hv0 : ((0 : Fin (m + 4)) : ℕ) = 0 := by simp
  unfold mo219176_c
  have ne : ∀ a b : Fin (m + 4), a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg Fin.val e)
  have n01 : (0 : Fin (m + 4)) ≠ 1 := ne _ _ (by omega)
  have n02 : (0 : Fin (m + 4)) ≠ 2 := ne _ _ (by omega)
  have n03 : (0 : Fin (m + 4)) ≠ 3 := ne _ _ (by omega)
  have n12 : (1 : Fin (m + 4)) ≠ 2 := ne _ _ (by omega)
  have n13 : (1 : Fin (m + 4)) ≠ 3 := ne _ _ (by omega)
  have n23 : (2 : Fin (m + 4)) ≠ 3 := ne _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne n01 n03, swap_apply_left]
  · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne n03.symm n23.symm]
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne n12.symm n23, swap_apply_right]
  · rw [Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne n01.symm n12]

lemma mo219176_c_mem (m : ℕ) : mo219176_c m ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m + 4)))) := by
  obtain ⟨h0, h1, h2, h3⟩ := mo219176_c_vals m
  rw [Subgroup.mem_normalizer_iff]
  intro σ
  refine ⟨mo219176_conj m _ h0 h1 h2 h3 σ, fun hσ => ?_⟩
  have hinv := mo219176_conj m (mo219176_c m)⁻¹ (by rw [Perm.inv_eq_iff_eq, h2]) (by rw [Perm.inv_eq_iff_eq, h3])
    (by rw [Perm.inv_eq_iff_eq, h0]) (by rw [Perm.inv_eq_iff_eq, h1]) _ hσ
  have : (mo219176_c m)⁻¹ * (mo219176_c m * σ * (mo219176_c m)⁻¹) * ((mo219176_c m)⁻¹)⁻¹ = σ := by group
  rw [this] at hinv
  exact hinv


lemma mo219176_key (m : ℕ) (g : Perm (Fin (m + 4)))
    (hN : g ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m + 4))))) (hR : OMA.S_mo_219176.IsRefl g) :
    ∀ x : Fin (m + 4), (g x).val < 2 ↔ x.val < 2 := by
  have hv1 := mo219176_v1 m
  have hv2 := mo219176_v2 m
  have hv3 := mo219176_v3 m
  have hv0 : ((0 : Fin (m + 4)) : ℕ) = 0 := by simp
  have n01 : (0 : Fin (m + 4)) ≠ 1 := fun e => by have := congrArg Fin.val e; omega
  obtain ⟨x, y, hxy, rfl⟩ := mo219176_swap_of_rank g hR
  have hs01 : swap (0 : Fin (m + 4)) 1 ∈ H m := Subgroup.subset_closure (Or.inl rfl)
  have hmem : swap x y * swap (0 : Fin (m + 4)) 1 * (swap x y)⁻¹ ∈ H m :=
    ((Subgroup.mem_normalizer_iff.mp hN) _).mp hs01
  rw [← swap_apply_apply] at hmem
  obtain ⟨P1, P2, P3⟩ := mo219176_H_props m _ hmem
  set p := swap x y 0 with hp
  set q := swap x y 1 with hq
  have hpq : p ≠ q := fun e => n01 ((swap x y).injective e)
  have hp4 : p.val < 4 := by
    by_contra hc
    have := P1 p (by omega)
    rw [swap_apply_left] at this
    exact hpq this.symm
  have hq4 : q.val < 4 := by
    by_contra hc
    have := P1 q (by omega)
    rw [swap_apply_right] at this
    exact hpq this
  have hB := P2 p
  rw [swap_apply_left] at hB
  have hC := P3 p
  rw [swap_apply_left] at hC
  have hpq2 : p.val < 2 ∧ q.val < 2 := by
    by_contra hcon
    have hp2 : 2 ≤ p.val ∧ 2 ≤ q.val := by omega
    have h0 : swap x y 0 ≠ 0 := fun e => by
      have := congrArg Fin.val e
      rw [← hp] at this
      omega
    have h1 : swap x y 1 ≠ 1 := fun e => by
      have := congrArg Fin.val e
      rw [← hq] at this
      omega
    have h0' := (swap_apply_ne_self_iff.mp h0).2
    have h1' := (swap_apply_ne_self_iff.mp h1).2
    rcases h0' with e0 | e0 <;> rcases h1' with e1 | e1
    · exact n01 (e0.trans e1.symm)
    · subst e0 e1
      rw [swap_apply_left] at hp
      have := congrArg Fin.val hp
      omega
    · subst e0 e1
      rw [swap_apply_right] at hp
      have := congrArg Fin.val hp
      omega
    · exact n01 (e0.trans e1.symm)
  intro z
  have hz0 : ∀ w : Fin (m + 4), swap x y w = p → w = 0 := fun w hw =>
    (swap x y).injective (hw.trans hp)
  have hz1 : ∀ w : Fin (m + 4), swap x y w = q → w = 1 := fun w hw =>
    (swap x y).injective (hw.trans hq)
  constructor
  · intro hz
    by_contra hz2
    have a1 : swap x y z ≠ p := fun e => by
      have := congrArg Fin.val (hz0 z e)
      omega
    have a2 : swap x y z ≠ q := fun e => by
      have := congrArg Fin.val (hz1 z e)
      omega
    have b1 : (swap x y z).val ≠ p.val := fun e => a1 (Fin.ext e)
    have b2 : (swap x y z).val ≠ q.val := fun e => a2 (Fin.ext e)
    have b3 : p.val ≠ q.val := fun e => hpq (Fin.ext e)
    omega
  · intro hz
    have h01 : z.val = 0 ∨ z.val = 1 := by omega
    rcases h01 with h | h
    · have : z = 0 := Fin.ext (by rw [h, hv0])
      rw [this, ← hp]
      exact hpq2.1
    · have : z = 1 := Fin.ext (by rw [h, hv1])
      rw [this, ← hq]
      exact hpq2.2

end Grp

theorem OMA.solution : type_of% @OMA.S_mo_219176.main := by
  intro m
  have hv1 := mo219176_v1 m
  have n01 : (0 : Fin (m + 4)) ≠ 1 := fun e => by have := congrArg Fin.val e; simp at this
  have n23 : (2 : Fin (m + 4)) ≠ 3 := fun e => by
    have := congrArg Fin.val e
    rw [mo219176_v2, mo219176_v3] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
    apply Subgroup.closure_mono
    rintro σ ⟨x, y, hxy, rfl⟩
    exact mo219176_refl_swap x y hxy
  · apply le_antisymm
    · rw [OMA.S_mo_219176.H]
      apply (Subgroup.closure_le _).mpr
      rintro g (rfl | rfl)
      · exact Subgroup.subset_closure
          ⟨Subgroup.subset_closure (Or.inl rfl), mo219176_refl_swap _ _ n01⟩
      · exact Subgroup.subset_closure
          ⟨Subgroup.subset_closure (Or.inr rfl), mo219176_refl_swap _ _ n23⟩
    · exact (Subgroup.closure_le _).mpr fun g hg => hg.1
  · intro heq
    have hc := mo219176_c_mem m
    rw [← heq] at hc
    have hle : Subgroup.closure {g : Perm (Fin (m + 4)) | g ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m + 4))))
        ∧ OMA.S_mo_219176.IsRefl g} ≤
        { carrier := {σ | ∀ x : Fin (m + 4), (σ x).val < 2 ↔ x.val < 2}
          mul_mem' := fun {a b} ha hb x => by
            simp only [Perm.mul_apply]
            rw [ha, hb]
          one_mem' := fun x => Iff.rfl
          inv_mem' := fun {a} ha x => by
            rw [← ha (a⁻¹ x)]
            simp } := by
      rw [Subgroup.closure_le]
      intro g hg
      exact mo219176_key m g hg.1 hg.2
    have := hle hc
    obtain ⟨h0, -⟩ := mo219176_c_vals m
    have h := this 0
    simp only [h0] at h
    rw [mo219176_v2] at h
    simp at h
