import OMAStatements.S_mo_96597

/-! Column norms of `M = Σ W` (`W` orthogonal, known diagonal `Σ` with distinct `σᵢ²`).

Upper bound: `‖M eᵢ‖² = Σⱼ σⱼ² Wⱼᵢ²` and `Σⱼ Wⱼᵢ² = 1`, so the `n - 1` rows `Wᵀ eⱼ` (`j < n - 1`)
determine every column norm.

Lower bound: run the algorithm on `W = 1`. With at most `n - 2` queries there is a vector `e`
orthogonal to every queried vector having two nonzero coordinates `i ≠ j`. The Householder
reflection `Q = 1 - (2/‖e‖²) e eᵀ` is orthogonal, symmetric and fixes each queried vector, so the
algorithm sees the same answers for `Q` as for `1`. But the column norms of `Σ Q` at `i` and `j`
equal those of `Σ` only if `σᵢ² = σⱼ²`. -/

namespace OMA.P_mo_96597

open OMA.S_mo_96597 Matrix

theorem transcript_succ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ)) (t : ℕ) :
    transcript W step (t + 1) = transcript W step t ++ [answer W (step (transcript W step t))] :=
  rfl

theorem transcript_length {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ)) (t : ℕ) :
    (transcript W step t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [transcript_succ, ih]

theorem transcript_getD {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ)) (t j : ℕ) (hj : j < t) :
    (transcript W step t).getD j 0 = answer W (step (transcript W step j)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [transcript_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [List.getD_append _ _ _ _ (by rw [transcript_length]; exact h)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [transcript_length])]
      simp [transcript_length]

/-- The algorithm for the upper bound: the `t`-th query is `Wᵀ e_t`. -/
def stepU {n : ℕ} (h : List (Fin n → ℝ)) : Bool × (Fin n → ℝ) :=
  (true, fun a => if (a : ℕ) = h.length then 1 else 0)

/-- Its post-processing. -/
noncomputable def outU {n : ℕ} (σ : Fin n → ℝ) (h : List (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => Real.sqrt ((∑ j : Fin n, if (j : ℕ) = n - 1 then σ j ^ 2 else 0) +
    ∑ j : Fin n, if (j : ℕ) < n - 1 then
      (σ j ^ 2 - ∑ l : Fin n, if (l : ℕ) = n - 1 then σ l ^ 2 else 0) * (h.getD j 0 i) ^ 2
      else 0)

theorem upper {n : ℕ} (σ : Fin n → ℝ) : Computes σ (n - 1) stepU (outU σ) := by
  intro W hW
  rw [Matrix.mem_orthogonalGroup_iff'] at hW
  funext i
  simp only [outU, colNorms]
  congr 1
  set c := ∑ j : Fin n, if (j : ℕ) = n - 1 then σ j ^ 2 else 0 with hc_def
  have hrow : ∀ j : Fin n, (j : ℕ) < n - 1 →
      (transcript W stepU (n - 1)).getD j 0 i = W j i := by
    intro j hj
    rw [transcript_getD W stepU (n - 1) j hj]
    simp [answer, stepU, transcript_length, Matrix.mulVec, dotProduct, Fin.val_inj]
  have hunit : ∑ j, W j i ^ 2 = 1 := by
    have := congrFun (congrFun hW i) i
    simpa [Matrix.mul_apply, sq] using this
  have hc : ∀ j : Fin n, ¬ ((j : ℕ) < n - 1) → c = σ j ^ 2 := by
    intro j hj
    have hjn := j.isLt
    have hj' : (j : ℕ) = n - 1 := by omega
    rw [hc_def, Finset.sum_eq_single j]
    · simp [hj']
    · intro l _ hl
      rw [if_neg]
      intro h
      exact hl (Fin.ext (h.trans hj'.symm))
    · simp
  calc c + ∑ j : Fin n, (if (j : ℕ) < n - 1 then
          (σ j ^ 2 - c) * ((transcript W stepU (n - 1)).getD j 0 i) ^ 2 else 0)
      = ∑ j : Fin n, (c * W j i ^ 2 + if (j : ℕ) < n - 1 then (σ j ^ 2 - c) * W j i ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hunit, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rw [hrow j h]
        · rfl
    _ = ∑ j, (Matrix.diagonal σ * W) j i ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diagonal_mul]
        split_ifs with h
        · ring
        · rw [hc j h]
          ring

theorem exists_orth {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Fin n → ℝ)
    (h : Fintype.card ι < n) : ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ t, u t ⬝ᵥ x = 0 := by
  let f := (Matrix.of u).mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Fintype.card ι := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  have h3 : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have h4 : LinearMap.ker f ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h1
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  refine ⟨x, hx0, fun t => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hx) t
  simpa [f, Matrix.mulVec, dotProduct] using this

/-- The Householder reflection along `e`. -/
noncomputable def refl {n : ℕ} (e : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - 2 / (∑ l, e l ^ 2) * (e a * e b)

theorem refl_transpose {n : ℕ} (e : Fin n → ℝ) : (refl e)ᵀ = refl e := by
  ext a b
  simp only [Matrix.transpose_apply, refl, Matrix.of_apply]
  by_cases h : a = b
  · subst h
    rfl
  · rw [if_neg (Ne.symm h), if_neg h, mul_comm (e b)]

theorem refl_mulVec {n : ℕ} (e v : Fin n → ℝ) (hv : e ⬝ᵥ v = 0) : refl e *ᵥ v = v := by
  ext a
  simp only [Matrix.mulVec, dotProduct, refl, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∑ b, 2 / (∑ l, e l ^ 2) * (e a * e b) * v b
      = 2 / (∑ l, e l ^ 2) * e a * ∑ b, e b * v b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hv' : ∑ b, e b * v b = 0 := hv
  rw [h2, hv']
  simp

theorem refl_mul_self {n : ℕ} (e : Fin n → ℝ) (hs : (∑ l, e l ^ 2) ≠ 0) :
    refl e * refl e = 1 := by
  ext a b
  set s := ∑ l, e l ^ 2 with hs_def
  simp only [Matrix.mul_apply, refl, Matrix.of_apply, Matrix.one_apply]
  have key : ∀ l, ((if a = l then (1 : ℝ) else 0) - 2 / s * (e a * e l)) *
      ((if l = b then 1 else 0) - 2 / s * (e l * e b))
      = (2 / s) ^ 2 * (e a * e b) * e l ^ 2 +
        (if l = a then ((if a = b then 1 else 0) - 2 / s * (e a * e b)) else 0) +
        (if l = b then -(2 / s) * (e a * e b) else 0) := by
    intro l
    by_cases h1 : l = a <;> by_cases h2 : l = b
    · subst h1
      subst h2
      simp
      ring
    · subst h1
      simp [h2]
      ring
    · subst h2
      simp [h1, Ne.symm h1]
      ring
    · simp [h1, h2, Ne.symm h1]
      ring
  rw [Finset.sum_congr rfl (fun l _ => key l)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, if_true]
  field_simp
  ring

theorem refl_colsq {n : ℕ} (σ e : Fin n → ℝ) (a : Fin n) :
    ∑ l, (Matrix.diagonal σ * refl e) l a ^ 2 =
      σ a ^ 2 + 2 / (∑ l, e l ^ 2) * e a ^ 2 *
        (2 / (∑ l, e l ^ 2) * (∑ l, σ l ^ 2 * e l ^ 2) - 2 * σ a ^ 2) := by
  set s := ∑ l, e l ^ 2 with hs_def
  simp only [Matrix.diagonal_mul, refl, Matrix.of_apply]
  have key : ∀ l, (σ l * ((if l = a then (1 : ℝ) else 0) - 2 / s * (e l * e a))) ^ 2 =
      (2 / s) ^ 2 * e a ^ 2 * (σ l ^ 2 * e l ^ 2) +
        (if l = a then σ a ^ 2 * (1 - 2 * (2 / s) * e a ^ 2) else 0) := by
    intro l
    by_cases h : l = a
    · subst h
      simp
      ring
    · simp [h]
      ring
  rw [Finset.sum_congr rfl (fun l _ => key l), Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, if_true]
  ring

theorem lower {n : ℕ} (σ : Fin n → ℝ) (hσ : Function.Injective fun i => σ i ^ 2) (k : ℕ)
    (hk : k + 2 ≤ n) (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (output : List (Fin n → ℝ) → Fin n → ℝ) : ¬ Computes σ k step output := by
  intro hC
  let u : Fin k → Fin n → ℝ := fun t => (step (transcript 1 step t)).2
  obtain ⟨c, hc0, hc⟩ := exists_orth u (by simp; omega)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc0
  let u' : Option (Fin k) → Fin n → ℝ := fun o => match o with
    | none => Pi.single i 1
    | some t => u t
  obtain ⟨d, hd0, hd⟩ := exists_orth u' (by simp; omega)
  have hdi : d i = 0 := by simpa [u'] using hd none
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.mp hd0
  have hij : i ≠ j := by
    rintro rfl
    exact hj hdi
  obtain ⟨e, he, hei, hej⟩ : ∃ e : Fin n → ℝ, (∀ t, u t ⬝ᵥ e = 0) ∧ e i ≠ 0 ∧ e j ≠ 0 := by
    by_cases hcj : c j = 0
    · refine ⟨c + d, fun t => ?_, ?_, ?_⟩
      · rw [dotProduct_add, hc t, show u t ⬝ᵥ d = 0 from hd (some t)]
        simp
      · simp [hdi, hi]
      · simp [hcj, hj]
    · exact ⟨c, hc, hi, hcj⟩
  have hs : (∑ l, e l ^ 2) ≠ 0 := by
    have : 0 < ∑ l, e l ^ 2 := by
      calc (0 : ℝ) < e i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hei))
        _ ≤ ∑ l, e l ^ 2 :=
          Finset.single_le_sum (fun l _ => sq_nonneg (e l)) (Finset.mem_univ i)
    exact this.ne'
  have hQ : refl e ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, refl_transpose, refl_mul_self e hs]
  have hT : ∀ t, t ≤ k → transcript (refl e) step t = transcript 1 step t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hv : e ⬝ᵥ (step (transcript 1 step t)).2 = 0 := by
        rw [dotProduct_comm]
        exact he ⟨t, by omega⟩
      have hans : answer (refl e) (step (transcript 1 step t)) =
          answer 1 (step (transcript 1 step t)) := by
        unfold answer
        split_ifs
        · rw [refl_transpose, refl_mulVec e _ hv, Matrix.transpose_one, Matrix.one_mulVec]
        · rw [refl_mulVec e _ hv, Matrix.one_mulVec]
      rw [transcript_succ, transcript_succ, ih (by omega), hans]
  have h1 := hC 1 (one_mem _)
  have h2 := hC (refl e) hQ
  rw [hT k le_rfl, h1] at h2
  have hcol : ∀ a, σ a ^ 2 = ∑ l, (Matrix.diagonal σ * refl e) l a ^ 2 := by
    intro a
    have := congrFun h2 a
    simp only [colNorms] at this
    rw [Real.sqrt_inj (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
    rw [← this, Matrix.mul_one, Finset.sum_eq_single a]
    · simp
    · intro l _ hl
      simp [Matrix.diagonal_apply_ne _ hl]
    · simp
  have hia := hcol i
  have hja := hcol j
  rw [refl_colsq] at hia hja
  set r := 2 / ∑ l, e l ^ 2 with hr_def
  set lam := ∑ l, σ l ^ 2 * e l ^ 2 with hlam_def
  have hr : r ≠ 0 := div_ne_zero two_ne_zero hs
  have e1 : r * lam - 2 * σ i ^ 2 = 0 := by
    have : r * e i ^ 2 * (r * lam - 2 * σ i ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero hr (pow_ne_zero 2 hei))
    · exact h
  have e2 : r * lam - 2 * σ j ^ 2 = 0 := by
    have : r * e j ^ 2 * (r * lam - 2 * σ j ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero hr (pow_ne_zero 2 hej))
    · exact h
  exact hij (hσ (show σ i ^ 2 = σ j ^ 2 by linarith))

end OMA.P_mo_96597

theorem OMA.solution : type_of% @OMA.S_mo_96597.main :=
  fun _ σ hσ => ⟨⟨_, _, OMA.P_mo_96597.upper σ⟩,
    fun k hk step output => OMA.P_mo_96597.lower σ hσ k hk step output⟩
