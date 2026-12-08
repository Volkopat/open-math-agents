import OMAStatements.S_mo_300559

open OMA.S_mo_300559

noncomputable def ffm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := fun i => ∑ j, A i j * x j ^ α

lemma ffm_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (α : ℝ)
    (hα : 0 < α) {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (i : Fin n) :
    ffm A α x i ≤ ffm A α y i := by
  unfold ffm
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx j) (hxy j) hα.le) (hA i j).le

lemma ffm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    ffm A α (fun j => t * x j) i = t ^ α * ffm A α x i := by
  unfold ffm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.mul_rpow ht (hx j)]
  ring

lemma ffm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 < A i j) (α : ℝ)
    (x : Fin n → ℝ) (i : Fin n) (hx : ∀ j, 0 ≤ x j) : 0 ≤ ffm A α x i := by
  unfold ffm
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j).le (Real.rpow_nonneg (hx j) _)

lemma ffm_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α c : ℝ) (i : Fin n) :
    ffm A α (fun _ => c) i = (∑ j, A i j) * c ^ α := by
  unfold ffm
  rw [Finset.sum_mul]

lemma rpow_split (α : ℝ) : ∀ x : ℝ, 0 < x → x ^ (1 - α) * x ^ α = x := by
  intro x hx
  rw [← Real.rpow_add hx]; simp

lemma ffm_fixed_unique {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {u w : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hw : ∀ i, 0 < w i) (hfu : ∀ i, ffm A α u i = u i)
    (hfw : ∀ i, ffm A α w i = w i) : ∀ i, u i ≤ w i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
    (fun i => u i / w i)
  set t := Finset.univ.sup' Finset.univ_nonempty (fun i => u i / w i) with ht
  have htpos : 0 < t := by rw [hi0]; exact div_pos (hu i0) (hw i0)
  have hle : ∀ i, u i ≤ t * w i := by
    intro i
    have h1 : u i / w i ≤ t := Finset.le_sup' (fun i => u i / w i) (Finset.mem_univ i)
    have := (div_le_iff₀ (hw i)).1 h1
    exact this
  have hmono : ∀ i, u i ≤ t ^ α * w i := by
    intro i
    have h1 := ffm_mono A hA α hα0 (x := u) (y := fun j => t * w j) (fun j => (hu j).le) hle i
    rw [ffm_smul A α htpos.le (fun j => (hw j).le), hfw, hfu] at h1
    exact h1
  have ht1 : t ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h2 : t ^ α < t ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hcon hα1
    rw [Real.rpow_one] at h2
    have h3 := hmono i0
    have h4 : u i0 = t * w i0 := by
      rw [hi0]; field_simp [(hw i0).ne']
    rw [h4] at h3
    have := lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right h2 (hw i0))
    exact lt_irrefl _ this
  intro i
  calc u i ≤ t * w i := hle i
    _ ≤ 1 * w i := mul_le_mul_of_nonneg_right ht1 (hw i).le
    _ = w i := one_mul _

lemma ffm_fixed_exists {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, ffm A α u i = u i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hr : ∀ i, 0 < ∑ j, A i j := fun i =>
    Finset.sum_pos (fun j _ => hA i j) Finset.univ_nonempty
  set r : Fin n → ℝ := fun i => ∑ j, A i j with hrdef
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ r i := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty r, ?_, fun i => Finset.inf'_le r (Finset.mem_univ i)⟩
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hr i
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, r i ≤ B := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty r, ?_, fun i => Finset.le_sup' r (Finset.mem_univ i)⟩
    exact lt_of_lt_of_le (hr ⟨0, hn⟩) (Finset.le_sup' r (Finset.mem_univ _))
  have hmB : m ≤ B := le_trans (hm ⟨0, hn⟩) (hB ⟨0, hn⟩)
  have h1a : 0 < 1 - α := by linarith
  set e : ℝ := m ^ (1 / (1 - α)) with he
  set M : ℝ := B ^ (1 / (1 - α)) with hM
  have he0 : 0 < e := Real.rpow_pos_of_pos hm0 _
  have hM0 : 0 < M := Real.rpow_pos_of_pos hB0 _
  have heM : e ≤ M := Real.rpow_le_rpow hm0.le hmB (by positivity)
  have he1 : e ^ (1 - α) = m := by
    rw [he, ← Real.rpow_mul hm0.le]; field_simp; simp
  have hM1 : M ^ (1 - α) = B := by
    rw [hM, ← Real.rpow_mul hB0.le]; field_simp; simp
  have hsplit := rpow_split α
  have hlow : ∀ i, e ≤ ffm A α (fun _ => e) i := by
    intro i
    rw [ffm_const]
    have : m * e ^ α ≤ r i * e ^ α :=
      mul_le_mul_of_nonneg_right (hm i) (Real.rpow_nonneg he0.le _)
    calc e = m * e ^ α := by rw [← he1]; exact (hsplit e he0).symm
      _ ≤ r i * e ^ α := this
  have hup : ∀ i, ffm A α (fun _ => M) i ≤ M := by
    intro i
    rw [ffm_const]
    have : r i * M ^ α ≤ B * M ^ α :=
      mul_le_mul_of_nonneg_right (hB i) (Real.rpow_nonneg hM0.le _)
    calc (∑ j, A i j) * M ^ α ≤ B * M ^ α := this
      _ = M := by rw [← hM1]; exact hsplit M hM0
  -- the set of sub-solutions in the box
  let S : Set (Fin n → ℝ) := {x | (∀ i, e ≤ x i ∧ x i ≤ M) ∧ ∀ i, x i ≤ ffm A α x i}
  have hS0 : (fun _ => e) ∈ S := ⟨fun i => ⟨le_rfl, heM⟩, hlow⟩
  let u : Fin n → ℝ := fun i => sSup ((fun x : Fin n → ℝ => x i) '' S)
  have hbdd : ∀ i, BddAbove ((fun x : Fin n → ℝ => x i) '' S) :=
    fun i => ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2⟩
  have hle_u : ∀ x ∈ S, ∀ i, x i ≤ u i := fun x hx i => le_csSup (hbdd i) ⟨x, hx, rfl⟩
  have hu_box : ∀ i, e ≤ u i ∧ u i ≤ M := by
    intro i
    refine ⟨le_trans le_rfl (hle_u _ hS0 i), csSup_le ⟨_, _, hS0, rfl⟩ ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact (hx.1 i).2
  have hu_pos : ∀ i, 0 < u i := fun i => lt_of_lt_of_le he0 (hu_box i).1
  have hsub : ∀ i, u i ≤ ffm A α u i := by
    intro i
    refine csSup_le ⟨_, _, hS0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (hx.2 i) (ffm_mono A hA α hα0 (fun j => he0.le.trans (hx.1 j).1)
      (fun j => hle_u x hx j) i)
  have hfu_box : ∀ i, e ≤ ffm A α u i ∧ ffm A α u i ≤ M := by
    intro i
    constructor
    · exact le_trans (hlow i) (ffm_mono A hA α hα0 (fun _ => he0.le) (fun j => (hu_box j).1) i)
    · exact le_trans (ffm_mono A hA α hα0 (fun j => (hu_pos j).le) (fun j => (hu_box j).2) i)
        (hup i)
  have hfS : ffm A α u ∈ S := by
    refine ⟨hfu_box, fun i => ?_⟩
    exact ffm_mono A hA α hα0 (fun j => (hu_pos j).le) hsub i
  refine ⟨u, hu_pos, fun i => le_antisymm ?_ (hsub i)⟩
  exact hle_u _ hfS i

lemma stretched_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (α : ℝ) (l : ℝ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (h : ∀ i, l * v i = ∑ j, A i j * (v j) ^ α) :
    0 < l ∧ ∀ i, 0 < v i := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < v k := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, v i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (hv i)
    rw [this] at hs; exact zero_ne_one hs
  have hpos : ∀ i, 0 < ∑ j, A i j * (v j) ^ α := by
    intro i
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => A i j * (v j) ^ α)
      (fun j _ => mul_nonneg (hA i j).le (Real.rpow_nonneg (hv j) _)) (Finset.mem_univ k))
    exact mul_pos (hA i k) (Real.rpow_pos_of_pos hk _)
  have hl : 0 < l := by
    by_contra hcon
    push Not at hcon
    have h1 : l * v k ≤ 0 := by nlinarith
    linarith [h k, hpos k]
  refine ⟨hl, fun i => ?_⟩
  have h2 : 0 < l * v i := by rw [h i]; exact hpos i
  by_contra hc
  have h3 : v i = 0 := le_antisymm (not_lt.1 hc) (hv i)
  rw [h3] at h2
  simp at h2

theorem OMA.solution : type_of% @OMA.S_mo_300559.main := by
  intro n hn A hA α hα0 hα1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu, hfu⟩ := ffm_fixed_exists hn A hA α hα0 hα1
  have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  set c : ℝ := (∑ i, u i)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hsu
  refine ⟨(c ^ (α - 1), fun i => c * u i), ⟨fun i => (mul_pos hc0 (hu i)).le, ?_, ?_⟩, ?_⟩
  · simp only
    rw [← Finset.mul_sum, hc]; exact inv_mul_cancel₀ hsu.ne'
  · intro i
    simp only
    have h1 := ffm_smul A α hc0.le (x := u) (fun j => (hu j).le) i
    rw [hfu] at h1
    have h2 : ffm A α (fun j => c * u j) i = ∑ j, A i j * (c * u j) ^ α := rfl
    rw [← h2, h1, ← mul_assoc, ← Real.rpow_add_one hc0.ne']
    ring_nf
  · rintro ⟨l, v⟩ ⟨hv, hs, h⟩
    simp only at hv hs h
    obtain ⟨hl, hvp⟩ := stretched_pos A hA α l v hv hs h
    have h1a : 0 < 1 - α := by linarith
    set κ : ℝ := l ^ (1 / (1 - α)) with hκ
    have hκ0 : 0 < κ := Real.rpow_pos_of_pos hl _
    have hκl : κ ^ (1 - α) = l := by
      rw [hκ, ← Real.rpow_mul hl.le]; field_simp; simp
    have hfix : ∀ i, ffm A α (fun j => κ * v j) i = κ * v i := by
      intro i
      rw [ffm_smul A α hκ0.le (fun j => (hvp j).le) i]
      have : ffm A α v i = l * v i := (h i).symm
      rw [this, ← hκl]
      calc κ ^ α * (κ ^ (1 - α) * v i) = (κ ^ (1 - α) * κ ^ α) * v i := by ring
        _ = κ * v i := by rw [rpow_split α κ hκ0]
    have hle1 := ffm_fixed_unique hn A hA α hα0 hα1 (u := fun j => κ * v j) (w := u)
      (fun j => mul_pos hκ0 (hvp j)) hu hfix hfu
    have hle2 := ffm_fixed_unique hn A hA α hα0 hα1 (u := u) (w := fun j => κ * v j)
      hu (fun j => mul_pos hκ0 (hvp j)) hfu hfix
    have heq : ∀ i, κ * v i = u i := fun i => le_antisymm (hle1 i) (hle2 i)
    have hsum : κ = ∑ i, u i := by
      have : ∑ i, κ * v i = ∑ i, u i := Finset.sum_congr rfl fun i _ => heq i
      rw [← Finset.mul_sum, hs, mul_one] at this
      exact this
    have hcκ : c = κ⁻¹ := by rw [hc, hsum]
    refine Prod.ext ?_ ?_
    · show l = c ^ (α - 1)
      rw [hcκ, Real.inv_rpow hκ0.le, ← Real.rpow_neg_one, ← Real.rpow_mul hκ0.le]
      rw [← hκl]
      congr 1
      ring
    · funext i
      show v i = c * u i
      rw [← heq i, hcκ, ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
