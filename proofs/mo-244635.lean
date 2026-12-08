import OMAStatements.S_mo_244635

open OMA.S_mo_244635

namespace Aux244635

def V : Fin 12 → ℤ × ℤ :=
  ![(-6, -4), (-4, -6), (-2, -6), (2, -4), (4, -2), (6, 2), (6, 4), (4, 6), (2, 6), (-2, 4), (-4, 2),
    (-6, -2)]

def A : Fin 12 → ℤ × ℤ :=
  ![(1, -1), (1, 0), (2, 1), (1, 1), (1, 2), (0, 1), (-1, 1), (-1, 0), (-2, -1), (-1, -1), (-1, -2),
    (0, -1)]

def T : Set (ℝ × ℝ) := Set.range (fun k : Fin 12 => lat (V k))

def PP : Set (ℝ × ℝ) := convexHull ℝ T

def e (k : Fin 12) (x : ℝ × ℝ) : ℝ :=
  (A k).1 * (x.2 - (V k).2) - (A k).2 * (x.1 - (V k).1)

def sc (k : Fin 12) (x : ℝ × ℝ) : ℝ := (V k).1 * x.2 - (V k).2 * x.1

lemma hull_ineq {S : Set (ℝ × ℝ)} (c1 c2 c3 : ℝ) (h : ∀ w ∈ S, 0 ≤ c1 * w.1 + c2 * w.2 + c3) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ c1 * x.1 + c2 * x.2 + c3 := by
  intro x hx
  have hc : Convex ℝ {x : ℝ × ℝ | 0 ≤ c1 * x.1 + c2 * x.2 + c3} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    have h3 : c3 = a * c3 + b * c3 := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha hp, mul_nonneg hb hq]
  exact convexHull_min h hc hx

lemma conv3 {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {p q r : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C)
    (hr : r ∈ C) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • p + b • q + c • r ∈ C := by
  have := hC.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![a, b, c]) (z := ![p, q, r])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

lemma V_mem (k : Fin 12) : lat (V k) ∈ PP := subset_convexHull ℝ T ⟨k, rfl⟩

lemma mid_mem (j l : Fin 12) :
    (1 / 2 : ℝ) • lat (V j) + (1 / 2 : ℝ) • lat (V l) ∈ PP :=
  (convex_convexHull ℝ T) (V_mem j) (V_mem l) (by norm_num) (by norm_num) (by norm_num)

lemma zero_mem : ((0 : ℝ), (0 : ℝ)) ∈ PP := by
  have := mid_mem 0 6
  have e0 : (1 / 2 : ℝ) • lat (V 0) + (1 / 2 : ℝ) • lat (V 6) = ((0 : ℝ), (0 : ℝ)) := by
    ext <;> simp [lat, V]
  rwa [e0] at this

lemma int_e : ∀ k j : Fin 12, 0 ≤ (A k).1 * ((V j).2 - (V k).2) - (A k).2 * ((V j).1 - (V k).1) := by
  decide

lemma int_D : ∀ k : Fin 12, 0 < (V k).1 * (V (k + 1)).2 - (V k).2 * (V (k + 1)).1 := by decide

lemma int_V1 : ∀ k : Fin 12, (V (k + 1)).1 = (V k).1 + 2 * (A k).1 ∧
    (V (k + 1)).2 = (V k).2 + 2 * (A k).2 := by decide

lemma int_V6 : ∀ k : Fin 12, (V (k + 6)).1 = -(V k).1 ∧ (V (k + 6)).2 = -(V k).2 := by decide

lemma int_det : ∀ k : Fin 12, (A k).1 * (-(A (k - 1))).2 - (A k).2 * (-(A (k - 1))).1 = 1 := by
  decide

lemma int_Vp : ∀ k : Fin 12, (V (k - 1)).1 = (V k).1 - 2 * (A (k - 1)).1 ∧
    (V (k - 1)).2 = (V k).2 - 2 * (A (k - 1)).2 := by decide

lemma int_s : ∀ k j : Fin 12,
    0 ≤ ((V j).1 - (V k).1) * (-(A (k - 1))).2 - ((V j).2 - (V k).2) * (-(A (k - 1))).1 := by
  decide

lemma int_t : ∀ k j : Fin 12,
    0 ≤ (A k).1 * ((V j).2 - (V k).2) - (A k).2 * ((V j).1 - (V k).1) := int_e

lemma hull_e (k : Fin 12) : ∀ x ∈ PP, 0 ≤ e k x := by
  intro x hx
  have h := hull_ineq (S := T) (-((A k).2 : ℝ)) ((A k).1 : ℝ)
    (((A k).2 : ℝ) * (V k).1 - ((A k).1 : ℝ) * (V k).2) ?_ x hx
  · unfold e; linarith
  · rintro w ⟨j, rfl⟩
    have := int_e k j
    have h2 : (0 : ℝ) ≤ ((A k).1 : ℝ) * (((V j).2 : ℝ) - (V k).2) - ((A k).2 : ℝ) *
        (((V j).1 : ℝ) - (V k).1) := by exact_mod_cast this
    simp only [lat]
    linarith

lemma sc_add6 (k : Fin 12) (x : ℝ × ℝ) : sc (k + 6) x = - sc k x := by
  obtain ⟨h1, h2⟩ := int_V6 k
  unfold sc
  rw [show (((V (k + 6)).1 : ℤ) : ℝ) = -((V k).1 : ℝ) by exact_mod_cast h1,
    show (((V (k + 6)).2 : ℤ) : ℝ) = -((V k).2 : ℝ) by exact_mod_cast h2]
  ring

lemma sector (k : Fin 12) (x : ℝ × ℝ) (h1 : 0 ≤ sc k x) (h2 : sc (k + 1) x ≤ 0) (h3 : 0 ≤ e k x) :
    x ∈ PP := by
  have hD : (0 : ℝ) < ((V k).1 : ℝ) * (V (k + 1)).2 - ((V k).2 : ℝ) * (V (k + 1)).1 := by
    exact_mod_cast int_D k
  obtain ⟨v1, v2⟩ := int_V1 k
  have v1' : (((V (k + 1)).1 : ℤ) : ℝ) = (V k).1 + 2 * (A k).1 := by exact_mod_cast v1
  have v2' : (((V (k + 1)).2 : ℤ) : ℝ) = (V k).2 + 2 * (A k).2 := by exact_mod_cast v2
  set D : ℝ := ((V k).1 : ℝ) * (V (k + 1)).2 - ((V k).2 : ℝ) * (V (k + 1)).1 with hDdef
  unfold sc at h1 h2
  unfold e at h3
  have hα : 0 ≤ (x.1 * (V (k + 1)).2 - x.2 * (V (k + 1)).1) / D := by
    apply div_nonneg _ hD.le
    linarith
  have hβ : 0 ≤ (((V k).1 : ℝ) * x.2 - ((V k).2 : ℝ) * x.1) / D := by
    apply div_nonneg h1 hD.le
  have hγ : 0 ≤ 1 - (x.1 * (V (k + 1)).2 - x.2 * (V (k + 1)).1) / D -
      (((V k).1 : ℝ) * x.2 - ((V k).2 : ℝ) * x.1) / D := by
    rw [sub_sub, ← add_div, sub_nonneg, div_le_one hD]
    rw [hDdef]
    rw [v1', v2'] at *
    nlinarith
  have key := conv3 (convex_convexHull ℝ T) (V_mem k) (V_mem (k + 1)) zero_mem hα hβ hγ
    (by ring)
  have hD0 : D ≠ 0 := hD.ne'
  have hx : x = ((x.1 * (V (k + 1)).2 - x.2 * (V (k + 1)).1) / D) • lat (V k) +
      ((((V k).1 : ℝ) * x.2 - ((V k).2 : ℝ) * x.1) / D) • lat (V (k + 1)) +
      (1 - (x.1 * (V (k + 1)).2 - x.2 * (V (k + 1)).1) / D -
        (((V k).1 : ℝ) * x.2 - ((V k).2 : ℝ) * x.1) / D) • ((0 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp only [lat, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD0, hDdef]
      ring
    · simp only [lat, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD0, hDdef]
      ring
  rw [hx]
  exact key

lemma Hrep_sub (x : ℝ × ℝ) (h : ∀ k, 0 ≤ e k x) : x ∈ PP := by
  have key : ∃ k : Fin 12, 0 ≤ sc k x ∧ sc (k + 1) x ≤ 0 := by
    have h6 := sc_add6 0 x
    norm_num at h6
    rcases le_total 0 (sc 0 x) with a0 | a0
    · rcases le_total (sc 1 x) 0 with a1 | a1
      · exact ⟨0, a0, a1⟩
      rcases le_total (sc 2 x) 0 with a2 | a2
      · exact ⟨1, a1, a2⟩
      rcases le_total (sc 3 x) 0 with a3 | a3
      · exact ⟨2, a2, a3⟩
      rcases le_total (sc 4 x) 0 with a4 | a4
      · exact ⟨3, a3, a4⟩
      rcases le_total (sc 5 x) 0 with a5 | a5
      · exact ⟨4, a4, a5⟩
      exact ⟨5, a5, by show sc 6 x ≤ 0; linarith⟩
    · have b6 : 0 ≤ sc 6 x := by linarith
      rcases le_total (sc 7 x) 0 with a1 | a1
      · exact ⟨6, b6, a1⟩
      rcases le_total (sc 8 x) 0 with a2 | a2
      · exact ⟨7, a1, a2⟩
      rcases le_total (sc 9 x) 0 with a3 | a3
      · exact ⟨8, a2, a3⟩
      rcases le_total (sc 10 x) 0 with a4 | a4
      · exact ⟨9, a3, a4⟩
      rcases le_total (sc 11 x) 0 with a5 | a5
      · exact ⟨10, a4, a5⟩
      exact ⟨11, a5, a0⟩
  obtain ⟨k, hk1, hk2⟩ := key
  exact sector k x hk1 hk2 (h k)

lemma open_U : IsOpen {x : ℝ × ℝ | ∀ k, 0 < e k x} := by
  have : {x : ℝ × ℝ | ∀ k, 0 < e k x} = ⋂ k : Fin 12, {x : ℝ × ℝ | 0 < e k x} := by
    ext x; simp
  rw [this]
  refine isOpen_iInter_of_finite fun k => ?_
  exact isOpen_lt continuous_const (by unfold e; fun_prop)

lemma U_sub : {x : ℝ × ℝ | ∀ k, 0 < e k x} ⊆ interior PP := by
  apply interior_maximal _ open_U
  intro x hx
  exact Hrep_sub x fun k => (hx k).le

lemma closed_H : IsClosed {x : ℝ × ℝ | ∀ k, 0 ≤ e k x} := by
  have : {x : ℝ × ℝ | ∀ k, 0 ≤ e k x} = ⋂ k : Fin 12, {x : ℝ × ℝ | 0 ≤ e k x} := by
    ext x; simp
  rw [this]
  refine isClosed_iInter fun k => ?_
  exact isClosed_le continuous_const (by unfold e; fun_prop)

lemma closure_sub : closure PP ⊆ {x : ℝ × ℝ | ∀ k, 0 ≤ e k x} :=
  closure_minimal (fun x hx k => hull_e k x hx) closed_H

lemma gcd_ne (x y : ℤ) (h : ∀ k : Fin 12, 0 ≤ (A k).1 * (y - (V k).2) - (A k).2 * (x - (V k).1))
    (h' : ∃ k : Fin 12, (A k).1 * (y - (V k).2) - (A k).2 * (x - (V k).1) ≤ 0) :
    Int.gcd (x - 0) (y - 0) ≠ 1 := by
  obtain ⟨k, hk⟩ := h'
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  simp [A, V] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hb : -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 := by omega
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hb
  clear h
  fin_cases k <;> simp [A, V] at hk <;> interval_cases x <;> interval_cases y <;>
    first | (exfalso; omega) | decide

end Aux244635

open Aux244635 in
theorem OMA.solution : type_of% @OMA.S_mo_244635.main := by
  refine ⟨PP, ⟨⟨Finset.univ.image V, ?_⟩, ⟨0, ?_⟩, ?_⟩, 0, ?_, ?_⟩
  · unfold PP T
    congr 1
    ext p
    simp
  · apply U_sub
    intro k
    fin_cases k <;> norm_num [e, A, V]
  · intro v hv
    have hv' : v ∈ T := extremePoints_convexHull_subset hv
    obtain ⟨k, rfl⟩ := hv'
    refine ⟨A k, -(A (k - 1)), Or.inl (int_det k), ?_, 1, one_pos, ?_, ?_⟩
    · intro x hx
      have hdet : (((A k).1 : ℝ)) * (((-(A (k - 1))).2 : ℤ) : ℝ) -
          ((A k).2 : ℝ) * (((-(A (k - 1))).1 : ℤ) : ℝ) = 1 := by exact_mod_cast int_det k
      have hs := hull_ineq (S := T) (((-(A (k - 1))).2 : ℤ) : ℝ) (-(((-(A (k - 1))).1 : ℤ) : ℝ))
        (-(((V k).1 : ℝ) * (((-(A (k - 1))).2 : ℤ) : ℝ) - ((V k).2 : ℝ) *
          (((-(A (k - 1))).1 : ℤ) : ℝ))) ?_ x hx
      have ht := hull_ineq (S := T) (-((A k).2 : ℝ)) ((A k).1 : ℝ)
        (((A k).2 : ℝ) * (V k).1 - ((A k).1 : ℝ) * (V k).2) ?_ x hx
      · refine ⟨((x.1 - (V k).1) * (((-(A (k - 1))).2 : ℤ) : ℝ) -
          (x.2 - (V k).2) * (((-(A (k - 1))).1 : ℤ) : ℝ)),
          (((A k).1 : ℝ) * (x.2 - (V k).2) - ((A k).2 : ℝ) * (x.1 - (V k).1)), ?_, ?_, ?_⟩
        · linarith
        · linarith
        · ext
          · simp only [lat, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination (-(x.1 - (V k).1)) * hdet
          · simp only [lat, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination (-(x.2 - (V k).2)) * hdet
      · rintro w ⟨j, rfl⟩
        have := int_t k j
        have h2 : (0 : ℝ) ≤ ((A k).1 : ℝ) * (((V j).2 : ℝ) - (V k).2) - ((A k).2 : ℝ) *
            (((V j).1 : ℝ) - (V k).1) := by exact_mod_cast this
        simp only [lat]
        linarith
      · rintro w ⟨j, rfl⟩
        have := int_s k j
        have h2 : (0 : ℝ) ≤ (((V j).1 : ℝ) - (V k).1) * (((-(A (k - 1))).2 : ℤ) : ℝ) -
            (((V j).2 : ℝ) - (V k).2) * (((-(A (k - 1))).1 : ℤ) : ℝ) := by exact_mod_cast this
        simp only [lat]
        linarith
    · obtain ⟨v1, v2⟩ := int_V1 k
      have v1' : (((V (k + 1)).1 : ℤ) : ℝ) = (V k).1 + 2 * (A k).1 := by exact_mod_cast v1
      have v2' : (((V (k + 1)).2 : ℤ) : ℝ) = (V k).2 + 2 * (A k).2 := by exact_mod_cast v2
      have := mid_mem k (k + 1)
      convert this using 1
      ext
      · simp only [lat, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [v1']; ring
      · simp only [lat, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [v2']; ring
    · obtain ⟨v1, v2⟩ := int_Vp k
      have v1' : (((V (k - 1)).1 : ℤ) : ℝ) = (V k).1 - 2 * (A (k - 1)).1 := by exact_mod_cast v1
      have v2' : (((V (k - 1)).2 : ℤ) : ℝ) = (V k).2 - 2 * (A (k - 1)).2 := by exact_mod_cast v2
      have := mid_mem k (k - 1)
      convert this using 1
      ext
      · simp only [lat, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_neg, Prod.fst_neg]
        rw [v1']; ring
      · simp only [lat, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_neg, Prod.snd_neg]
        rw [v2']; ring
  · apply U_sub
    intro k
    fin_cases k <;> norm_num [e, A, V, lat]
  · intro B hB
    have hcl : lat B ∈ closure PP := hB.1
    have hni : lat B ∉ interior PP := hB.2
    have hH := closure_sub hcl
    have hnU : ¬ ∀ k, 0 < e k (lat B) := fun h => hni (U_sub h)
    push Not at hnU
    obtain ⟨k, hk⟩ := hnU
    apply gcd_ne B.1 B.2
    · intro j
      have := hH j
      unfold e at this
      simp only [lat] at this
      exact_mod_cast this
    · refine ⟨k, ?_⟩
      unfold e at hk
      simp only [lat] at hk
      exact_mod_cast hk
