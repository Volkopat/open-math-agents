import OMAStatements.S_mo_397823

open OMA.S_mo_397823

namespace Aux397823

lemma term_ineq (r s : ℝ) (hr : 0 ≤ r) (hs : 0 < s) :
    0 ≤ r * (Real.log r - Real.log s) - (r - s) ∧
      (r * (Real.log r - Real.log s) - (r - s) = 0 → r = s) := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    simp
    constructor
    · exact hs.le
    · intro h; linarith
  · have hdiv : 0 < s / r := div_pos hs hpos
    have hlog : Real.log (s / r) = Real.log s - Real.log r := Real.log_div hs.ne' hpos.ne'
    by_cases hrs : s / r = 1
    · have : r = s := by
        field_simp at hrs
        exact hrs.symm
      subst this
      simp
    · have hlt := Real.log_lt_sub_one_of_pos hdiv hrs
      rw [hlog] at hlt
      have hm : r * (Real.log s - Real.log r) < r * (s / r - 1) :=
        mul_lt_mul_of_pos_left hlt hpos
      have h2 : r * (s / r - 1) = s - r := by field_simp
      have hne : r ≠ s := by
        intro h; apply hrs; rw [h]; exact div_self hs.ne'
      constructor
      · nlinarith
      · intro h
        exfalso
        nlinarith

lemma gibbs {ι : Type*} [Fintype ι] (e t : ι → ℝ) (a b x : ℝ) (q q' : ι → ℝ)
    (hq : ∀ i, q i = Real.exp (e i + a + b * t i)) (hs : ∑ i, q i = 1)
    (hm : ∑ i, t i * q i = x) (hq0 : ∀ i, 0 ≤ q' i) (hs' : ∑ i, q' i = 1)
    (hm' : ∑ i, t i * q' i = x) :
    ∑ i, (e i - Real.log (q' i)) * q' i ≤ ∑ i, (e i - Real.log (q i)) * q i ∧
      (∑ i, (e i - Real.log (q' i)) * q' i = ∑ i, (e i - Real.log (q i)) * q i → q' = q) := by
  have hpos : ∀ i, 0 < q i := fun i => by rw [hq i]; exact Real.exp_pos _
  have hlog : ∀ i, Real.log (q i) = e i + a + b * t i := fun i => by
    rw [hq i, Real.log_exp]
  set f : ι → ℝ := fun i => q' i * (Real.log (q' i) - Real.log (q i)) - (q' i - q i) with hf
  have hpt : ∀ i, (e i - Real.log (q i)) * q i - (e i - Real.log (q' i)) * q' i
      = f i + (a + 1) * (q' i - q i) + b * (t i * q' i - t i * q i) := by
    intro i
    simp only [hf]
    rw [hlog i]
    ring
  have hsum : ∑ i, (e i - Real.log (q i)) * q i - ∑ i, (e i - Real.log (q' i)) * q' i
      = ∑ i, f i := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, hs', hm, hm']
    ring_nf
  have hfi : ∀ i, 0 ≤ f i ∧ (f i = 0 → q' i = q i) := fun i => term_ineq (q' i) (q i) (hq0 i) (hpos i)
  have hnn : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => (hfi i).1
  constructor
  · linarith
  · intro heq
    have h0 : ∑ i, f i = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hfi i).1).1 h0
    funext i
    exact (hfi i).2 (this i (Finset.mem_univ i))

lemma gap {ι : Type*} [Fintype ι] [DecidableEq ι] (e t : ι → ℝ) (j : ι) (ht1 : ∀ i, t i ≤ 1)
    (ht2 : ∀ i, -1 ≤ t i) (htj : t j = 1) (δ : ℝ) (hgap : ∀ i, i ≠ j → t i ≤ 1 - δ)
    (b : ℝ) (hb : 0 ≤ b) :
    1 - (∑ i, t i * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i))
      ≤ (2 * ∑ i, Real.exp (e i - e j)) * Real.exp (-(b * δ)) := by
  have hZ : 0 < ∑ i, Real.exp (e i + b * t i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hwj : 0 < Real.exp (e j + b * t j) := Real.exp_pos _
  have hwjZ : Real.exp (e j + b * t j) ≤ ∑ i, Real.exp (e i + b * t i) :=
    Finset.single_le_sum (f := fun i => Real.exp (e i + b * t i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have h1 : 1 - (∑ i, t i * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i))
      = (∑ i, (1 - t i) * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i)) := by
    field_simp
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1]
  have hnum : 0 ≤ ∑ i, (1 - t i) * Real.exp (e i + b * t i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [ht1 i]) (Real.exp_pos _).le
  calc (∑ i, (1 - t i) * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i))
      ≤ (∑ i, (1 - t i) * Real.exp (e i + b * t i)) / Real.exp (e j + b * t j) :=
        div_le_div_of_nonneg_left hnum hwj hwjZ
    _ = ∑ i, (1 - t i) * Real.exp (e i + b * t i) / Real.exp (e j + b * t j) := by
        rw [Finset.sum_div]
    _ ≤ ∑ i, 2 * Real.exp (e i - e j) * Real.exp (-(b * δ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          simp [htj]
          positivity
        · have hd : (1 - t i) * Real.exp (e i + b * t i) / Real.exp (e j + b * t j)
              = (1 - t i) * (Real.exp (e i - e j) * Real.exp (-(b * (1 - t i)))) := by
            rw [mul_div_assoc, ← Real.exp_sub, ← Real.exp_add]
            congr 2
            rw [htj]; ring
          rw [hd]
          have hg := hgap i hij
          have hexp : Real.exp (-(b * (1 - t i))) ≤ Real.exp (-(b * δ)) := by
            apply Real.exp_le_exp.2
            nlinarith
          have h1t : 1 - t i ≤ 2 := by linarith [ht2 i]
          have h1t0 : 0 ≤ 1 - t i := by linarith [ht1 i]
          have hE : 0 < Real.exp (e i - e j) := Real.exp_pos _
          calc (1 - t i) * (Real.exp (e i - e j) * Real.exp (-(b * (1 - t i))))
              ≤ 2 * (Real.exp (e i - e j) * Real.exp (-(b * δ))) := by
                apply mul_le_mul h1t _ (by positivity) (by norm_num)
                exact mul_le_mul_of_nonneg_left hexp hE.le
            _ = 2 * Real.exp (e i - e j) * Real.exp (-(b * δ)) := by ring
    _ = (2 * ∑ i, Real.exp (e i - e j)) * Real.exp (-(b * δ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

lemma exists_big {ι : Type*} [Fintype ι] [DecidableEq ι] (e t : ι → ℝ) (j : ι)
    (ht1 : ∀ i, t i ≤ 1) (ht2 : ∀ i, -1 ≤ t i) (htj : t j = 1) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ j → t i ≤ 1 - δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 ≤ b ∧
      1 - (∑ i, t i * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i)) < ε := by
  set C : ℝ := 2 * ∑ i, Real.exp (e i - e j) with hC
  have hCpos : 0 < C := by
    have : 0 < ∑ i, Real.exp (e i - e j) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    positivity
  have hT : Filter.Tendsto (fun b : ℝ => C * Real.exp (-(b * δ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun b : ℝ => b * δ) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hδ
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul C
  have hev := (hT.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop 0)
  obtain ⟨b, hb1, hb2⟩ := hev.exists
  refine ⟨b, hb2, lt_of_le_of_lt ?_ hb1⟩
  exact gap e t j ht1 ht2 htj δ hgap b hb2


lemma exists_b {N : ℕ} (hN : 0 < N) (e : Fin (2 * N + 1) → ℝ) (x : ℝ) (hx1 : -1 < x)
    (hx2 : x < 1) :
    ∃ b : ℝ, (∑ i : Fin (2 * N + 1), (((i : ℕ) : ℝ) - N) / N *
        Real.exp (e i + b * ((((i : ℕ) : ℝ) - N) / N)))
      / (∑ i : Fin (2 * N + 1), Real.exp (e i + b * ((((i : ℕ) : ℝ) - N) / N))) = x := by
  set t : Fin (2 * N + 1) → ℝ := fun i => (((i : ℕ) : ℝ) - N) / N with ht
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : ∀ i : Fin (2 * N + 1), ((i : ℕ) : ℝ) ≤ 2 * N := by
    intro i
    have := i.isLt
    have : (i : ℕ) ≤ 2 * N := by omega
    exact_mod_cast this
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    simp only [ht]
    rw [div_le_one hNr]
    linarith [hi i]
  have ht2 : ∀ i, -1 ≤ t i := by
    intro i
    simp only [ht]
    rw [le_div_iff₀ hNr]
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  let jt : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  let jb : Fin (2 * N + 1) := ⟨0, by omega⟩
  have htjt : t jt = 1 := by
    simp only [ht, jt]
    push_cast
    field_simp
    ring
  have htjb : -t jb = 1 := by
    simp only [ht, jb]
    push_cast
    field_simp
    ring
  have hδ : (0 : ℝ) < 1 / N := by positivity
  have hgt : ∀ i, i ≠ jt → t i ≤ 1 - 1 / N := by
    intro i hij
    have h1 : (i : ℕ) ≠ 2 * N := fun h => hij (Fin.ext h)
    have h2 : (i : ℕ) + 1 ≤ 2 * N := by have := i.isLt; omega
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ 2 * N := by exact_mod_cast h2
    simp only [ht]
    have : 1 - 1 / (N : ℝ) = (N - 1) / N := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hNr.le
    linarith
  have hgb : ∀ i, i ≠ jb → (-t) i ≤ 1 - 1 / N := by
    intro i hij
    have h1 : (i : ℕ) ≠ 0 := fun h => hij (Fin.ext h)
    have h2 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 h1
    have h3 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h2
    simp only [ht, Pi.neg_apply]
    have : 1 - 1 / (N : ℝ) = (N - 1) / N := by field_simp
    rw [this, ← neg_div]
    apply div_le_div_of_nonneg_right _ hNr.le
    linarith
  -- the mean function
  set m : ℝ → ℝ := fun b => (∑ i, t i * Real.exp (e i + b * t i)) / (∑ i, Real.exp (e i + b * t i))
    with hm
  have hZne : ∀ b : ℝ, (∑ i, Real.exp (e i + b * t i)) ≠ 0 := fun b =>
    (Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨jt, Finset.mem_univ jt⟩).ne'
  have hcont : Continuous m := by
    apply Continuous.div
    · exact continuous_finsetSum _ fun i _ => by fun_prop
    · exact continuous_finsetSum _ fun i _ => by fun_prop
    · exact hZne
  obtain ⟨bp, -, hbp⟩ := exists_big e t jt ht1 ht2 htjt (1 / N) hδ hgt (1 - x) (by linarith)
  obtain ⟨bn, -, hbn⟩ := exists_big e (-t) jb (fun i => by have := ht2 i; simp only [Pi.neg_apply]; linarith)
    (fun i => by have := ht1 i; simp only [Pi.neg_apply]; linarith) htjb (1 / N) hδ hgb (x + 1) (by linarith)
  have hbn' : m (-bn) < x := by
    have : (∑ i, (-t) i * Real.exp (e i + bn * (-t) i)) / (∑ i, Real.exp (e i + bn * (-t) i))
        = - m (-bn) := by
      simp only [hm, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_div]
    rw [this] at hbn
    linarith
  have hbp' : x < m bp := by
    simp only [hm]
    linarith
  obtain ⟨b, hb⟩ := intermediate_value_univ (-bn) bp hcont (show x ∈ Set.Icc (m (-bn)) (m bp) from ⟨hbn'.le, hbp'.le⟩)
  exact ⟨b, hb⟩

end Aux397823

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx1 hx2
  obtain ⟨b, hb⟩ := Aux397823.exists_b hN e x hx1 hx2
  set t : Fin (2 * N + 1) → ℝ := fun i => (((i : ℕ) : ℝ) - N) / N with ht
  set Z : ℝ := ∑ i, Real.exp (e i + b * t i) with hZ
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set a : ℝ := -Real.log Z with ha
  have hq : ∀ i, Real.exp (e i + a + b * t i) = Real.exp (e i + b * t i) / Z := by
    intro i
    have : e i + a + b * t i = (e i + b * t i) + (-Real.log Z) := by rw [ha]; ring
    rw [this, Real.exp_add, Real.exp_neg, Real.exp_log hZpos, div_eq_mul_inv]
  have hs : ∑ i, Real.exp (e i + a + b * t i) = 1 := by
    simp_rw [hq]
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hm : ∑ i, t i * Real.exp (e i + a + b * t i) = x := by
    have hb' : (∑ i, t i * Real.exp (e i + b * t i)) / Z = x := hb
    rw [← hb', Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, mul_div_assoc]
  have hfeas : Feasible x (fun i => Real.exp (e i + a + b * t i)) :=
    ⟨fun i => (Real.exp_pos _).le, hs, hm⟩
  refine ⟨fun i => Real.exp (e i + a + b * t i), hfeas, ?_, a, b, fun i => rfl⟩
  intro q' hq'
  obtain ⟨h0, h1, h2⟩ := hq'
  exact Aux397823.gibbs e t a b x _ q' (fun i => rfl) hs hm h0 h1 h2
