import OMAStatements.S_mo_51343

open OMA.S_mo_51343
open MeasureTheory Set

private lemma sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_le_cosh (t : ℝ) : Real.sinh t ≤ Real.cosh t := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have h := Real.exp_pos (-t)
  linarith

private lemma cosh_le_four_sinh {t : ℝ} (ht : 1 ≤ t) :
    Real.cosh t ≤ 4 * Real.sinh t := by
  have h₁ : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h₂ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

private lemma one_lt_cosh_of_pos {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  have hs : 0 < Real.sinh t := sinh_pos_of_pos ht
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hid := Real.cosh_sq_sub_sinh_sq t
  by_contra h
  have hle : Real.cosh t ≤ 1 := le_of_not_gt h
  have hmul : 0 ≤ (1 - Real.cosh t) * (1 + Real.cosh t) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_pos_of_pos hs]

private lemma ratio_lower
    {a sl cl sq cq : ℝ}
    (ha : 1 ≤ a)
    (hsl : 0 < sl) (hcl : 0 < cl) (hsq : 0 < sq) (hcq : 0 < cq)
    (hslc : sl ≤ cl) (hcls : cl ≤ 4 * sl)
    (hsqc : sq ≤ cq) (hcqs : cq ≤ 4 * sq)
    (hC : 1 < a * cl * cq + sl * sq) :
    a ^ 2 / (16 * (a + 1) ^ 2) ≤
      (a * sl * cq + cl * sq) * (a * cl * sq + sl * cq) /
        ((a * cl * cq + sl * sq) ^ 2 - 1) := by
  let u : ℝ := a * sl * cq + cl * sq
  let v : ℝ := a * cl * sq + sl * cq
  let C : ℝ := a * cl * cq + sl * sq
  change a ^ 2 / (16 * (a + 1) ^ 2) ≤ u * v / (C ^ 2 - 1)
  change 1 < C at hC
  have ha0 : 0 ≤ a := by linarith
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hden : 0 < C ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hC) (by linarith : 0 < C + 1)]
  have hmul : sl * sq ≤ cl * cq :=
    mul_le_mul hslc hsqc hsq.le hcl.le
  have hCle : C ≤ (a + 1) * cl * cq := by
    dsimp [C]
    calc
      a * cl * cq + sl * sq ≤ a * cl * cq + cl * cq := by linarith
      _ = (a + 1) * cl * cq := by ring
  have hcsq : C ^ 2 ≤ ((a + 1) * cl * cq) ^ 2 := by
    have h := mul_self_le_mul_self hC0 hCle
    nlinarith
  have hu : a * sl * cq ≤ u := by
    dsimp [u]
    exact le_add_of_nonneg_right (mul_nonneg hcl.le hsq.le)
  have hv : a * cl * sq ≤ v := by
    dsimp [v]
    exact le_add_of_nonneg_right (mul_nonneg hsl.le hcq.le)
  have hu0 : 0 ≤ u := (by positivity : 0 ≤ a * sl * cq).trans hu
  have h₁ : cl / 4 ≤ sl := by linarith
  have h₂ : cq / 4 ≤ sq := by linarith
  have hfac₁ : a * (cl / 4) * cq ≤ a * sl * cq :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha0) hcq.le
  have hfac₂ : a * cl * (cq / 4) ≤ a * cl * sq :=
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha0 hcl.le)
  have hprod₁ :
      (a * (cl / 4) * cq) * (a * cl * (cq / 4)) ≤
        (a * sl * cq) * (a * cl * sq) :=
    mul_le_mul hfac₁ hfac₂ (by positivity) (by positivity)
  have hprod₂ : (a * sl * cq) * (a * cl * sq) ≤ u * v :=
    mul_le_mul hu hv (by positivity) hu0
  apply (le_div_iff₀ hden).2
  calc
    a ^ 2 / (16 * (a + 1) ^ 2) * (C ^ 2 - 1) ≤
        a ^ 2 / (16 * (a + 1) ^ 2) * C ^ 2 := by
      gcongr
      nlinarith
    _ ≤ a ^ 2 / (16 * (a + 1) ^ 2) * ((a + 1) * cl * cq) ^ 2 := by
      gcongr
    _ = (a * (cl / 4) * cq) * (a * cl * (cq / 4)) := by
      have hne : a + 1 ≠ 0 := by linarith
      field_simp [hne] <;> ring
    _ ≤ (a * sl * cq) * (a * cl * sq) := hprod₁
    _ ≤ u * v := hprod₂

private lemma kernel_bound {x l r : ℝ} (hl : 1 ≤ l) (hr : 1 ≤ -r) :
    Real.cosh x ^ 2 / (16 * (Real.cosh x + 1) ^ 2) ≤ -kernel x (l, r) := by
  let q : ℝ := -r
  have hq : 1 ≤ q := hr
  have hrq : r = -q := by simp [q]
  rw [hrq]
  have heq : -kernel x (l, -q) =
      (Real.cosh x * Real.sinh l * Real.cosh q + Real.cosh l * Real.sinh q) *
        (Real.cosh x * Real.cosh l * Real.sinh q + Real.sinh l * Real.cosh q) /
        ((Real.cosh x * Real.cosh l * Real.cosh q +
          Real.sinh l * Real.sinh q) ^ 2 - 1) := by
    simp only [kernel, Real.sinh_neg, Real.cosh_neg]
    ring
  rw [heq]
  refine ratio_lower (Real.one_le_cosh x)
    (sinh_pos_of_pos ?_) (Real.cosh_pos l)
    (sinh_pos_of_pos ?_) (Real.cosh_pos q)
    (sinh_le_cosh l) (cosh_le_four_sinh hl)
    (sinh_le_cosh q) (cosh_le_four_sinh hq) ?_
  · linarith
  · linarith
  · have hcl : 1 < Real.cosh l := one_lt_cosh_of_pos (by linarith)
    have hcq : 1 < Real.cosh q := one_lt_cosh_of_pos (by linarith)
    have hmul : 1 < Real.cosh l * Real.cosh q := by
      nlinarith [mul_pos (sub_pos.mpr hcl) (sub_pos.mpr hcq)]
    have hscale : Real.cosh l * Real.cosh q ≤
        Real.cosh x * Real.cosh l * Real.cosh q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh x))
        (mul_nonneg (Real.cosh_pos l).le (Real.cosh_pos q).le)]
    have hs : 0 < Real.sinh l * Real.sinh q :=
      mul_pos (sinh_pos_of_pos (by linarith)) (sinh_pos_of_pos (by linarith))
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_51343.main := by
  classical
  intro x
  have strip_top : ∀ y : ℝ, 0 < y →
      (∫⁻ p in strip y, ENNReal.ofReal (-kernel x p)) = ⊤ := by
    intro y hy
    let d : ℝ := min y 1
    let c : ℝ := Real.cosh x ^ 2 / (16 * (Real.cosh x + 1) ^ 2)
    let S : Set (ℝ × ℝ) :=
      {p | 2 ≤ p.1 ∧ -p.1 ≤ p.2 ∧ p.2 ≤ d - p.1}
    have hd : 0 < d := lt_min hy zero_lt_one
    have hdy : d ≤ y := min_le_left _ _
    have hd1 : d ≤ 1 := min_le_right _ _
    have hc : 0 < c := by
      dsimp [c]
      positivity
    have hSm : MeasurableSet S := by
      change MeasurableSet ({p : ℝ × ℝ | 2 ≤ p.1} ∩
        ({p : ℝ × ℝ | -p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ d - p.1}))
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst.neg measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_const.sub measurable_fst)))
    have hSsub : S ⊆ strip y := by
      intro p hp
      change 2 ≤ p.1 ∧ -p.1 ≤ p.2 ∧ p.2 ≤ d - p.1 at hp
      change -y ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ y
      rcases hp with ⟨hl, hlr, hrd⟩
      constructor <;> linarith
    have hpoint : ∀ p ∈ S,
        ENNReal.ofReal c ≤ ENNReal.ofReal (-kernel x p) := by
      intro p hp
      rcases p with ⟨l, r⟩
      change 2 ≤ l ∧ -l ≤ r ∧ r ≤ d - l at hp
      rcases hp with ⟨hl, _hlr, hrd⟩
      apply ENNReal.ofReal_le_ofReal
      change c ≤ -kernel x (l, r)
      dsimp [c]
      exact kernel_bound (by linarith) (by nlinarith)
    have hvol : volume S = ⊤ := by
      apply top_unique
      change ⊤ ≤ (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)) S
      rw [Measure.prod_apply hSm]
      have hconst :
          (∫⁻ l : ℝ, (Ici (2 : ℝ)).indicator
            (fun _ => ENNReal.ofReal d) l) = ⊤ := by
        rw [lintegral_indicator measurableSet_Ici, setLIntegral_const,
          Real.volume_Ici]
        simp [(ENNReal.ofReal_pos.mpr hd).ne']
      have hle :
          (∫⁻ l : ℝ, (Ici (2 : ℝ)).indicator
            (fun _ => ENNReal.ofReal d) l) ≤
            ∫⁻ l : ℝ, volume (Prod.mk l ⁻¹' S) := by
        apply lintegral_mono
        intro l
        change (Ici (2 : ℝ)).indicator (fun _ => ENNReal.ofReal d) l ≤
          volume (Prod.mk l ⁻¹' S)
        by_cases hl : 2 ≤ l
        · have hset : Prod.mk l ⁻¹' S = Icc (-l) (d - l) := by
            ext r
            simp [S, hl]
          rw [Set.indicator_of_mem (mem_Ici.mpr hl), hset, Real.volume_Icc]
          have heq : (d - l) - -l = d := by ring
          rw [heq]
        · have hnot : l ∉ Ici (2 : ℝ) := by simpa using hl
          have hset : Prod.mk l ⁻¹' S = (∅ : Set ℝ) := by
            ext r
            simp [S, hl]
          rw [hset]
          simp [Set.indicator, hnot]
      calc
        ⊤ = ∫⁻ l : ℝ, (Ici (2 : ℝ)).indicator
            (fun _ => ENNReal.ofReal d) l := hconst.symm
        _ ≤ ∫⁻ l : ℝ, volume (Prod.mk l ⁻¹' S) := hle
    have htop : (∫⁻ _ in S, ENNReal.ofReal c) = ⊤ := by
      rw [setLIntegral_const, hvol]
      simp [(ENNReal.ofReal_pos.mpr hc).ne']
    have hmono : (∫⁻ _ in S, ENNReal.ofReal c) ≤
        ∫⁻ p in S, ENNReal.ofReal (-kernel x p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hSm] with p hp
      exact hpoint p hp
    apply top_unique
    calc
      ⊤ = ∫⁻ _ in S, ENNReal.ofReal c := htop.symm
      _ ≤ ∫⁻ p in S, ENNReal.ofReal (-kernel x p) := hmono
      _ ≤ ∫⁻ p in strip y, ENNReal.ofReal (-kernel x p) :=
        lintegral_mono_set hSsub
  refine ⟨strip_top, ?_⟩
  apply top_unique
  calc
    ⊤ = ∫⁻ p in strip 1, ENNReal.ofReal (-kernel x p) :=
      (strip_top 1 zero_lt_one).symm
    _ ≤ ∫⁻ p in (univ : Set (ℝ × ℝ)), ENNReal.ofReal (-kernel x p) :=
      lintegral_mono_set (subset_univ _)
    _ = ∫⁻ p, ENNReal.ofReal (-kernel x p) := by simp
