import OMAStatements.S_oeis_a039924
import Mathlib

namespace OMA.P_oeis_a039924

open OMA.S_oeis_a039924 Finset
open scoped Classical

private lemma sum_odd_range (k : ℕ) : ∑ r ∈ Finset.range k, (2 * r + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring

/-- Formal power series `∑_{j ≥ 0} X^(i * j) = (1 - X^i)⁻¹` for `i ≥ 1`. -/
private def invOneSubPow (i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if i ∣ m then (1 : ℤ) else 0)

private lemma mul_invOneSubPow (i : ℕ) (hi : 1 ≤ i) :
    (1 - PowerSeries.X ^ i) * invOneSubPow i = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hm : m = 0
  · subst hm
    have hlt : ¬ i ≤ 0 := by omega
    simp [invOneSubPow, hlt]
  · simp only [PowerSeries.coeff_one, hm, ite_false]
    by_cases hle : i ≤ m
    · simp only [hle, ite_true, invOneSubPow, PowerSeries.coeff_mk]
      have hdvd : i ∣ m ↔ i ∣ (m - i) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hq1 : 1 ≤ q := by
            rcases eq_or_ne q 0 with rfl | hne
            · omega
            · omega
          have : i * (q - 1) + i = i * q := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
            exact Nat.le_mul_of_pos_right i (by omega)
          omega
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          have : i * (q + 1) = i * q + i := by ring
          omega
      by_cases hd : i ∣ m
      · simp [hd, hdvd.mp hd]
      · simp [hd, mt hdvd.mpr hd]
    · simp only [hle, ite_false, sub_zero, invOneSubPow, PowerSeries.coeff_mk]
      have hnd : ¬ i ∣ m := fun hd => by
        have := Nat.le_of_dvd (by omega) hd
        omega
      simp [hnd]

private lemma G_eq_prod (G : ℕ → PowerSeries ℤ)
    (hG : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) (k : ℕ) :
    G k = ∏ i ∈ Finset.Icc 1 k, invOneSubPow i := by
  have hprod : (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) *
      (∏ i ∈ Finset.Icc 1 k, invOneSubPow i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun i hi => ?_)
    simp only [Finset.mem_Icc] at hi
    exact mul_invOneSubPow i hi.1
  calc
    G k = 1 * G k := (one_mul _).symm
    _ = ((∏ i ∈ Finset.Icc 1 k, invOneSubPow i) *
          (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i))) * G k := by
        rw [mul_comm (∏ i ∈ Finset.Icc 1 k, invOneSubPow i), hprod]
    _ = (∏ i ∈ Finset.Icc 1 k, invOneSubPow i) *
          ((∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k) := by
        rw [mul_assoc]
    _ = ∏ i ∈ Finset.Icc 1 k, invOneSubPow i := by
        rw [hG k, mul_one]

/-- Coefficient of `X^m` in `∏_{i=1}^k (1 - X^i)⁻¹` equals the number of `c : Fin k → ℕ`
with `∑ j, (j.val + 1) * c j = m`. -/
private lemma coeff_prod_invOneSubPow (k : ℕ) :
    ∀ m : ℕ,
      PowerSeries.coeff m (∏ i ∈ Finset.Icc 1 k, invOneSubPow i) =
      (((Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
        (fun c : Fin k → ℕ => ∑ j : Fin k, (j.val + 1) * c j = m)).card : ℤ) := by
  induction k with
  | zero =>
    intro m
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [hm, ite_false]
      have hemp : (Fintype.piFinset (fun _ : Fin 0 => Finset.range (m + 1))).filter
          (fun c : Fin 0 → ℕ => ∑ j : Fin 0, (j.val + 1) * c j = m) = ∅ := by
        ext c; simp [Ne.symm hm]
      rw [hemp]; simp
  | succ k ih =>
    intro m
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x (invOneSubPow (k + 1)) *
        PowerSeries.coeff y (∏ i ∈ Finset.Icc 1 k, invOneSubPow i))]
    simp_rw [ih]
    have hsum : ∑ r ∈ Finset.range (m + 1),
          PowerSeries.coeff r (invOneSubPow (k + 1)) *
            (((Fintype.piFinset (fun _ : Fin k => Finset.range (m - r + 1))).filter
              (fun c : Fin k → ℕ => ∑ j : Fin k, (j.val + 1) * c j = m - r)).card : ℤ) =
        (((Finset.range (m + 1)).sigma (fun q =>
          (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
            (fun c : Fin k → ℕ => (k + 1) * q + ∑ j : Fin k, (j.val + 1) * c j = m))).card : ℤ) := by
      rw [Finset.card_sigma]
      push_cast
      have hLHS : ∑ r ∈ Finset.range (m + 1),
            PowerSeries.coeff r (invOneSubPow (k + 1)) *
              (((Fintype.piFinset (fun _ : Fin k => Finset.range (m - r + 1))).filter
                (fun c : Fin k → ℕ => ∑ j : Fin k, (j.val + 1) * c j = m - r)).card : ℤ) =
          ∑ r ∈ (Finset.range (m + 1)).filter (fun r => (k + 1) ∣ r),
            (((Fintype.piFinset (fun _ : Fin k => Finset.range (m - r + 1))).filter
              (fun c : Fin k → ℕ => ∑ j : Fin k, (j.val + 1) * c j = m - r)).card : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [invOneSubPow, PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hLHS]
      have hRHS : ∑ q ∈ Finset.range (m + 1),
            (((Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
              (fun c : Fin k → ℕ => (k + 1) * q + ∑ j : Fin k, (j.val + 1) * c j = m)).card : ℤ) =
          ∑ q ∈ (Finset.range (m + 1)).filter (fun q => (k + 1) * q ≤ m),
            (((Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
              (fun c : Fin k → ℕ => (k + 1) * q + ∑ j : Fin k, (j.val + 1) * c j = m)).card : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        by_cases hle : (k + 1) * q ≤ m
        · simp [hle]
        · simp only [hle, ite_false]
          have hemp : (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter
              (fun c : Fin k → ℕ => (k + 1) * q + ∑ j : Fin k, (j.val + 1) * c j = m) = ∅ := by
            ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _; omega
          simp [hemp]
      rw [hRHS]
      refine Finset.sum_bij (fun r _ => r / (k + 1)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        rcases hr with ⟨hrm, ⟨q, rfl⟩⟩
        have hq : (k + 1) * q / (k + 1) = q := Nat.mul_div_cancel_left q (by omega)
        rw [hq]
        exact ⟨by nlinarith, by omega⟩
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        have ha' := Nat.mul_div_cancel' ha.2
        have hb' := Nat.mul_div_cancel' hb.2
        rw [← ha', ← hb', hab]
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
        refine ⟨(k + 1) * q, ⟨by omega, ⟨q, rfl⟩⟩, Nat.mul_div_cancel_left q (by omega)⟩
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        have hmul : (k + 1) * (r / (k + 1)) = r := Nat.mul_div_cancel' hr.2
        congr 1
        refine congr_arg Finset.card ?_
        ext c
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨hc, hsumc⟩
          exact ⟨fun j => by have := hc j; omega, by omega⟩
        · rintro ⟨hc, hsumc⟩
          refine ⟨fun j => ?_, by omega⟩
          have hterm : (j.val + 1) * c j ≤ ∑ i : Fin k, (i.val + 1) * c i :=
            Finset.single_le_sum (f := fun i : Fin k => (i.val + 1) * c i)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hle1 : c j ≤ (j.val + 1) * c j := Nat.le_mul_of_pos_left (c j) (by omega)
          omega
    rw [hsum]
    congr 1
    refine Finset.card_bij
      (fun (p : (q : ℕ) × (Fin k → ℕ)) _ => Fin.snoc p.2 p.1) ?_ ?_ ?_
    · intro ⟨q, c⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last, hp.1]
        · intro i; simp [Fin.snoc_castSucc, hp.2.1 i]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        omega
    · intro ⟨q1, c1⟩ _ ⟨q2, c2⟩ _ h
      have hq : q1 = q2 := by
        have := congr_fun h (Fin.last k)
        simpa [Fin.snoc_last] using this
      have hc : c1 = c2 := by
        ext i
        have := congr_fun h i.castSucc
        simpa [Fin.snoc_castSucc] using this
      subst hq; subst hc; rfl
    · intro c hc
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
      refine ⟨⟨c (Fin.last k), fun i => c i.castSucc⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨hc.1 (Fin.last k), fun i => hc.1 i.castSucc, ?_⟩
        have hsumc := hc.2
        rw [Fin.sum_univ_castSucc] at hsumc
        simp only [Fin.val_castSucc, Fin.val_last] at hsumc
        omega
      · ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc]

/-- Bijection between `c : Fin k → ℕ` with `∑ j, (j+1) * c j = m` and `k`-element
2-distinct partitions of `n = k^2 + m`. -/
private lemma card_tuple_eq_card_diff2 (n k : ℕ) (hk : k ^ 2 ≤ n) :
    ((Fintype.piFinset (fun _ : Fin k => Finset.range (n - k ^ 2 + 1))).filter
      (fun c : Fin k → ℕ => ∑ j : Fin k, (j.val + 1) * c j = n - k ^ 2)).card =
    ((Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k)).card := by
  let partFn (c : Fin k → ℕ) (r : Fin k) : ℕ :=
    (2 * r.val + 1) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val ≤ r.val),
      c ⟨k - 1 - t.val, by omega⟩
  have hpart_mono : ∀ c (r1 r2 : Fin k), r1.val < r2.val → partFn c r1 + 2 ≤ partFn c r2 := by
    intro c r1 r2 hlt
    dsimp only [partFn]
    have hsub : Finset.univ.filter (fun t : Fin k => t.val ≤ r1.val) ⊆
        Finset.univ.filter (fun t : Fin k => t.val ≤ r2.val) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin k => c ⟨k - 1 - t.val, by omega⟩) hsub
    omega
  have hpart_inj : ∀ c, Function.Injective (partFn c) := by
    intro c r1 r2 heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hpart_mono c r1 r2 hlt; omega
    · have := hpart_mono c r2 r1 hgt; omega
  have hpart_sum : ∀ c : Fin k → ℕ,
      ∑ r : Fin k, partFn c r = k ^ 2 + ∑ j : Fin k, (j.val + 1) * c j := by
    intro c
    simp only [partFn]
    rw [Finset.sum_add_distrib]
    have hodd : ∑ r : Fin k, (2 * r.val + 1) = k ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun r => 2 * r + 1)]
      have hgen : ∀ m : ℕ, ∑ r ∈ Finset.range m, (2 * r + 1) = m ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      exact hgen k
    rw [hodd]
    congr 1
    have hswap : ∑ r : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val ≤ r.val),
          c ⟨k - 1 - t.val, by omega⟩ =
        ∑ t : Fin k, (k - t.val) * c ⟨k - 1 - t.val, by omega⟩ := by
      have h1 : ∀ r : Fin k,
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val ≤ r.val),
            c ⟨k - 1 - t.val, by omega⟩ =
          ∑ t : Fin k, if t.val ≤ r.val then c ⟨k - 1 - t.val, by omega⟩ else 0 := by
        intro r; rw [Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun r : Fin k => t.val ≤ r.val)).card = k - t.val := by
        have hbij : (Finset.univ.filter (fun r : Fin k => t.val ≤ r.val)).card =
            (Finset.Ico t.val k).card := by
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢
            exact ⟨hr, r.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro x hx; simp only [Finset.mem_Ico] at hx
            exact ⟨⟨x, hx.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx.1, rfl⟩
        rw [hbij, Nat.card_Ico]
      exact hcard
    rw [hswap]
    refine Finset.sum_bij (fun t _ => (⟨k - 1 - t.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      have hv : k - 1 - a.val = k - 1 - b.val := congr_arg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    · intro t _
      have heq : k - t.val = (k - 1 - t.val) + 1 := by omega
      simp [heq]
  refine Finset.card_bij (fun c _ => Finset.univ.image (partFn c)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hc
    simp only [Finset.mem_filter, Finset.mem_powerset]
    have hsum_img : (Finset.univ.image (partFn c)).sum id = n := by
      rw [Finset.sum_image (fun a _ b _ h => hpart_inj c h)]
      simp only [id_eq, hpart_sum c, hc.2]
      omega
    have hcard_img : (Finset.univ.image (partFn c)).card = k := by
      rw [Finset.card_image_of_injective _ (hpart_inj c), Finset.card_fin]
    refine ⟨?_, ⟨?_, hsum_img, ?_⟩, hcard_img⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      simp only [Finset.mem_Icc]
      refine ⟨by dsimp [partFn]; omega, ?_⟩
      have hle : partFn c r ≤ (Finset.univ.image (partFn c)).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
          (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      omega
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      dsimp [partFn]; omega
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r2, _, rfl⟩
      have hr : r1.val < r2.val := by
        by_contra hge
        have hle : r2.val ≤ r1.val := by omega
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : r2 = r1 := Fin.ext heq; subst this; omega
        · have := hpart_mono c r2 r1 hlt; omega
      exact hpart_mono c r1 r2 hr
  · intro c1 _ c2 _ himg
    have hpt : ∀ r : Fin k, partFn c1 r = partFn c2 r := by
      have hcard1 : (Finset.univ.image (partFn c1)).card = k := by
        rw [Finset.card_image_of_injective _ (hpart_inj c1), Finset.card_fin]
      have hcard2 : (Finset.univ.image (partFn c2)).card = k := by
        rw [Finset.card_image_of_injective _ (hpart_inj c2), Finset.card_fin]
      have hmono1 : StrictMono (partFn c1) := fun a b h => by have := hpart_mono c1 a b h; omega
      have hmono2 : StrictMono (partFn c2) := fun a b h => by have := hpart_mono c2 a b h; omega
      have h1 : ⇑((Finset.univ.image (partFn c1)).orderEmbOfFin hcard1) = partFn c1 :=
        (Finset.orderEmbOfFin_unique hcard1 (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hmono1).symm
      have h2 : ⇑((Finset.univ.image (partFn c2)).orderEmbOfFin hcard2) = partFn c2 :=
        (Finset.orderEmbOfFin_unique hcard2 (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hmono2).symm
      have h3 : ∀ (s1 s2 : Finset ℕ) (hc1 : s1.card = k) (hc2 : s2.card = k), s1 = s2 →
          ∀ r : Fin k, s1.orderEmbOfFin hc1 r = s2.orderEmbOfFin hc2 r := by
        rintro s _ hc1 hc2 rfl r; rfl
      intro r
      have h4 := h3 _ _ hcard1 hcard2 himg r
      rw [congr_fun h1 r, congr_fun h2 r] at h4
      exact h4
    ext j
    have hidx : k - 1 - j.val < k := by omega
    let t0 : Fin k := ⟨k - 1 - j.val, hidx⟩
    have hj_eq : (⟨k - 1 - t0.val, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [t0]; omega)
    by_cases ht0 : t0.val = 0
    · have h := hpt t0
      dsimp only [partFn] at h
      have hfilt : Finset.univ.filter (fun t : Fin k => t.val ≤ t0.val) = {t0} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle; exact Fin.ext (by omega)
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, hj_eq] at h
      omega
    · let tprev : Fin k := ⟨t0.val - 1, by omega⟩
      have hcur := hpt t0
      have hprv := hpt tprev
      dsimp only [partFn] at hcur hprv
      have hfilt : Finset.univ.filter (fun t : Fin k => t.val ≤ t0.val) =
          insert t0 (Finset.univ.filter (fun t : Fin k => t.val ≤ tprev.val)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases heq : t = t0
          · exact Or.inl heq
          · exact Or.inr (by have := Fin.val_ne_of_ne heq; dsimp [tprev]; omega)
        · rintro (rfl | hle)
          · exact le_rfl
          · dsimp [tprev] at hle; omega
      have hnotmem : t0 ∉ Finset.univ.filter (fun t : Fin k => t.val ≤ tprev.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tprev]; omega
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, hj_eq] at hcur
      omega
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    rcases hS with ⟨_, ⟨hpos, hsumS, hdiff2⟩, hcardS⟩
    let e : Fin k ↪o ℕ := S.orderEmbOfFin hcardS
    have he_mem : ∀ r : Fin k, e r ∈ S := fun r => Finset.orderEmbOfFin_mem S hcardS r
    have he_ge1 : ∀ r : Fin k, 1 ≤ e r := fun r => hpos (e r) (he_mem r)
    have he_diff : ∀ r1 r2 : Fin k, r1.val < r2.val → e r1 + 2 ≤ e r2 := by
      intro r1 r2 hlt
      exact hdiff2 (e r1) (he_mem r1) (e r2) (he_mem r2) (e.strictMono hlt)
    let d : Fin k → ℕ := fun t =>
      if ht : t.val = 0 then e t - 1 else e t - e ⟨t.val - 1, by omega⟩ - 2
    let c : Fin k → ℕ := fun j => d ⟨k - 1 - j.val, by omega⟩
    have hrec : ∀ r : Fin k, partFn c r = e r := by
      intro r
      rcases r with ⟨rv, hrv⟩
      induction rv with
      | zero =>
        dsimp only [partFn]
        have hfilt : Finset.univ.filter (fun t : Fin k => t.val ≤ 0) = {⟨0, hrv⟩} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Fin.ext (by simp only; omega)
          · rintro rfl; simp
        rw [hfilt, Finset.sum_singleton]
        have h1 := he_ge1 ⟨0, hrv⟩
        have hcr0 : c ⟨k - 1 - 0, by omega⟩ = e ⟨0, hrv⟩ - 1 := by
          have hidx : (⟨k - 1 - (k - 1 - 0), by omega⟩ : Fin k) = ⟨0, hrv⟩ :=
            Fin.ext (by simp only; omega)
          have : c ⟨k - 1 - 0, by omega⟩ = d ⟨k - 1 - (k - 1 - 0), by omega⟩ := rfl
          rw [this, hidx]
          simp [d]
        rw [hcr0]
        omega
      | succ rv ih =>
        have ih' := ih (by omega)
        dsimp only [partFn] at ih' ⊢
        let rcur : Fin k := ⟨rv + 1, hrv⟩
        let rprv : Fin k := ⟨rv, by omega⟩
        have hfilt : Finset.univ.filter (fun t : Fin k => t.val ≤ rv + 1) =
            insert rcur (Finset.univ.filter (fun t : Fin k => t.val ≤ rv)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            by_cases h : t.val = rv + 1
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (by omega)
          · rintro (rfl | hle)
            · exact le_rfl
            · omega
        have hnotmem : rcur ∉ Finset.univ.filter (fun t : Fin k => t.val ≤ rv) := by
          simp [rcur]
        rw [hfilt, Finset.sum_insert hnotmem]
        have hcr : c ⟨k - 1 - rcur.val, by omega⟩ = e rcur - e rprv - 2 := by
          have hidx : (⟨k - 1 - (k - 1 - rcur.val), by omega⟩ : Fin k) = rcur :=
            Fin.ext (by simp only [rcur]; omega)
          have : c ⟨k - 1 - rcur.val, by omega⟩ = d ⟨k - 1 - (k - 1 - rcur.val), by omega⟩ := rfl
          rw [this, hidx]
          have hd_eq : d rcur = e rcur - e ⟨rcur.val - 1, by omega⟩ - 2 := by
            simp [d, rcur]
          have hprev_eq : (⟨rcur.val - 1, by omega⟩ : Fin k) = rprv :=
            Fin.ext (by simp only [rcur, rprv]; omega)
          rw [hd_eq, hprev_eq]
        rw [hcr]
        have hdiff := he_diff rprv rcur (by simp only [rprv, rcur]; omega)
        have hrcur_eq : e rcur = e ⟨rv + 1, hrv⟩ := rfl
        have hrprv_eq : e rprv = e ⟨rv, by omega⟩ := rfl
        rw [hrcur_eq, hrprv_eq] at hdiff ⊢
        omega
    have himg : Finset.univ.image (partFn c) = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩; rw [hrec r]; exact he_mem r
      · intro hx
        have hrange : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hcardS]; exact hx
        rcases hrange with ⟨r, rfl⟩
        exact ⟨r, hrec r⟩
    have hsumc : ∑ j : Fin k, (j.val + 1) * c j = n - k ^ 2 := by
      have hs1 : (Finset.univ.image (partFn c)).sum id = ∑ r : Fin k, partFn c r := by
        rw [Finset.sum_image (fun a _ b _ h => hpart_inj c h)]; simp
      rw [himg, hsumS, hpart_sum c] at hs1
      omega
    refine ⟨c, ?_, himg⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j => ?_, hsumc⟩
    have hle : (j.val + 1) * c j ≤ ∑ i : Fin k, (i.val + 1) * c i :=
      Finset.single_le_sum (f := fun i : Fin k => (i.val + 1) * c i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    nlinarith

lemma solve_a039924 :
    ∀ G : ℕ → PowerSeries ℤ,
      (∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) →
      ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) =
        (a286041 n : ℤ) - (a286316 n : ℤ) := by
  intro G hG n
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) =
      (((Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k)).card : ℤ) := by
    intro k _
    rw [G_eq_prod G hG k, PowerSeries.coeff_X_pow_mul']
    by_cases hk : k ^ 2 ≤ n
    · simp only [hk, ite_true]
      rw [coeff_prod_invOneSubPow k (n - k ^ 2), card_tuple_eq_card_diff2 n k hk]
    · simp only [hk, ite_false]
      have hemp : (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
        intro _ hpart hcard
        rcases hpart with ⟨hpos, hsumS, hdiff2⟩
        let e : Fin k ↪o ℕ := S.orderEmbOfFin hcard
        have he_lb : ∀ r : Fin k, 2 * r.val + 1 ≤ e r := by
          intro r
          rcases r with ⟨rv, hrv⟩
          induction rv with
          | zero => exact hpos (e ⟨0, hrv⟩) (Finset.orderEmbOfFin_mem S hcard ⟨0, hrv⟩)
          | succ rv ih =>
            have h1 := ih (by omega)
            have h2 := hdiff2 (e ⟨rv, by omega⟩) (Finset.orderEmbOfFin_mem S hcard _)
              (e ⟨rv + 1, hrv⟩) (Finset.orderEmbOfFin_mem S hcard _)
              (e.strictMono (by simp [Fin.lt_def]))
            simp only at h1 ⊢
            omega
        have hsum_ge : k ^ 2 ≤ S.sum id := by
          have hSimg : S = Finset.univ.image e := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            have hr := Finset.range_orderEmbOfFin S hcard
            exact (Set.ext_iff.mp hr x).symm
          have hSsum : S.sum id = ∑ r : Fin k, e r := by
            conv_lhs => rw [hSimg]
            rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
            simp
          rw [hSsum]
          have hodd : ∑ r : Fin k, (2 * r.val + 1) = k ^ 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun r => 2 * r + 1), sum_odd_range]
          rw [← hodd]
          exact Finset.sum_le_sum (fun r _ => he_lb r)
        omega
      simp [hemp]
  rw [Finset.sum_congr rfl (fun k hk => by rw [hterm k hk])]
  -- Split the sum over `k ∈ range (n + 1)` into even and odd `k`!
  have hcard_le : ∀ S ∈ (Finset.Icc 1 n).powerset.filter (IsDiff2Partition n), S.card < n + 1 := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hle := Finset.card_le_card hS.1
    rw [Nat.card_Icc] at hle
    omega
  have hpart_even : a286041 n =
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        ((Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k)).card := by
    unfold a286041
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hpow, hpart, heven⟩
        refine ⟨S.card, ⟨?_, heven⟩, hpow, hpart, rfl⟩
        exact hcard_le S (Finset.mem_filter.mpr ⟨hpow, hpart⟩)
      · rintro ⟨k, ⟨_, heven⟩, hpow, hpart, rfl⟩
        exact ⟨hpow, hpart, heven⟩
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  have hpart_odd : a286316 n =
      ∑ k ∈ (Finset.range (n + 1)).filter Odd,
        ((Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k)).card := by
    unfold a286316
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hpow, hpart, hodd⟩
        refine ⟨S.card, ⟨?_, hodd⟩, hpow, hpart, rfl⟩
        exact hcard_le S (Finset.mem_filter.mpr ⟨hpow, hpart⟩)
      · rintro ⟨k, ⟨_, hodd⟩, hpow, hpart, rfl⟩
        exact ⟨hpow, hpart, hodd⟩
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hpart_even, hpart_odd]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd_filt : (Finset.range (n + 1)).filter (fun k => ¬ Even k) =
      (Finset.range (n + 1)).filter Odd := by
    ext k; simp [Nat.not_even_iff_odd]
  rw [hodd_filt]
  have hev_sum : ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (-1 : ℤ) ^ k * (((Finset.Icc 1 n).powerset.filter
          (fun S => IsDiff2Partition n S ∧ S.card = k)).card : ℤ) =
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (((Finset.Icc 1 n).powerset.filter
          (fun S => IsDiff2Partition n S ∧ S.card = k)).card : ℤ) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have he : Even k := (Finset.mem_filter.mp hk).2
    rw [he.neg_one_pow, one_mul]
  have hodd_sum : ∑ k ∈ (Finset.range (n + 1)).filter Odd,
        (-1 : ℤ) ^ k * (((Finset.Icc 1 n).powerset.filter
          (fun S => IsDiff2Partition n S ∧ S.card = k)).card : ℤ) =
      - ∑ k ∈ (Finset.range (n + 1)).filter Odd,
        (((Finset.Icc 1 n).powerset.filter
          (fun S => IsDiff2Partition n S ∧ S.card = k)).card : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have ho : Odd k := (Finset.mem_filter.mp hk).2
    rw [ho.neg_one_pow]; ring
  rw [hev_sum, hodd_sum]
  ring

end OMA.P_oeis_a039924

theorem OMA.solution : type_of% @OMA.S_oeis_a039924.main :=
  OMA.P_oeis_a039924.solve_a039924
