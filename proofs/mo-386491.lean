import OMAStatements.S_mo_386491
import Mathlib

open OMA.S_mo_386491

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := by
  intro a ha K M U hM hU hK
  let A : ℂ := (a : ℂ)
  let q : ℝ := M / a
  let num : ℂ → ℕ → ℂ := fun u n =>
    ∏ j ∈ Finset.range n, K (u + (j : ℂ) * A)
  let den : ℂ → ℕ → ℂ := fun u n =>
    ∏ j ∈ Finset.range (n + 1), (u + (j : ℂ) * A)
  let base : ℂ → ℕ → ℂ := fun u n =>
    ∏ j ∈ Finset.range n, (u + (j : ℂ) * A)
  let rem : ℂ → ℕ → ℂ := fun u n => num u n / base u n
  let major : ℕ → ℝ := fun n =>
    (1 / U) * (q ^ n / (n.factorial : ℝ))
  let F : ℂ → ℂ := fun u => ∑' n : ℕ, term K A u n
  have hre (u : ℂ) (hu : U ≤ u.re) (j : ℕ) :
      U ≤ (u + (j : ℂ) * A).re := by
    have hj : (0 : ℝ) ≤ (j : ℝ) * a :=
      mul_nonneg (Nat.cast_nonneg j) ha.le
    have h : U ≤ u.re + (j : ℝ) * a := by
      linarith
    simpa [A] using h
  have hne (u : ℂ) (hu : U ≤ u.re) : u ≠ 0 := by
    intro h
    have hU0 : U ≤ (0 : ℝ) := by
      simpa [h] using hu
    linarith
  have hnorm_re (u : ℂ) (hu : U ≤ u.re) : U ≤ ‖u‖ :=
    hu.trans ((le_abs_self u.re).trans (Complex.abs_re_le_norm u))
  have hfactor (u : ℂ) (hu : U ≤ u.re) (j : ℕ) :
      U + (j : ℝ) * a ≤ ‖u + (j : ℂ) * A‖ := by
    have hz : (u + (j : ℂ) * A).re = u.re + (j : ℝ) * a := by
      simp [A]
    calc
      U + (j : ℝ) * a ≤ (u + (j : ℂ) * A).re := by
        rw [hz]
        linarith
      _ ≤ |(u + (j : ℂ) * A).re| := le_abs_self _
      _ ≤ ‖u + (j : ℂ) * A‖ := Complex.abs_re_le_norm _
  have hden (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
      U * a ^ n * (n.factorial : ℝ) ≤ ‖den u n‖ := by
    induction n with
    | zero =>
        simpa [den] using hnorm_re u hu
    | succ n ih =>
        have hprod : den u (n + 1) =
            den u n * (u + ((n + 1 : ℕ) : ℂ) * A) := by
          simp [den, Finset.prod_range_succ]
        rw [hprod, norm_mul]
        have hlast : (((n + 1 : ℕ) : ℝ) * a) ≤
            ‖u + ((n + 1 : ℕ) : ℂ) * A‖ := by
          calc
            (((n + 1 : ℕ) : ℝ) * a) ≤
                U + (((n + 1 : ℕ) : ℝ) * a) := by
              linarith
            _ ≤ ‖u + ((n + 1 : ℕ) : ℂ) * A‖ :=
              hfactor u hu (n + 1)
        calc
          U * a ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) =
              (U * a ^ n * (n.factorial : ℝ)) *
                ((((n + 1 : ℕ) : ℝ) * a)) := by
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one, pow_succ]
            ring
          _ ≤ ‖den u n‖ * ‖u + ((n + 1 : ℕ) : ℂ) * A‖ :=
            mul_le_mul ih hlast (by positivity) (norm_nonneg _)
  have hnum (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
      ‖num u n‖ ≤ M ^ n := by
    induction n with
    | zero =>
        simp [num]
    | succ n ih =>
        have hprod : num u (n + 1) =
            num u n * K (u + (n : ℂ) * A) := by
          simp [num, Finset.prod_range_succ]
        rw [hprod, norm_mul, pow_succ]
        exact mul_le_mul ih (hK _ (hre u hu n))
          (norm_nonneg _) (pow_nonneg hM n)
  have hterm (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
      ‖term K A u n‖ ≤ major n := by
    have hB : 0 < U * a ^ n * (n.factorial : ℝ) := by
      positivity
    have hDpos : 0 < ‖den u n‖ :=
      hB.trans_le (hden u hu n)
    change ‖num u n / den u n‖ ≤ major n
    rw [norm_div]
    calc
      ‖num u n‖ / ‖den u n‖ ≤
          M ^ n / (U * a ^ n * (n.factorial : ℝ)) := by
        apply (div_le_div_iff₀ hDpos hB).2
        calc
          ‖num u n‖ * (U * a ^ n * (n.factorial : ℝ)) ≤
              M ^ n * (U * a ^ n * (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (hnum u hu n) hB.le
          _ ≤ M ^ n * ‖den u n‖ :=
            mul_le_mul_of_nonneg_left (hden u hu n) (pow_nonneg hM n)
      _ = major n := by
        simp only [major, q, div_pow, div_eq_mul_inv, one_mul, mul_inv_rev]
        ring
  have hmajor : Summable major := by
    have hq : Summable (fun n : ℕ => q ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial q
    simpa only [major] using hq.mul_left (1 / U)
  have hsum (u : ℂ) (hu : U ≤ u.re) :
      Summable (fun n => term K A u n) :=
    Summable.of_norm_bounded (g := major) hmajor (hterm u hu)
  have hnormsum (u : ℂ) (hu : U ≤ u.re) :
      Summable (fun n => ‖term K A u n‖) := by
    refine Summable.of_norm_bounded (g := major) hmajor ?_
    intro n
    simpa only [Real.norm_eq_abs, abs_norm] using hterm u hu n
  have hFbound : ∃ C : ℝ, ∀ u : ℂ, U ≤ u.re → ‖F u‖ ≤ C := by
    refine ⟨∑' n, major n, ?_⟩
    intro u hu
    calc
      ‖F u‖ = ‖∑' n, term K A u n‖ := rfl
      _ ≤ ∑' n, ‖term K A u n‖ :=
        norm_tsum_le_tsum_norm (hnormsum u hu)
      _ ≤ ∑' n, major n :=
        Summable.tsum_le_tsum (hterm u hu) (hnormsum u hu) hmajor
  have hnum_shift (u : ℂ) (n : ℕ) :
      num u (n + 1) = K u * num (u + A) n := by
    change (∏ j ∈ Finset.range (n + 1), K (u + (j : ℂ) * A)) =
      K u * ∏ j ∈ Finset.range n, K (u + A + (j : ℂ) * A)
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  have hden_shift (u : ℂ) (n : ℕ) :
      den u (n + 1) = u * den (u + A) n := by
    change (∏ j ∈ Finset.range (n + 1 + 1), (u + (j : ℂ) * A)) =
      u * ∏ j ∈ Finset.range (n + 1), (u + A + (j : ℂ) * A)
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  have hrec (u : ℂ) (n : ℕ) :
      term K A u (n + 1) = (K u / u) * term K A (u + A) n := by
    change num u (n + 1) / den u (n + 1) =
      (K u / u) * (num (u + A) n / den (u + A) n)
    rw [hnum_shift, hden_shift]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hF_eq (u : ℂ) (hu : U ≤ u.re) :
      F u = 1 / u + (K u / u) * F (u + A) := by
    calc
      F u = term K A u 0 + ∑' n : ℕ, term K A u (n + 1) := by
        simpa only [F] using (hsum u hu).tsum_eq_zero_add
      _ = 1 / u + ∑' n : ℕ, (K u / u) * term K A (u + A) n := by
        have hz : term K A u 0 = 1 / u := by
          simp [term]
        rw [hz]
        congr 1
        apply tsum_congr
        intro n
        exact hrec u n
      _ = 1 / u + (K u / u) * F (u + A) := by
        rw [tsum_mul_left]
  have hFfun (u : ℂ) (hu : U ≤ u.re) :
      u * F u - 1 = K u * F (u + A) := by
    calc
      u * F u - 1 =
          u * (1 / u + (K u / u) * F (u + A)) - 1 := by
        rw [hF_eq u hu]
      _ = K u * F (u + A) := by
        field_simp [hne u hu] <;> ring
  refine ⟨F, ?_, ?_, hFbound, ?_⟩
  · intro u hu
    simpa only [A, F] using (hsum u hu).hasSum
  · intro u hu
    simpa only [A] using hFfun u hu
  · intro G hG hCG
    obtain ⟨C, hC⟩ := hCG
    obtain ⟨CF, hCF⟩ := hFbound
    have hD_rec (v : ℂ) (hv : U ≤ v.re) :
        G v - F v = (K v / v) * (G (v + A) - F (v + A)) := by
      have hmul : v * (G v - F v) =
          K v * (G (v + A) - F (v + A)) := by
        calc
          v * (G v - F v) = (v * G v - 1) - (v * F v - 1) := by
            ring
          _ = K v * G (v + A) - K v * F (v + A) := by
            rw [hG v hv, hFfun v hv]
          _ = K v * (G (v + A) - F (v + A)) := by
            ring
      calc
        G v - F v = v⁻¹ * (v * (G v - F v)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hne v hv), one_mul]
        _ = v⁻¹ * (K v * (G (v + A) - F (v + A))) := by
          rw [hmul]
        _ = (K v / v) * (G (v + A) - F (v + A)) := by
          simp only [div_eq_mul_inv]
          ring
    have hrem_step (u : ℂ) (n : ℕ) :
        rem u (n + 1) =
          rem u n * (K (u + (n : ℂ) * A) / (u + (n : ℂ) * A)) := by
      simp only [rem, num, base, Finset.prod_range_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hiter (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
        G u - F u =
          rem u n * (G (u + (n : ℂ) * A) - F (u + (n : ℂ) * A)) := by
      induction n with
      | zero =>
          simp [rem, num, base]
      | succ n ih =>
          rw [ih, hrem_step, hD_rec (u + (n : ℂ) * A) (hre u hu n)]
          have hs : u + (n : ℂ) * A + A =
              u + ((n + 1 : ℕ) : ℂ) * A := by
            push_cast
            ring
          rw [hs]
          ring
    have hrem_bound (u : ℂ) (hu : U ≤ u.re) (n : ℕ) :
        ‖rem u (n + 1)‖ ≤ (M / U) * (q ^ n / (n.factorial : ℝ)) := by
      have hB : 0 < U * a ^ n * (n.factorial : ℝ) := by
        positivity
      have hDpos : 0 < ‖den u n‖ :=
        hB.trans_le (hden u hu n)
      change ‖num u (n + 1) / den u n‖ ≤
        (M / U) * (q ^ n / (n.factorial : ℝ))
      rw [norm_div]
      calc
        ‖num u (n + 1)‖ / ‖den u n‖ ≤
            M ^ (n + 1) / (U * a ^ n * (n.factorial : ℝ)) := by
          apply (div_le_div_iff₀ hDpos hB).2
          calc
            ‖num u (n + 1)‖ * (U * a ^ n * (n.factorial : ℝ)) ≤
                M ^ (n + 1) * (U * a ^ n * (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right (hnum u hu (n + 1)) hB.le
            _ ≤ M ^ (n + 1) * ‖den u n‖ :=
              mul_le_mul_of_nonneg_left (hden u hu n)
                (pow_nonneg hM (n + 1))
        _ = (M / U) * (q ^ n / (n.factorial : ℝ)) := by
          simp only [q, div_pow, pow_succ, div_eq_mul_inv, mul_inv_rev]
          ring
    let B : ℝ := C + CF
    have hDB (v : ℂ) (hv : U ≤ v.re) : ‖G v - F v‖ ≤ B := by
      calc
        ‖G v - F v‖ ≤ ‖G v‖ + ‖F v‖ := norm_sub_le _ _
        _ ≤ C + CF := add_le_add (hC v hv) (hCF v hv)
        _ = B := rfl
    intro u hu
    have hbound (n : ℕ) :
        ‖G u - F u‖ ≤
          ((M / U) * B) * (q ^ n / (n.factorial : ℝ)) := by
      have hq0 : 0 ≤ q := div_nonneg hM ha.le
      have hn0 : 0 ≤ q ^ n / (n.factorial : ℝ) :=
        div_nonneg (pow_nonneg hq0 n) (by positivity)
      have hnonneg : 0 ≤ (M / U) * (q ^ n / (n.factorial : ℝ)) :=
        mul_nonneg (div_nonneg hM hU.le) hn0
      rw [hiter u hu (n + 1), norm_mul]
      calc
        ‖rem u (n + 1)‖ *
            ‖G (u + ((n + 1 : ℕ) : ℂ) * A) -
              F (u + ((n + 1 : ℕ) : ℂ) * A)‖ ≤
            ((M / U) * (q ^ n / (n.factorial : ℝ))) * B :=
          mul_le_mul (hrem_bound u hu n)
            (hDB _ (hre u hu (n + 1))) (norm_nonneg _) hnonneg
        _ = ((M / U) * B) * (q ^ n / (n.factorial : ℝ)) := by
          ring
    have ht : Filter.Tendsto
        (fun n : ℕ => ((M / U) * B) * (q ^ n / (n.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      have hlim :=
        (Real.summable_pow_div_factorial q).tendsto_atTop_zero.const_mul
          ((M / U) * B)
      simpa using hlim
    have hs : Filter.Tendsto (fun _ : ℕ => ‖G u - F u‖)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => norm_nonneg _) (fun n => hbound n)
    have hz : ‖G u - F u‖ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hs
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
