import OMAStatements.S_mo_363924
import Mathlib

open OMA.S_mo_363924
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    intro M p x N _hN
    have hd : F (M + N) p x - F M p x = N := by
      unfold F
      ring
    rw [hd]
    simp
  · have hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} (hf0 : f 0 = 0)
        (hb : ∀ᶠ x in 𝓝 (0 : ℝ), |f x| ≤ x ^ 2) : HasDerivAt f 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      have hlit : (fun h : ℝ => f h) =o[𝓝 0] fun h => h := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [hb, Metric.ball_mem_nhds (0 : ℝ) hc] with x hx hxc
        have hxc' : |x| < c := by
          simpa [Real.dist_eq] using hxc
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        calc
          |f x| ≤ x ^ 2 := hx
          _ = |x| * |x| := by rw [← sq_abs]; ring
          _ ≤ c * |x| := mul_le_mul_of_nonneg_right hxc'.le (abs_nonneg x)
      simpa [hf0] using hlit
    let g : ℝ → ℝ := fun x => (max 0 x) ^ 3 / 12
    let h : ℝ → ℝ := fun x => (max 0 x) ^ 2 / 4
    let q : ℝ → ℝ := fun x => max 0 x / 2
    have hg_bound : ∀ᶠ x in 𝓝 (0 : ℝ), |g x| ≤ x ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      have hx' : |x| < 1 := by
        simpa [Real.dist_eq] using hx
      rcases le_total 0 x with hx0 | hx0
      · have hx1 : x ≤ 1 := le_of_lt (lt_of_le_of_lt (le_abs_self x) hx')
        have hmax : max 0 x = x := max_eq_right hx0
        have hcube : x ^ 3 ≤ x ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
        change |(max 0 x) ^ 3 / 12| ≤ x ^ 2
        rw [hmax, abs_of_nonneg (by positivity : 0 ≤ x ^ 3 / 12)]
        nlinarith [sq_nonneg x]
      · have hmax : max 0 x = 0 := max_eq_left hx0
        change |(max 0 x) ^ 3 / 12| ≤ x ^ 2
        simp [hmax, sq_nonneg x]
    have hh_bound : ∀ᶠ x in 𝓝 (0 : ℝ), |h x| ≤ x ^ 2 := by
      refine Filter.Eventually.of_forall fun x => ?_
      rcases le_total 0 x with hx0 | hx0
      · have hmax : max 0 x = x := max_eq_right hx0
        change |(max 0 x) ^ 2 / 4| ≤ x ^ 2
        rw [hmax, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4)]
        nlinarith [sq_nonneg x]
      · have hmax : max 0 x = 0 := max_eq_left hx0
        change |(max 0 x) ^ 2 / 4| ≤ x ^ 2
        simp [hmax, sq_nonneg x]
    have hg_zero : HasDerivAt g (h 0) 0 := by
      have hz := hasDerivAt_zero_of_sq_bound (f := g) (by simp [g]) hg_bound
      simpa [h] using hz
    have hh_zero : HasDerivAt h (q 0) 0 := by
      have hz := hasDerivAt_zero_of_sq_bound (f := h) (by simp [h]) hh_bound
      simpa [q] using hz
    have hg (x : ℝ) : HasDerivAt g (h x) x := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have heq : g =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
          filter_upwards [Iio_mem_nhds hx] with t ht
          change (max 0 t) ^ 3 / 12 = 0
          rw [max_eq_left ht.le]
          norm_num
        have hp : HasDerivAt (fun _ : ℝ => 0) (h x) x := by
          simpa [h, max_eq_left hx.le] using (hasDerivAt_const x (0 : ℝ))
        exact heq.hasDerivAt_iff.mpr hp
      · exact hg_zero
      · have heq : g =ᶠ[𝓝 x] fun t : ℝ => t ^ 3 / 12 := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          change (max 0 t) ^ 3 / 12 = t ^ 3 / 12
          rw [max_eq_right ht.le]
        have hp' : HasDerivAt (fun t : ℝ => t ^ 3 / 12) (x ^ 2 / 4) x := by
          convert ((hasDerivAt_id x).pow 3).div_const 12 using 1 <;>
            norm_num <;> (try ring) <;> rfl
        have hp : HasDerivAt (fun t : ℝ => t ^ 3 / 12) (h x) x := by
          simpa [h, max_eq_right hx.le] using hp'
        exact heq.hasDerivAt_iff.mpr hp
    have hh (x : ℝ) : HasDerivAt h (q x) x := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have heq : h =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
          filter_upwards [Iio_mem_nhds hx] with t ht
          change (max 0 t) ^ 2 / 4 = 0
          rw [max_eq_left ht.le]
          norm_num
        have hp : HasDerivAt (fun _ : ℝ => 0) (q x) x := by
          simpa [q, max_eq_left hx.le] using (hasDerivAt_const x (0 : ℝ))
        exact heq.hasDerivAt_iff.mpr hp
      · exact hh_zero
      · have heq : h =ᶠ[𝓝 x] fun t : ℝ => t ^ 2 / 4 := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          change (max 0 t) ^ 2 / 4 = t ^ 2 / 4
          rw [max_eq_right ht.le]
        have hp' : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
          convert ((hasDerivAt_id x).pow 2).div_const 4 using 1 <;>
            norm_num <;> (try ring) <;> rfl
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (q x) x := by
          simpa [q, max_eq_right hx.le] using hp'
        exact heq.hasDerivAt_iff.mpr hp
    have hg_diff : Differentiable ℝ g := fun x => (hg x).differentiableAt
    have hh_diff : Differentiable ℝ h := fun x => (hh x).differentiableAt
    have hderg : deriv g = h := funext fun x => (hg x).deriv
    have hderh : deriv h = q := funext fun x => (hh x).deriv
    have hq_cont : Continuous q := by
      change Continuous (fun x : ℝ => max 0 x / 2)
      exact (continuous_const.max continuous_id).div_const 2
    have hh_contDiff : ContDiff ℝ 1 h := by
      rw [contDiff_one_iff_deriv]
      refine ⟨hh_diff, ?_⟩
      rw [hderh]
      exact hq_cont
    have hg_contDiff : ContDiff ℝ 2 g := by
      have ht : ContDiff ℝ (1 + 1) g := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨hg_diff, ?_, ?_⟩
        · simp
        · rw [hderg]
          exact hh_contDiff
      norm_num at ht
      exact ht
    have hu_contDiff (ε C : ℝ) : ContDiff ℝ 2 (u ε C) := by
      change ContDiff ℝ 2 (fun x : ℝ => ε + g (x + C))
      have hcomp : ContDiff ℝ 2 (fun x : ℝ => g (x + C)) :=
        hg_contDiff.comp (contDiff_id.add contDiff_const)
      exact contDiff_const.add hcomp
    have hu_deriv (ε C x : ℝ) : HasDerivAt (u ε C) (h (x + C)) x := by
      change HasDerivAt (fun t : ℝ => ε + g (t + C)) (h (x + C)) x
      have hxc : HasDerivAt (fun t : ℝ => t + C) 1 x := by
        simpa using (hasDerivAt_id x).add_const C
      have hc := ((hg (x + C)).comp x hxc).const_add ε
      simpa [Function.comp_def] using hc
    have hu_deriv2 (ε C x : ℝ) : HasDerivAt (deriv (u ε C)) (q (x + C)) x := by
      have hder : deriv (u ε C) = fun t => h (t + C) :=
        funext fun t => (hu_deriv ε C t).deriv
      rw [hder]
      have hxc : HasDerivAt (fun t : ℝ => t + C) 1 x := by
        simpa using (hasDerivAt_id x).add_const C
      have hc := (hh (x + C)).comp x hxc
      simpa [Function.comp_def] using hc
    have hu_pde (ε C x : ℝ) :
        F (deriv (deriv (u ε C)) x) (deriv (u ε C) x) x = 0 := by
      rw [(hu_deriv2 ε C x).deriv, (hu_deriv ε C x).deriv]
      have hm : 0 ≤ max 0 (x + C) := le_max_left _ _
      have hid : Real.sqrt |h (x + C)| = q (x + C) := by
        have heq : h (x + C) = (q (x + C)) ^ 2 := by
          dsimp [h, q]
          ring
        rw [heq, abs_of_nonneg (sq_nonneg _),
          Real.sqrt_sq (div_nonneg hm (by norm_num))]
      change q (x + C) - Real.sqrt |h (x + C)| = 0
      rw [hid]
      exact sub_self _
    intro K hK
    let ε : ℝ := 9 / (256 * K)
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    refine ⟨ε, hε, hu_contDiff ε (1 / 4), ?_, ?_, ?_⟩
    · intro x _hx
      have hnonneg : 0 ≤ (max 0 (x + 1 / 4)) ^ 3 / 12 := by
        exact div_nonneg (pow_nonneg (le_max_left _ _) 3) (by norm_num)
      change 0 < ε + (max 0 (x + 1 / 4)) ^ 3 / 12
      exact add_pos_of_pos_of_nonneg hε hnonneg
    · intro x
      exact hu_pde ε (1 / 4) x
    · have hu_neg : u ε (1 / 4) (-1 / 2) = ε := by
        norm_num [u]
      have hu_pos : u ε (1 / 4) (1 / 2) = ε + 9 / 256 := by
        norm_num [u]
      have hKε : K * ε = 9 / 256 := by
        dsimp [ε]
        field_simp [hK.ne'] <;> ring
      rw [hu_pos, hu_neg]
      apply (lt_div_iff₀ hε).2
      rw [hKε]
      linarith
