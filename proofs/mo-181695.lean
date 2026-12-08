import OMAStatements.S_mo_181695

open OMA.S_mo_181695

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  let w : E := (R - S) v
  have hcoord (i : ι) :
      inner ℝ (b i) w = (eig i - μ) * inner ℝ (b i) v := by
    dsimp only [w]
    rw [sub_apply, hS, inner_sub_right, inner_smul_right]
    have hs' := hs (b i) v
    change inner ℝ (R (b i)) v = inner ℝ (b i) (R v) at hs'
    rw [← hs', he i, inner_smul_left]
    simp [sub_mul, mul_comm]
  have hbessel :
      ∑ i ∈ t, (inner ℝ (b i) w) ^ 2 ≤ ‖w‖ ^ 2 := by
    have h : ∑ i ∈ t, ‖inner ℝ (b i) w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      b.orthonormal.sum_inner_products_le w
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hpoint (i : ι) (hi : i ∈ t) :
      δ ^ 2 * (inner ℝ (b i) v) ^ 2 ≤ (inner ℝ (b i) w) ^ 2 := by
    have hgap : δ ^ 2 ≤ (eig i - μ) ^ 2 := by
      have hprod : 0 ≤ (|eig i - μ| - δ) * (|eig i - μ| + δ) :=
        mul_nonneg (sub_nonneg.mpr (hg i hi))
          (add_nonneg (abs_nonneg _) hd.le)
      have habs : δ ^ 2 ≤ |eig i - μ| ^ 2 := by
        nlinarith
      simpa [sq_abs] using habs
    calc
      δ ^ 2 * (inner ℝ (b i) v) ^ 2
          ≤ (eig i - μ) ^ 2 * (inner ℝ (b i) v) ^ 2 :=
        mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
      _ = (inner ℝ (b i) w) ^ 2 := by
        rw [hcoord i]
        ring
  have hsum :
      δ ^ 2 * (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖w‖ ^ 2 := by
    calc
      δ ^ 2 * (∑ i ∈ t, (inner ℝ (b i) v) ^ 2)
          = ∑ i ∈ t, δ ^ 2 * (inner ℝ (b i) v) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ t, (inner ℝ (b i) w) ^ 2 := by
        exact Finset.sum_le_sum fun i hi => hpoint i hi
      _ ≤ ‖w‖ ^ 2 := hbessel
  have hA : 0 ≤ ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt_sq :
      (Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2)) ^ 2
        = ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 :=
    Real.sq_sqrt hA
  have hmain :
      Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖w‖ / δ := by
    apply (le_div_iff₀ hd).2
    have hsquares :
        (Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ) ^ 2 ≤ ‖w‖ ^ 2 := by
      calc
        (Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ) ^ 2
            = δ ^ 2 * (Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2)) ^ 2 := by
          ring
        _ = δ ^ 2 * (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) := by
          rw [hsqrt_sq]
        _ ≤ ‖w‖ ^ 2 := hsum
    by_contra! hlt
    have hs := mul_self_lt_mul_self (norm_nonneg w) hlt
    nlinarith
  have hw : ‖w‖ ≤ ‖R - S‖ := by
    calc
      ‖w‖ = ‖(R - S) v‖ := rfl
      _ ≤ ‖R - S‖ * ‖v‖ := (R - S).le_opNorm v
      _ = ‖R - S‖ := by rw [hv, mul_one]
  calc
    Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖w‖ / δ := hmain
    _ ≤ ‖R - S‖ / δ := by gcongr
