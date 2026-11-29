import OMAStatements.S_oeis_a079555
import Mathlib

namespace OMA.P_oeis_a079555

open Finset Filter Topology

/-- Term `a n = 1 / ∏_{i=1}^n (2^i - 1)` for `n : ℕ` (with `a 0 = 1`, `a 1 = 1`). -/
private noncomputable def eulerTerm (n : ℕ) : ℝ :=
  (1 : ℝ) / ∏ i ∈ Finset.Icc 1 n, ((2 : ℝ) ^ i - 1)

/-- Finite `q`-binomial correction factor `∏_{j=1}^n (1 - (1/2)^(N + 1 - j))`. -/
private noncomputable def corrFactor (N n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ (N + 1 - j))

private lemma prod_two_pow_sub_one_pos (n : ℕ) :
    0 < ∏ i ∈ Finset.Icc 1 n, ((2 : ℝ) ^ i - 1) := by
  refine Finset.prod_pos (fun i hi => ?_)
  simp only [Finset.mem_Icc] at hi
  have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ i :=
    pow_le_pow_right₀ (by norm_num) hi.1
  linarith

private lemma eulerTerm_nonneg (n : ℕ) : 0 ≤ eulerTerm n := by
  unfold eulerTerm
  exact div_nonneg zero_le_one (le_of_lt (prod_two_pow_sub_one_pos n))

private lemma eulerTerm_le_inv_pow (n : ℕ) : eulerTerm n ≤ (1 / 2 : ℝ) ^ (n - 1) := by
  unfold eulerTerm
  cases n with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hprod_ge : (2 : ℝ) ^ m ≤ ∏ i ∈ Finset.Icc 1 (m + 1), ((2 : ℝ) ^ i - 1) := by
      induction m with
      | zero => norm_num
      | succ r ih =>
        have hIcc : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        have hfac : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 2) - 1 := by
          have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (r + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        rw [pow_succ']
        nlinarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ (prod_two_pow_sub_one_pos (m + 1))]
    calc
      (1 : ℝ) = (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ m * ∏ i ∈ Finset.Icc 1 (m + 1), ((2 : ℝ) ^ i - 1) := by
        exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)

private lemma summable_eulerTerm : Summable eulerTerm := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n - 1)) := by
    have h1 : Summable (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h1
    cases n with
    | zero => norm_num
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      ring_nf; rfl
  exact Summable.of_nonneg_of_le eulerTerm_nonneg eulerTerm_le_inv_pow hgeom

private lemma corrFactor_nonneg (N n : ℕ) (_hn : n ≤ N) : 0 ≤ corrFactor N n := by
  unfold corrFactor
  refine Finset.prod_nonneg (fun j hj => ?_)
  simp only [Finset.mem_Icc] at hj
  have h1 : (1 / 2 : ℝ) ^ (N + 1 - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma corrFactor_le_one (N n : ℕ) : corrFactor N n ≤ 1 := by
  unfold corrFactor
  refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
  · have h1 : (1 / 2 : ℝ) ^ (N + 1 - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1 - j) := by positivity
    linarith

private lemma corrFactor_tendsto_one (n : ℕ) :
    Tendsto (fun N : ℕ => corrFactor N n) atTop (nhds 1) := by
  unfold corrFactor
  have h1 : (1 : ℝ) = ∏ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
  rw [h1]
  refine tendsto_finsetProd (Finset.Icc 1 n) (fun j _ => ?_)
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1 - j)) atTop (nhds 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hshift : Tendsto (fun N : ℕ => N + 1 - j) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b + j, fun N hN => by omega⟩)
    exact h0.comp hshift
  simpa using tendsto_const_nhds.sub hpow

/-- Polynomial `P_N(X) = ∏_{k=1}^N (1 + (1/2)^k * X) ∈ ℝ[X]`. -/
private noncomputable def eulerPoly (N : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.Icc 1 N, (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X)

/-- Functional equation: `(1 + (1/2) * X) * P_N((1/2) * X) = (1 + (1/2)^(N+1) * X) * P_N(X)`. -/
private lemma eulerPoly_func_eq (N : ℕ) :
    (1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X) *
      (eulerPoly N).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) =
    (1 + Polynomial.C ((1 / 2 : ℝ) ^ (N + 1)) * Polynomial.X) * eulerPoly N := by
  unfold eulerPoly
  rw [Polynomial.prod_comp]
  have hcomp : ∏ k ∈ Finset.Icc 1 N,
        (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X).comp
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) =
      ∏ k ∈ Finset.Icc 2 (N + 1), (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X) := by
    refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro _ _ _ _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; exact ⟨m - 1, by omega, by omega⟩
    · intro k _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, pow_succ]
  rw [hcomp]
  have hL : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hR : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  calc
    (1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X) *
        ∏ k ∈ Finset.Icc 2 (N + 1), (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X)
      = ∏ k ∈ Finset.Icc 1 (N + 1), (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X) := by
        rw [hL, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), pow_one]
    _ = (1 + Polynomial.C ((1 / 2 : ℝ) ^ (N + 1)) * Polynomial.X) *
        ∏ k ∈ Finset.Icc 1 N, (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X) := by
        rw [hR, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma coeff_comp_C_mul_X (P : Polynomial ℝ) (a : ℝ) (n : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff n = a ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]; ring
  | monomial k b =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

private lemma eulerPoly_coeff (N : ℕ) :
    ∀ n : ℕ, n ≤ N → (eulerPoly N).coeff n = eulerTerm n * corrFactor N n := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : (eulerPoly N).coeff 0 = (eulerPoly N).eval 0 := Polynomial.coeff_zero_eq_eval_zero _
    rw [h0]
    simp [eulerPoly, eulerTerm, corrFactor, Polynomial.eval_prod]
  | succ m ih =>
    intro hm
    have hfe := congr_arg (fun P : Polynomial ℝ => P.coeff (m + 1)) (eulerPoly_func_eq N)
    have hcoeff_lin : ∀ (a : ℝ) (Q : Polynomial ℝ),
        ((1 + Polynomial.C a * Polynomial.X) * Q).coeff (m + 1) =
        Q.coeff (m + 1) + a * Q.coeff m := by
      intro a Q
      rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    rw [hcoeff_lin, hcoeff_lin, coeff_comp_C_mul_X, coeff_comp_C_mul_X] at hfe
    have hih := ih (by omega)
    have hrearr : (1 - (1 / 2 : ℝ) ^ (m + 1)) * (eulerPoly N).coeff (m + 1) =
        ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (N + 1)) * (eulerPoly N).coeff m := by
      have hp : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']
      rw [← mul_assoc, hp] at hfe
      linarith
    have hfac_ne : (1 - (1 / 2 : ℝ) ^ (m + 1)) ≠ 0 := by
      have : (1 / 2 : ℝ) ^ (m + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hstep_term : eulerTerm (m + 1) =
        eulerTerm m / ((2 : ℝ) ^ (m + 1) - 1) := by
      unfold eulerTerm
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), div_div, mul_comm]
    have hstep_corr : corrFactor N (m + 1) =
        corrFactor N m * (1 - (1 / 2 : ℝ) ^ (N + 1 - (m + 1))) := by
      unfold corrFactor
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
    have hpow_eq : (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (N + 1) =
        (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ (N + 1 - (m + 1))) := by
      rw [mul_sub, mul_one, ← pow_add, show (m + 1) + (N + 1 - (m + 1)) = N + 1 by omega]
    have h2_eq : (1 - (1 / 2 : ℝ) ^ (m + 1)) =
        (1 / 2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) - 1) := by
      rw [mul_sub, mul_one, ← mul_pow]; norm_num
    have h2sub_ne : ((2 : ℝ) ^ (m + 1) - 1) ≠ 0 := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hhalf_ne : ((1 / 2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
    rw [hih, hpow_eq, h2_eq] at hrearr
    have hcancel : ((2 : ℝ) ^ (m + 1) - 1) * (eulerPoly N).coeff (m + 1) =
        (1 - (1 / 2 : ℝ) ^ (N + 1 - (m + 1))) * (eulerTerm m * corrFactor N m) := by
      apply mul_left_cancel₀ hhalf_ne
      linarith
    rw [hstep_term, hstep_corr]
    field_simp [h2sub_ne]
    linarith

private lemma eulerPoly_natDegree_le (N : ℕ) : (eulerPoly N).natDegree ≤ N := by
  unfold eulerPoly
  calc
    (∏ k ∈ Finset.Icc 1 N, (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X)).natDegree
      ≤ ∑ k ∈ Finset.Icc 1 N, (1 + Polynomial.C ((1 / 2 : ℝ) ^ k) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, 1 := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
    _ = N := by simp [Nat.card_Icc]

private lemma finite_prod_eq_sum (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 2 : ℝ) ^ k) =
      ∑ n ∈ Finset.range (N + 1), eulerTerm n * corrFactor N n := by
  have heval : (eulerPoly N).eval 1 = ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 2 : ℝ) ^ k) := by
    simp [eulerPoly, Polynomial.eval_prod]
  rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (eulerPoly_natDegree_le N))]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [one_pow, mul_one, eulerPoly_coeff N n hnle]

private lemma tsum_eulerTerm_eq :
    ∑' n : ℕ, eulerTerm n =
      2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1) := by
  have hs := summable_eulerTerm
  have h1 := hs.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, eulerTerm i = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [eulerTerm]
    norm_num
  have htail : ∀ k : ℕ, eulerTerm (k + 2) =
      (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1) := by
    intro k
    unfold eulerTerm
    have hIcc : Finset.Icc 1 (k + 2) = insert 1 (Finset.Icc 2 (k + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    norm_num
  rw [← h1, h01]
  congr 1
  exact tsum_congr htail

lemma solve_a079555 :
    Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 2 : ℝ) ^ k))
      atTop
      (nhds (2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1))) := by
  rw [← tsum_eulerTerm_eq]
  simp_rw [finite_prod_eq_sum]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpart : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, eulerTerm n) atTop
      (nhds (∑' n : ℕ, eulerTerm n)) := summable_eulerTerm.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hpart
  obtain ⟨M, hM⟩ := hpart (ε / 2) (by linarith)
  have hM_dist := hM M le_rfl
  rw [Real.dist_eq] at hM_dist
  have hM_le : ∑ n ∈ Finset.range M, eulerTerm n ≤ ∑' n : ℕ, eulerTerm n :=
    summable_eulerTerm.sum_le_tsum (Finset.range M) (fun n _ => eulerTerm_nonneg n)
  have hM_gap : (∑' n : ℕ, eulerTerm n) - ∑ n ∈ Finset.range M, eulerTerm n < ε / 2 := by
    rw [abs_of_nonpos (by linarith)] at hM_dist
    linarith
  have hlimM : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range M, eulerTerm n * corrFactor N n) atTop
      (nhds (∑ n ∈ Finset.range M, eulerTerm n)) := by
    have h1 : ∑ n ∈ Finset.range M, eulerTerm n = ∑ n ∈ Finset.range M, eulerTerm n * 1 := by simp
    rw [h1]
    exact tendsto_finsetSum (Finset.range M) (fun n _ =>
      tendsto_const_nhds.mul (corrFactor_tendsto_one n))
  rw [Metric.tendsto_atTop] at hlimM
  obtain ⟨N0, hN0⟩ := hlimM (ε / 2) (by linarith)
  refine ⟨max M N0, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left M N0) hN
  have hNN0 : N0 ≤ N := le_trans (le_max_right M N0) hN
  have hupper : ∑ n ∈ Finset.range (N + 1), eulerTerm n * corrFactor N n ≤ ∑' n : ℕ, eulerTerm n := by
    calc
      ∑ n ∈ Finset.range (N + 1), eulerTerm n * corrFactor N n
        ≤ ∑ n ∈ Finset.range (N + 1), eulerTerm n := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have h1 := eulerTerm_nonneg n
          have h2 := corrFactor_le_one N n
          nlinarith
      _ ≤ ∑' n : ℕ, eulerTerm n :=
          summable_eulerTerm.sum_le_tsum (Finset.range (N + 1)) (fun n _ => eulerTerm_nonneg n)
  have hlower : ∑ n ∈ Finset.range M, eulerTerm n * corrFactor N n ≤
      ∑ n ∈ Finset.range (N + 1), eulerTerm n * corrFactor N n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
    · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
    · simp only [Finset.mem_range] at hn
      exact mul_nonneg (eulerTerm_nonneg n) (corrFactor_nonneg N n (by omega))
  have hN0_dist := hN0 N hNN0
  rw [Real.dist_eq] at hN0_dist ⊢
  have hN0_abs : |(∑ n ∈ Finset.range M, eulerTerm n * corrFactor N n) -
      ∑ n ∈ Finset.range M, eulerTerm n| < ε / 2 := hN0_dist
  rw [abs_lt] at hN0_abs ⊢
  constructor <;> linarith

end OMA.P_oeis_a079555

theorem OMA.solution : type_of% @OMA.S_oeis_a079555.main :=
  OMA.P_oeis_a079555.solve_a079555
