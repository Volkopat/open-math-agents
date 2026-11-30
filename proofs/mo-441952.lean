import OMAStatements.S_mo_441952
import Mathlib

open Filter Topology
open scoped Matrix
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_441952.main := by
  classical
  intro n _ _ A hA hpsd c hc hub x
  have hA' : A.IsHermitian := by
    ext i j
    simpa using (congr_fun (congr_fun hA j) i).symm
  let U : Matrix n n ℝ :=
    (Matrix.IsHermitian.eigenvectorUnitary hA' : Matrix n n ℝ)
  let d : n → ℝ := Matrix.IsHermitian.eigenvalues hA'
  have hUmem : U ∈ Matrix.unitaryGroup n ℝ := by
    simpa [U] using hA'.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  have hU'U : Uᴴ * U = 1 := mul_eq_one_comm.mp hUU
  have hdecomp : A = U * Matrix.diagonal d * Uᴴ := by
    rw [Matrix.IsHermitian.spectral_theorem hA']
    ext i j
    simp [U, d, Matrix.mul_apply]
  have hspec : Uᴴ * A * U = Matrix.diagonal d := by
    calc
      Uᴴ * A * U = Uᴴ * (U * Matrix.diagonal d * Uᴴ) * U := by rw [hdecomp]
      _ = (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU'U]; simp
  have hAU : A * U = U * Matrix.diagonal d := by
    calc
      A * U = (U * Matrix.diagonal d * Uᴴ) * U := by rw [hdecomp]
      _ = U * Matrix.diagonal d * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d := by rw [hU'U]; simp
  have hUH : Uᴴ = Uᵀ := by
    ext i j
    simp
  have dot_mulVec (M : Matrix n n ℝ) (u v : n → ℝ) :
      u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have diag_mulVec_apply (e : n → ℝ) (v : n → ℝ) (i : n) :
      (Matrix.diagonal e *ᵥ v) i = e i * v i := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  have single_dotProduct (i : n) (v : n → ℝ) :
      (Pi.single i 1 : n → ℝ) ⬝ᵥ v = v i := by
    simp [dotProduct, Pi.single_apply]
  have hAv (z : n → ℝ) :
      A *ᵥ (U *ᵥ z) = U *ᵥ (Matrix.diagonal d *ᵥ z) := by
    calc
      A *ᵥ (U *ᵥ z) = (A * U) *ᵥ z := by rw [Matrix.mulVec_mulVec]
      _ = (U * Matrix.diagonal d) *ᵥ z := by rw [hAU]
      _ = U *ᵥ (Matrix.diagonal d *ᵥ z) := by rw [Matrix.mulVec_mulVec]
  have hquad (z : n → ℝ) :
      (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) = z ⬝ᵥ (Matrix.diagonal d *ᵥ z) := by
    rw [hAv, dot_mulVec, Matrix.mulVec_mulVec, ← hUH, hU'U]
    simp
  have hnormU (z : n → ℝ) :
      (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
    rw [dot_mulVec, Matrix.mulVec_mulVec, ← hUH, hU'U]
    simp
  have diag_single (i : n) :
      Matrix.diagonal d *ᵥ (Pi.single i 1 : n → ℝ) = Pi.single i (d i) := by
    ext j
    rw [diag_mulVec_apply]
    by_cases hji : j = i
    · subst j
      simp
    · simp [Pi.single_apply, hji, Ne.symm hji]
  have hds (i : n) :
      (Pi.single i 1 : n → ℝ) ⬝ᵥ
        (Matrix.diagonal d *ᵥ (Pi.single i 1 : n → ℝ)) = d i := by
    rw [diag_single]
    simpa using single_dotProduct i (Pi.single i (d i))
  have hones (i : n) :
      (Pi.single i 1 : n → ℝ) ⬝ᵥ (Pi.single i 1 : n → ℝ) = 1 := by
    simpa using single_dotProduct i (Pi.single i (1 : ℝ))
  have hd0 (i : n) : 0 ≤ d i := by
    have h := hpsd (U *ᵥ (Pi.single i 1 : n → ℝ))
    rw [hquad, hds] at h
    exact h
  have hdc (i : n) : d i ≤ c := by
    have h := hub (U *ᵥ (Pi.single i 1 : n → ℝ))
    rw [hquad, hnormU, hds, hones] at h
    simpa using h
  let B : Matrix n n ℝ := 1 - (1 / c) • A
  let D : Matrix n n ℝ := Matrix.diagonal (fun i => 1 - d i / c)
  have hBD : Uᴴ * B * U = D := by
    calc
      Uᴴ * B * U = Uᴴ * U - (1 / c) • (Uᴴ * A * U) := by
        simp only [B, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
          Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = 1 - (1 / c) • Matrix.diagonal d := by rw [hU'U, hspec]
      _ = D := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [D, div_eq_mul_inv, mul_comm]
        · simp [D, hij]
  have hpow (k : ℕ) : Uᴴ * B ^ k * U = D ^ k := by
    induction k with
    | zero => simpa only [pow_zero, Matrix.mul_one] using hU'U
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        Uᴴ * (B ^ k * B) * U = Uᴴ * B ^ k * 1 * B * U := by
          simp [Matrix.mul_assoc]
        _ = Uᴴ * B ^ k * (U * Uᴴ) * B * U := by rw [hUU]
        _ = (Uᴴ * B ^ k * U) * (Uᴴ * B * U) := by
          simp only [Matrix.mul_assoc]
        _ = D ^ k * D := by rw [ih, hBD]
  have hBpower (k : ℕ) : B ^ k = U * D ^ k * Uᴴ := by
    calc
      B ^ k = (U * Uᴴ) * B ^ k * (U * Uᴴ) := by rw [hUU]; simp
      _ = U * (Uᴴ * B ^ k * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D ^ k * Uᴴ := by rw [hpow]
  let z : n → ℝ := Uᴴ *ᵥ x
  let q : n → ℝ := fun i => if d i = 0 then z i else 0
  let zk : ℕ → n → ℝ := fun k i => (1 - d i / c) ^ k * z i
  have hz : Tendsto zk atTop (𝓝 q) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : d i = 0
    · simp [zk, q, hi]
    · have hdpos : 0 < d i := lt_of_le_of_ne (hd0 i) (Ne.symm hi)
      have hdiv : d i / c ≤ 1 := (div_le_one hc).2 (hdc i)
      have hr0 : 0 ≤ 1 - d i / c := by linarith
      have hdiv0 : 0 < d i / c := div_pos hdpos hc
      have hr1 : 1 - d i / c < 1 := by linarith
      have hpow0 : Tendsto (fun k : ℕ => (1 - d i / c) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa [zk, q, hi] using hpow0.mul_const (z i)
  have hDpow (k : ℕ) :
      D ^ k = Matrix.diagonal (fun i => (1 - d i / c) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp [D, pow_succ, ih, Matrix.diagonal_mul_diagonal]
  have hzk (k : ℕ) : D ^ k *ᵥ z = zk k := by
    rw [hDpow]
    ext i
    rw [diag_mulVec_apply]
  have hform (k : ℕ) : B ^ k *ᵥ x = U *ᵥ zk k := by
    calc
      B ^ k *ᵥ x = (U * D ^ k * Uᴴ) *ᵥ x := by rw [← hBpower]
      _ = U *ᵥ (D ^ k *ᵥ z) := by
        simp [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ zk k := by rw [hzk]
  let y : n → ℝ := U *ᵥ q
  have hdq : Matrix.diagonal d *ᵥ q = 0 := by
    ext i
    rw [diag_mulVec_apply]
    by_cases hi : d i = 0
    · simp [hi]
    · simp [q, hi]
  have hAy : A *ᵥ y = 0 := by
    calc
      A *ᵥ y = A *ᵥ (U *ᵥ q) := by simp [y]
      _ = U *ᵥ (Matrix.diagonal d *ᵥ q) := hAv q
      _ = 0 := by simp [hdq]
  have hlim : Tendsto (fun k : ℕ => B ^ k *ᵥ x) atTop (𝓝 y) := by
    have hmul : Tendsto (fun k : ℕ => U *ᵥ zk k) atTop (𝓝 (U *ᵥ q)) := by
      rw [tendsto_pi_nhds]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finset_sum _ fun j _ =>
        ((tendsto_pi_nhds.mp hz) j).const_mul (U i j)
    simpa only [hform, y] using hmul
  refine ⟨y, hAy, ?_⟩
  simpa only [B] using hlim
