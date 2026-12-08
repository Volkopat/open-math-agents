import OMAStatements.S_mo_307613

open OMA.S_mo_307613
open Matrix
open scoped Matrix.Norms.Operator
open MeasureTheory Filter Topology Set

namespace OMA.P307613

lemma hasDerivAt_E {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • A)))
      (NormedSpace.exp (-(t • A)) * (-A)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t
  simp only [smul_neg] at h
  exact h

lemma hasDerivAt_F {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • Aᵀ)))
      ((-Aᵀ) * NormedSpace.exp (-(t • Aᵀ))) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Aᵀ) t
  simp only [smul_neg] at h
  exact h

lemma F_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (-(t • Aᵀ)) = (NormedSpace.exp (-(t • A)))ᵀ := by
  rw [← Matrix.exp_transpose]
  simp

lemma hasDerivAt_G {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • A)) * S * (NormedSpace.exp (-(s • A)))ᵀ)
      (-(NormedSpace.exp (-(t • A)) * (A * S + S * Aᵀ) * (NormedSpace.exp (-(t • A)))ᵀ)) t := by
  have h := ((hasDerivAt_E A t).mul_const S).mul (hasDerivAt_F A t)
  simp only [F_eq] at h
  refine HasDerivAt.congr_deriv h ?_
  noncomm_ring

lemma hasDerivAt_entry {n : ℕ} {g : ℝ → Matrix (Fin n) (Fin n) ℝ} {g' : Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (h : HasDerivAt g g' t) (i j : Fin n) :
    HasDerivAt (fun s => g s i j) (g' i j) t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h

lemma entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |(NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j|
        ≤ K * Real.exp (-(c * t)) := by
  obtain ⟨C, c, hc, h⟩ := hA
  refine ⟨C ^ 2 * ∑ l, ∑ k, |S k l|, 2 * c, by positivity, ?_⟩
  intro t ht i j
  have hD : ∀ a b, |NormedSpace.exp (-(t • A)) a b| ≤ C * Real.exp (-(c * t)) :=
    fun a b => h t ht a b
  have hD0 : 0 ≤ C * Real.exp (-(c * t)) := (abs_nonneg _).trans (hD i i)
  have hexp : Real.exp (-(2 * c * t)) = Real.exp (-(c * t)) * Real.exp (-(c * t)) := by
    rw [← Real.exp_add]; ring_nf
  have hsum : (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j
      = ∑ l, ∑ k, NormedSpace.exp (-(t • A)) i k * S k l * NormedSpace.exp (-(t • A)) j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hsum]
  calc |∑ l, ∑ k, NormedSpace.exp (-(t • A)) i k * S k l * NormedSpace.exp (-(t • A)) j l|
      ≤ ∑ l, |∑ k, NormedSpace.exp (-(t • A)) i k * S k l * NormedSpace.exp (-(t • A)) j l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ k, |NormedSpace.exp (-(t • A)) i k * S k l * NormedSpace.exp (-(t • A)) j l| :=
        Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ k, (C * Real.exp (-(c * t))) * |S k l| * (C * Real.exp (-(c * t))) := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hD i k) le_rfl (abs_nonneg _) hD0) (hD j l)
          (abs_nonneg _) (mul_nonneg hD0 (abs_nonneg _))
    _ = (C ^ 2 * ∑ l, ∑ k, |S k l|) * Real.exp (-(2 * c * t)) := by
        rw [hexp, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

lemma continuous_entry {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Continuous (fun t : ℝ => (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j) :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_entry (hasDerivAt_G A S t) i j).continuousAt

lemma tendsto_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Tendsto (fun t : ℝ => (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j)
      atTop (𝓝 0) := by
  obtain ⟨K, c, hc, hb⟩ := entry_bound A hA S
  have h0 : Tendsto (fun t : ℝ => -(c * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
  have h1 : Tendsto (fun t : ℝ => K * Real.exp (-(c * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h0).const_mul K
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht i j

lemma integrable_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    IntegrableOn
      (fun t : ℝ => (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j)
      (Ioi 0) := by
  obtain ⟨K, c, hc, hb⟩ := entry_bound A hA S
  have hint : IntegrableOn (fun t : ℝ => K * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul K
  refine Integrable.mono' hint (continuous_entry A S i j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, neg_mul]
  exact hb t (le_of_lt ht) i j

lemma ftc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∫ t in Ioi (0 : ℝ),
      (NormedSpace.exp (-(t • A)) * (A * S + S * Aᵀ) * (NormedSpace.exp (-(t • A)))ᵀ) i j
      = S i j := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun t : ℝ => (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j)
    (f' := fun t : ℝ =>
      -((NormedSpace.exp (-(t • A)) * (A * S + S * Aᵀ) * (NormedSpace.exp (-(t • A)))ᵀ) i j))
    (a := 0) (m := 0)
    (continuous_entry A S i j).continuousWithinAt
    (fun t _ => by simpa using hasDerivAt_entry (hasDerivAt_G A S t) i j)
    (integrable_entry A hA (A * S + S * Aᵀ) i j).neg
    (tendsto_entry A hA S i j)
  rw [integral_neg] at h
  simp at h
  linarith

lemma int_AM_gen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) (Ioi 0)) (i j : Fin n) :
    (A * (Matrix.of fun i j => ∫ t in Ioi (0 : ℝ), M t i j)
      + (Matrix.of fun i j => ∫ t in Ioi (0 : ℝ), M t i j) * Aᵀ) i j
      = ∫ t in Ioi (0 : ℝ), (A * M t + M t * Aᵀ) i j := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_add, integral_finsetSum, integral_finsetSum]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const]
  · intro k _
    exact (hM i k).mul_const _
  · intro k _
    exact (hM k j).const_mul _
  · exact integrable_finsetSum _ fun k _ => (hM k j).const_mul _
  · exact integrable_finsetSum _ fun k _ => (hM i k).mul_const _

lemma int_AM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (A * stationaryCov A Q + stationaryCov A Q * Aᵀ) i j
      = ∫ t in Ioi (0 : ℝ),
        (A * (NormedSpace.exp (-(t • A)) * Q * (NormedSpace.exp (-(t • A)))ᵀ)
          + (NormedSpace.exp (-(t • A)) * Q * (NormedSpace.exp (-(t • A)))ᵀ) * Aᵀ) i j :=
  int_AM_gen A (fun t => NormedSpace.exp (-(t • A)) * Q * (NormedSpace.exp (-(t • A)))ᵀ)
    (fun i j => integrable_entry A hA Q i j) i j

lemma ring_id {R : Type*} [Ring R] (A E Q G AT : R) (h1 : A * E = E * A) (h2 : AT * G = G * AT) :
    A * (E * Q * G) + (E * Q * G) * AT = E * (A * Q + Q * AT) * G := by
  have e1 : A * (E * Q * G) = E * (A * Q) * G := by
    rw [← mul_assoc, ← mul_assoc, h1]
    simp only [mul_assoc]
  have e2 : (E * Q * G) * AT = E * (Q * AT) * G := by
    calc (E * Q * G) * AT = E * Q * (G * AT) := by simp only [mul_assoc]
      _ = E * Q * (AT * G) := by rw [h2]
      _ = E * (Q * AT) * G := by simp only [mul_assoc]
  rw [e1, e2, mul_add, add_mul]

lemma lyap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    A * stationaryCov A Q + stationaryCov A Q * Aᵀ = Q := by
  ext i j
  rw [int_AM A hA Q i j, ← ftc A hA Q i j]
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hc : A * NormedSpace.exp (-(t • A)) = NormedSpace.exp (-(t • A)) * A :=
    by simpa only [neg_smul] using (((Commute.refl A).smul_right (-t)).exp_right).eq
  have hc2 : Aᵀ * (NormedSpace.exp (-(t • A)))ᵀ = (NormedSpace.exp (-(t • A)))ᵀ * Aᵀ := by
    simpa [Matrix.transpose_mul] using (congrArg Matrix.transpose hc).symm
  simp only
  rw [ring_id A _ Q _ Aᵀ hc hc2]

lemma sym_entry {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (t : ℝ) (i j : Fin n) :
    (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) j i
      = (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ) i j := by
  have h : (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ)ᵀ
      = NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ := by
    simp [Matrix.transpose_mul, hS, mul_assoc]
  calc _ = (NormedSpace.exp (-(t • A)) * S * (NormedSpace.exp (-(t • A)))ᵀ)ᵀ i j := rfl
    _ = _ := by rw [h]

lemma cov_herm {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (stationaryCov A (B * Bᵀ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, stationaryCov, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact sym_entry A (B * Bᵀ) (by simp) t i j

lemma quad_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t)))
    (x : Fin n → ℝ) :
    x ⬝ᵥ (stationaryCov A (B * Bᵀ) *ᵥ x)
      = ∫ t in Ioi (0 : ℝ),
        x ⬝ᵥ ((NormedSpace.exp (-(t • A)) * (B * Bᵀ) * (NormedSpace.exp (-(t • A)))ᵀ) *ᵥ x) := by
  have e : ∀ t : ℝ,
      x ⬝ᵥ ((NormedSpace.exp (-(t • A)) * (B * Bᵀ) * (NormedSpace.exp (-(t • A)))ᵀ) *ᵥ x)
      = ∑ i, ∑ j, x i * ((NormedSpace.exp (-(t • A)) * (B * Bᵀ)
          * (NormedSpace.exp (-(t • A)))ᵀ) i j * x j) := by
    intro t
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [e]
  rw [integral_finsetSum]
  · simp only [dotProduct, Matrix.mulVec, stationaryCov, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_mul_const]
    · intro j _
      exact ((integrable_entry A hA (B * Bᵀ) i j).mul_const (x j)).const_mul (x i)
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      ((integrable_entry A hA (B * Bᵀ) i j).mul_const (x j)).const_mul (x i)

lemma cov_psd {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t))) :
    (stationaryCov A (B * Bᵀ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cov_herm A B) fun x => ?_
  rw [star_trivial, quad_eq A B hA x]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
  have hM : NormedSpace.exp (-(t • A)) * (B * Bᵀ) * (NormedSpace.exp (-(t • A)))ᵀ
      = (NormedSpace.exp (-(t • A)) * B) * (NormedSpace.exp (-(t • A)) * B)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hM]
  have := (Matrix.posSemidef_self_mul_conjTranspose
    (NormedSpace.exp (-(t • A)) * B)).dotProduct_mulVec_nonneg x
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

end OMA.P307613

open OMA.P307613 in
theorem OMA.solution : type_of% @OMA.S_mo_307613.main := by
  intro n m A B hA
  refine ⟨cov_psd A B hA, lyap A hA (B * Bᵀ), ?_⟩
  intro S hS
  ext i j
  have := ftc A hA S i j
  rw [hS] at this
  simp only [stationaryCov, Matrix.of_apply]
  exact this.symm
