import OMAStatements.S_mo_401917

open OMA.S_mo_401917

theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  intro n a M φ Φ _ hM hφ hΦ
  have hscale : ∀ X i, 0 < scale φ Φ X i := by
    intro X i
    cases i with
    | inl j => simpa [scale] using hφ X
    | inr j => simpa [scale] using hΦ X
  constructor
  · intro h
    choose C hC₀ hC using h
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC₀ i, ?_⟩
    intro X T
    have hT : T = ∑ i, T i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hL : fderiv ℝ a X T =
        ∑ i, T i • fderiv ℝ a X (Pi.single i 1) := by
      conv_lhs => rw [hT]
      rw [map_sum]
      simp
    have habs (i : Fin n ⊕ Fin n) :
        |T i / scale φ Φ X i| ≤ metricNorm φ Φ X T := by
      rw [← Real.sqrt_sq_eq_abs]
      unfold metricNorm
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (T j / scale φ Φ X j)) (Finset.mem_univ i)
    have hterm (i : Fin n ⊕ Fin n) :
        |T i| * (C i * M X / scale φ Φ X i) ≤
          C i * M X * metricNorm φ Φ X T := by
      calc
        |T i| * (C i * M X / scale φ Φ X i) =
            C i * M X * |T i / scale φ Φ X i| := by
          rw [abs_div, abs_of_pos (hscale X i)]
          ring
        _ ≤ C i * M X * metricNorm φ Φ X T :=
          mul_le_mul_of_nonneg_left (habs i)
            (mul_nonneg (hC₀ i) (hM X).le)
    rw [hL]
    calc
      ‖∑ i, T i • fderiv ℝ a X (Pi.single i 1)‖ ≤
          ∑ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i, |T i| * ‖fderiv ℝ a X (Pi.single i 1)‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, |T i| * (C i * M X / scale φ Φ X i) := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hC i X) (abs_nonneg _)
      _ ≤ ∑ i, C i * M X * metricNorm φ Φ X T :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, C i) * M X * metricNorm φ Φ X T := by
        simp only [Finset.sum_mul, mul_assoc]
  · rintro ⟨C, hC₀, hC⟩
    intro i
    refine ⟨C, hC₀, ?_⟩
    intro X
    have hsum :
        (∑ j, (((Pi.single i (1 : ℝ) : Phase n) j / scale φ Φ X j) ^ 2)) =
          (1 / scale φ Φ X i) ^ 2 := by
      calc
        (∑ j, (((Pi.single i (1 : ℝ) : Phase n) j / scale φ Φ X j) ^ 2)) =
            (((Pi.single i (1 : ℝ) : Phase n) i / scale φ Φ X i) ^ 2) := by
          apply Fintype.sum_eq_single i
          intro j hji
          simp [Pi.single_apply, hji]
        _ = (1 / scale φ Φ X i) ^ 2 := by simp
    have hm : metricNorm φ Φ X (Pi.single i 1) = 1 / scale φ Φ X i := by
      unfold metricNorm
      rw [hsum, Real.sqrt_sq (one_div_pos.mpr (hscale X i)).le]
    simpa [hm, div_eq_mul_inv, mul_assoc] using hC X (Pi.single i 1)
