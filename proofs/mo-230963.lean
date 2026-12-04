import OMAStatements.S_mo_230963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  let s : ℝ := Real.sqrt lam
  let a : ℝ := s * L / 2
  let c : ℝ := α / (s * Real.sinh a)
  let U : ℝ → ℝ := OMA.S_mo_230963.u lam L α
  have hs : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hlam
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hsq : s * s = lam := by
    dsimp [s]
    exact Real.mul_self_sqrt hlam.le
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hc : 0 < c := div_pos hα (mul_pos hs hsinh)
  have hU (x : ℝ) :
      U x = c * Real.cosh (s * (x - L / 2)) := rfl
  have hlin (x : ℝ) :
      HasDerivAt (fun y : ℝ => s * (y - L / 2)) s x := by
    simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul s
  have hu (x : ℝ) :
      HasDerivAt U (c * Real.sinh (s * (x - L / 2)) * s) x := by
    have h :=
      ((Real.hasDerivAt_cosh (s * (x - L / 2))).comp x (hlin x)).const_mul c
    have h' : HasDerivAt (fun y : ℝ => c * Real.cosh (s * (y - L / 2)))
        (c * (Real.sinh (s * (x - L / 2)) * s)) x := by
      simpa [Function.comp_apply] using h
    have hfun : U = fun y : ℝ => c * Real.cosh (s * (y - L / 2)) := by
      funext y
      exact hU y
    rw [hfun]
    convert h' using 1
    ring
  have hderiv :
      deriv U = fun x => c * Real.sinh (s * (x - L / 2)) * s := by
    funext x
    exact (hu x).deriv
  have hv (x : ℝ) :
      HasDerivAt (fun y : ℝ => c * Real.sinh (s * (y - L / 2)) * s)
        (lam * U x) x := by
    have h :=
      (((Real.hasDerivAt_sinh (s * (x - L / 2))).comp x
        (hlin x)).const_mul c).mul_const s
    have heq :
        c * (Real.cosh (s * (x - L / 2)) * s) * s = lam * U x := by
      rw [hU]
      calc
        c * (Real.cosh (s * (x - L / 2)) * s) * s =
            c * Real.cosh (s * (x - L / 2)) * (s * s) := by ring
        _ = c * Real.cosh (s * (x - L / 2)) * lam := by rw [hsq]
        _ = lam * (c * Real.cosh (s * (x - L / 2))) := by ring
    rw [← heq]
    exact h
  have hsecond (x : ℝ) : deriv (deriv U) x = lam * U x := by
    rw [hderiv]
    exact (hv x).deriv
  have h0arg : s * (0 - L / 2) = -a := by
    dsimp [a]
    ring
  have hLarg : s * (L - L / 2) = a := by
    dsimp [a]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change -(deriv (deriv U) x) + lam * U x = 0
    rw [hsecond x]
    ring
  · change -(deriv U 0) = α
    rw [hderiv]
    change -(c * Real.sinh (s * (0 - L / 2)) * s) = α
    rw [h0arg, Real.sinh_neg]
    dsimp [c]
    field_simp [hs.ne', hsinh.ne'] <;> ring
  · change deriv U L = α
    rw [hderiv]
    change c * Real.sinh (s * (L - L / 2)) * s = α
    rw [hLarg]
    dsimp [c]
    field_simp [hs.ne', hsinh.ne'] <;> ring
  · intro x hx
    change U x ≤ U 0
    have habsx : |x - L / 2| ≤ L / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have habs : |s * (x - L / 2)| ≤ a := by
      rw [abs_mul, abs_of_pos hs]
      calc
        s * |x - L / 2| ≤ s * (L / 2) :=
          mul_le_mul_of_nonneg_left habsx hs.le
        _ = a := by
          dsimp [a]
          ring
    have hcosh_abs (y : ℝ) : Real.cosh |y| = Real.cosh y := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, Real.cosh_neg]
    have hle : Real.cosh |s * (x - L / 2)| ≤ Real.cosh a := by
      exact Real.cosh_strictMonoOn.monotoneOn
        (Set.mem_Ici.mpr (abs_nonneg (s * (x - L / 2))))
        (Set.mem_Ici.mpr ha.le) habs
    rw [hU x, hU 0, h0arg, Real.cosh_neg]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [← hcosh_abs (s * (x - L / 2))]
    exact hle
  · change U 0 = α / Real.sqrt lam *
      (Real.cosh (Real.sqrt lam * L / 2) /
        Real.sinh (Real.sqrt lam * L / 2))
    rw [hU 0, h0arg, Real.cosh_neg]
    change c * Real.cosh a = α / s * (Real.cosh a / Real.sinh a)
    dsimp [c]
    field_simp [hs.ne', hsinh.ne'] <;> ring
  · have hsinh_half : 0 < Real.sinh (1 / 2 : ℝ) :=
      Real.sinh_pos_iff.mpr (by norm_num)
    have hval : OMA.S_mo_230963.u 1 1 1 0 =
        Real.cosh (1 / 2 : ℝ) / Real.sinh (1 / 2 : ℝ) := by
      simp [OMA.S_mo_230963.u, Real.cosh_neg, div_eq_mul_inv, mul_comm]
    rw [hval, gt_iff_lt, lt_div_iff₀ hsinh_half]
    simpa using Real.sinh_lt_cosh (1 / 2 : ℝ)
  · intro lam' α' hlam' hα' M
    have hs' : 0 < Real.sqrt lam' := Real.sqrt_pos.2 hlam'
    let K : ℝ := α' / Real.sqrt lam'
    let d : ℝ := K / (|M| + 1)
    have hK : 0 < K := div_pos hα' hs'
    have hMd : 0 < |M| + 1 := by positivity
    have hd : 0 < d := div_pos hK hMd
    have har : 0 < Real.arsinh d := by
      rw [← Real.sinh_pos_iff, Real.sinh_arsinh]
      exact hd
    refine ⟨2 * Real.arsinh d / Real.sqrt lam',
      div_pos (mul_pos (by norm_num) har) hs', ?_⟩
    have harg :
        Real.sqrt lam' * (2 * Real.arsinh d / Real.sqrt lam') / 2 =
          Real.arsinh d := by
      field_simp [hs'.ne'] <;> ring
    rw [harg, Real.sinh_arsinh]
    change M < K * (Real.cosh (Real.arsinh d) / d)
    have hKd : K / d = |M| + 1 := by
      dsimp [d]
      field_simp [hK.ne', hMd.ne'] <;> ring
    have hlt : M < K / d := by
      rw [hKd]
      exact lt_of_le_of_lt (le_abs_self M) (lt_add_one _)
    have hfrac : (1 : ℝ) / d ≤ Real.cosh (Real.arsinh d) / d := by
      have hi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right (Real.one_le_cosh (Real.arsinh d)) hi
    calc
      M < K / d := hlt
      _ = K * (1 / d) := by ring
      _ ≤ K * (Real.cosh (Real.arsinh d) / d) :=
        mul_le_mul_of_nonneg_left hfrac hK.le
