import OMAStatements.S_mo_11925
import Mathlib

open OMA.S_mo_11925
open Real

theorem OMA.solution : type_of% @OMA.S_mo_11925.main := by
  intro T ρ a b x y t W u hT hρ ha hb hx hy hxy hResponse
  rcases hResponse with ⟨q, v, hqv, hsum, hboundaryY, hboundaryX⟩
  let i0 : Index := (0, 0)
  let c : ℝ := Real.sqrt ((T / ρ) * 2)
  have hc : c ^ 2 = (T / ρ) * 2 := by
    dsimp [c]
    exact Real.sq_sqrt (mul_nonneg (div_nonneg hT.le hρ.le) (by norm_num))
  have heigen : eigen i0 = 2 := by
    norm_num [i0, eigen]
  let h : ℝ → ℝ := fun r => cos (c * (r - t))
  let dh : ℝ → ℝ := fun r => -c * sin (c * (r - t))
  let q' : Index → ℝ → ℝ := fun i => q i + if i = i0 then h else (0 : ℝ → ℝ)
  let v' : Index → ℝ → ℝ := fun i => v i + if i = i0 then dh else (0 : ℝ → ℝ)
  let u' : ℝ → ℝ → ℝ → ℝ := fun X Y r => u X Y r + h r * phi i0 X Y
  have hlin : ∀ r, HasDerivAt (fun z : ℝ => c * (z - t)) c r := by
    intro r
    have h' := ((hasDerivAt_id r).sub_const t).const_mul c
    simpa using h'
  have hh_deriv : ∀ r, HasDerivAt h (dh r) r := by
    intro r
    have hlinr := hlin r
    have hcos := hlinr.cos
    dsimp [h, dh]
    convert hcos using 1
    ring
  have hdh_deriv : ∀ r, HasDerivAt dh (-(c ^ 2) * h r) r := by
    intro r
    have hlinr := hlin r
    have hsin := hlinr.sin.const_mul (-c)
    simpa [h, dh, pow_two, mul_comm, mul_left_comm, mul_assoc] using hsin
  refine ⟨u', ?_, ?_⟩
  · refine ⟨q', v', ?_, ?_, ?_, ?_⟩
    · intro i r
      constructor
      · by_cases hi : i = i0
        · subst i
          have hd := (hqv i0 r).1.add (hh_deriv r)
          have hqeq : q' i0 = fun z => q i0 z + h z := by
            ext z
            simp [q', i0]
          have hveq : v' i0 r = v i0 r + dh r := by
            simp [v', i0]
          rw [hqeq, hveq]
          exact hd
        · have hqeq : q' i = q i := by
            ext z
            simp [q', hi]
          have hveq : v' i r = v i r := by
            simp [v', hi]
          rw [hqeq, hveq]
          exact (hqv i r).1
      · by_cases hi : i = i0
        · subst i
          let C : ℝ := 4 / (π ^ 2 * ρ) * phi i0 a b
          change HasDerivAt (fun s => v' i0 s - C * W s)
            (-(T / ρ) * eigen i0 * q' i0 r) r
          have hbase : HasDerivAt (fun s => v i0 s - C * W s)
              (-(T / ρ) * eigen i0 * q i0 r) r := by
            simpa [C] using (hqv i0 r).2
          have hdh := hdh_deriv r
          have hsum_deriv : HasDerivAt (fun s => (v i0 s - C * W s) + dh s)
              ((-(T / ρ) * eigen i0 * q i0 r) + (-(c ^ 2) * h r)) r :=
            hbase.add hdh
          have hfun : (fun s => v' i0 s - C * W s) =
              (fun s => (v i0 s - C * W s) + dh s) := by
            ext s
            simp [v', i0]
            ring
          rw [hfun]
          convert hsum_deriv using 1
          have hqeqr : q' i0 r = q i0 r + h r := by
            simp [q', i0]
          have hc2 : c ^ 2 = (T / ρ) * eigen i0 := by
            rw [heigen]
            exact hc
          rw [hqeqr, hc2]
          ring
        · let C : ℝ := 4 / (π ^ 2 * ρ) * phi i a b
          change HasDerivAt (fun s => v' i s - C * W s)
            (-(T / ρ) * eigen i * q' i r) r
          have hbase : HasDerivAt (fun s => v i s - C * W s)
              (-(T / ρ) * eigen i * q i r) r := by
            simpa [C] using (hqv i r).2
          have hfun : (fun s => v' i s - C * W s) =
              (fun s => v i s - C * W s) := by
            ext s
            simp [v', hi]
          have hqeqr : q' i r = q i r := by
            simp [q', hi]
          rw [hfun, hqeqr]
          exact hbase
    · intro X hX Y hY r
      have hbase := hsum X hX Y hY r
      have hfun : (fun i => q' i r * phi i X Y) =
          (fun i => q i r * phi i X Y +
            (if i = i0 then h r * phi i0 X Y else 0)) := by
        ext i
        by_cases hi : i = i0
        · subst i
          simp [q', i0, add_mul]
        · simp [q', hi]
      rw [hfun]
      have hadd := hbase.add (hasSum_ite_eq i0 (h r * phi i0 X Y))
      simpa [u'] using hadd
    · intro Y r
      constructor
      · simp [u', phi, i0, (hboundaryY Y r).1]
      · simp [u', phi, i0, (hboundaryY Y r).2]
    · intro X r
      constructor
      · simp [u', phi, i0, (hboundaryX X r).1]
      · simp [u', phi, i0, (hboundaryX X r).2]
  · have hsinx : sin x ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
    have hsiny : sin y ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    have hphi : phi i0 x y ≠ 0 := by
      have hphi_eq : phi i0 x y = sin x * sin y := by
        simp [phi, i0]
      rw [hphi_eq]
      exact mul_ne_zero hsinx hsiny
    have hh_t : h t = 1 := by
      simp [h]
    intro heq
    have heq' : u x y t + h t * phi i0 x y = u x y t := by
      simpa [u'] using heq
    have hmul : h t * phi i0 x y = 0 := by
      linarith
    rw [hh_t, one_mul] at hmul
    exact hphi hmul
