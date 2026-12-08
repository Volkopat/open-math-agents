import OMAStatements.S_mo_261512

open OMA.S_mo_261512
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261512.main) := by
  classical
  intro h
  let _ : IsFiniteMeasure cell := by
    constructor
    simp [cell]
  rcases h 1 4 (by norm_num) (by norm_num) with
    ⟨E, hE, hEreal, hEcreal, g, hgint, hgflux⟩
  have hsqrt : Real.sqrt ((1 : ℝ) * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsqrt] at hgflux
  have hg_ae : g =ᵐ[cell]
      E.piecewise (fun _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [hgflux] with x hx
    by_cases hxE : x ∈ E
    · simp [hxE] at hx
      simpa [hxE] using hx
    · simp [hxE] at hx
      have hxval : g x = 1 / 2 := by linarith
      simpa [hxE] using hxval
  have hpiece : (∫ x, E.piecewise (fun _ => (2 : ℝ))
      (fun _ => (1 / 2 : ℝ)) x ∂cell) = 5 / 4 := by
    calc
      (∫ x, E.piecewise (fun _ => (2 : ℝ))
          (fun _ => (1 / 2 : ℝ)) x ∂cell) =
          (∫ _x in E, (2 : ℝ) ∂cell) +
            ∫ _x in Eᶜ, (1 / 2 : ℝ) ∂cell := by
        apply integral_piecewise hE
        · exact (integrable_const _).integrableOn
        · exact (integrable_const _).integrableOn
      _ = 5 / 4 := by
        simp only [setIntegral_const, hEreal, hEcreal, smul_eq_mul]
        norm_num
  have hcalc : (∫ x, g x ∂cell) = 5 / 4 :=
    (integral_congr_ae hg_ae).trans hpiece
  rw [hgint] at hcalc
  norm_num at hcalc
