import OMAStatements.S_mo_173567
import Mathlib

open OMA.S_mo_173567

theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  rintro ⟨v, _hv, hmax⟩
  have h0 := hmax 0
  dsimp [HasMaximalInterval] at h0
  rcases h0.1 with ⟨γ, hγ, _⟩
  have hγ' : IsIntegralCurveOn γ (fun _ => v) (Set.Ioo (-1 : ℝ) 1) := by
    simpa using hγ
  let η : ℝ → ℝ := fun u => γ (u + (1 / 2))
  have hη : IsIntegralCurveOn η (fun _ => v) (Set.Ioo (-(3 / 2 : ℝ)) (1 / 2)) := by
    intro u hu
    have ht : u + (1 / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
      rcases hu with ⟨hu1, hu2⟩
      exact ⟨by linarith, by linarith⟩
    have hderivWithin := hγ' (u + (1 / 2)) ht
    have hderiv : HasDerivAt γ (v (γ (u + (1 / 2)))) (u + (1 / 2)) :=
      hderivWithin.hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hinner : HasDerivAt (fun z : ℝ => z + (1 / 2)) 1 u := by
      simpa using (hasDerivAt_id u).add_const (1 / 2)
    have hderiv' :
        HasDerivAt γ (v (γ ((fun z : ℝ => z + (1 / 2)) u)))
          ((fun z : ℝ => z + (1 / 2)) u) := by
      simpa using hderiv
    have hcomp := hderiv'.comp u hinner
    have hcomp' : HasDerivAt (fun u : ℝ => γ (u + (1 / 2)))
        (v (γ (u + (1 / 2)))) u := by
      simpa only [Function.comp_def, mul_one] using hcomp
    simpa [η] using hcomp'.hasDerivWithinAt
  let x : ℝ := γ (1 / 2)
  have hxmax := hmax x
  dsimp [HasMaximalInterval] at hxmax
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) := by norm_num
  have hη0 : η 0 = x := by simp [η, x]
  have hsub := hxmax.2 (-(3 / 2 : ℝ)) (1 / 2) η hη hmem0 hη0
  have hmem_src : (-1 : ℝ) ∈ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) := by norm_num
  have hmem_tgt := hsub hmem_src
  have hgt : (1 : ℝ) < Real.exp (-(x ^ 2)) := by
    linarith [hmem_tgt.1]
  have hle : Real.exp (-(x ^ 2)) ≤ 1 := by
    have hle0 : -(x ^ 2) ≤ 0 := by nlinarith [sq_nonneg x]
    simpa using (Real.exp_le_exp.mpr hle0)
  linarith
