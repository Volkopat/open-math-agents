import OMAStatements.S_mo_59245

open OMA.S_mo_59245
open scoped BigOperators
open UpperHalfPlane

namespace OMA.S_mo_59245

lemma σ_eq_self_of_det_pos {g : GL (Fin 2) ℝ}
    (hg : 0 < (Matrix.GeneralLinearGroup.det g : ℝ)) (z : ℂ) :
    UpperHalfPlane.σ g z = z := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by simpa using hg
  simp [UpperHalfPlane.σ, hg']

lemma sl_sum_smul_of_det_pos (k : ℤ) (g : GL (Fin 2) ℝ)
    (hg : 0 < (Matrix.GeneralLinearGroup.det g : ℝ)) (n : ℕ)
    (f : Fin n → ℍ → ℂ) (c : Fin n → ℂ) :
    sl k g (∑ i, c i • f i) = ∑ i, c i • sl k g (f i) := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by simpa using hg
  simp [sl, ModularForm.smul_slash, UpperHalfPlane.σ, hg']

lemma sl_sum_sub_eq (k : ℤ) (g : GL (Fin 2) ℝ)
    (hg : 0 < (Matrix.GeneralLinearGroup.det g : ℝ)) (n : ℕ)
    (f : Fin n → ℍ → ℂ) (c : Fin n → ℂ) :
    sl k g (∑ i, c i • f i) - ∑ i, c i • f i =
      ∑ i, c i • (sl k g (f i) - f i) := by
  rw [sl_sum_smul_of_det_pos k g hg n f c]
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib]

end OMA.S_mo_59245

theorem OMA.solution : type_of% @OMA.S_mo_59245.main := by
  intro H K hHK hpos R hRK hcover k n f hf c
  constructor
  · intro hK r hr
    have hrK : r ∈ K := hRK r hr
    have hrpos : 0 < (Matrix.GeneralLinearGroup.det r : ℝ) := hpos r hrK
    calc
      ∑ i, c i • (sl k r (f i) - f i)
          = sl k r (∑ i, c i • f i) - ∑ i, c i • f i := by
            rw [sl_sum_sub_eq k r hrpos n f c]
      _ = 0 := by rw [hK r hrK, sub_self]
  · intro hR g hgK
    obtain ⟨h, hrH, r, hrR, hg⟩ := hcover g hgK
    have hhK : h ∈ K := hHK.le hrH
    have hrK : r ∈ K := hRK r hrR
    have hhpos : 0 < (Matrix.GeneralLinearGroup.det h : ℝ) := hpos h hhK
    have hrpos : 0 < (Matrix.GeneralLinearGroup.det r : ℝ) := hpos r hrK
    have hFh : sl k h (∑ i, c i • f i) = ∑ i, c i • f i := by
      rw [sl_sum_smul_of_det_pos k h hhpos n f c]
      apply Finset.sum_congr rfl
      intro i _
      rw [hf i h hrH]
    have hFr : sl k r (∑ i, c i • f i) = ∑ i, c i • f i := by
      apply sub_eq_zero.mp
      rw [sl_sum_sub_eq k r hrpos n f c]
      exact hR r hrR
    calc
      sl k g (∑ i, c i • f i)
          = sl k (h * r) (∑ i, c i • f i) := by rw [hg]
      _ = sl k r (sl k h (∑ i, c i • f i)) := by
            simp [sl, SlashAction.slash_mul]
      _ = sl k r (∑ i, c i • f i) := by rw [hFh]
      _ = ∑ i, c i • f i := hFr
