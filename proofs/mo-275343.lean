import OMAStatements.S_mo_275343
import Mathlib

open OMA.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map (Int.castRingHom (ZMod 2))
  have hsum_zero : ∀ j : Fin n, (∑ i : Fin n, (A i j : ZMod 2)) = 0 := by
    intro j
    have hdiv : (2 : ℤ) ∣ ∑ i : Fin n, A i j := even_iff_two_dvd.mp (hA j)
    calc
      (∑ i : Fin n, (A i j : ZMod 2))
          = ((∑ i : Fin n, A i j : ℤ) : ZMod 2) := by
              exact (map_sum (Int.castRingHom (ZMod 2))
                (fun i : Fin n => A i j) Finset.univ).symm
      _ = 0 := by
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
              exact hdiv
  have hBcol : ∀ j : Fin n, (∑ i : Fin n, B i j) = 0 := by
    intro j
    change (∑ i : Fin n, (A i j : ZMod 2)) = 0
    exact hsum_zero j
  have hBtrans : (Matrix.transpose B).mulVec (fun _ : Fin n => (1 : ZMod 2)) = 0 := by
    funext j
    change (∑ i : Fin n, B i j * (1 : ZMod 2)) = 0
    simpa using hBcol j
  have hone : (fun _ : Fin n => (1 : ZMod 2)) ≠ 0 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := by
      change (fun _ : Fin n => (1 : ZMod 2)) ⟨0, hn⟩ =
        (0 : Fin n → ZMod 2) ⟨0, hn⟩
      exact congrFun h ⟨0, hn⟩
    exact one_ne_zero h0
  have hdetBtrans : (Matrix.transpose B).det = 0 := by
    by_contra hne
    exact hone (Matrix.eq_zero_of_mulVec_eq_zero hne hBtrans)
  have hdetB : B.det = 0 := by
    rw [← Matrix.det_transpose B]
    exact hdetBtrans
  have hdet_cast : ((A.det : ℤ) : ZMod 2) = 0 := by
    have hmap : ((A.det : ℤ) : ZMod 2) = B.det := by
      change (Int.castRingHom (ZMod 2)) A.det =
        (A.map (Int.castRingHom (ZMod 2))).det
      exact RingHom.map_det (Int.castRingHom (ZMod 2)) A
    rw [hmap, hdetB]
  constructor
  · intro h
    have h1 : ((A.det : ℤ) : ZMod 2) = 0 := hdet_cast
    rw [h] at h1
    norm_num at h1
  · intro h
    have hneg : ((A.det : ℤ) : ZMod 2) = 0 := hdet_cast
    rw [h] at hneg
    norm_num at hneg
