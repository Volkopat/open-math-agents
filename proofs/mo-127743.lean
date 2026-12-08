import OMAStatements.S_mo_127743
import Mathlib

open OMA.S_mo_127743

private lemma mo127743_hasDerivAt_const_entry (z c : ℂ) :
    HasDerivAt (fun _ : ℂ => c) 0 z := by
  simpa using (hasDerivAt_const (x := z) (c := c))

theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, ?_, ?_⟩
  · intro z hz i j
    have h : (A z * (1 : Mat) - (1 : Mat) * A z) i j = 0 := by
      simp
    rw [h]
    simpa using (mo127743_hasDerivAt_const_entry z ((1 : Mat) i j))
  · intro hM hN z hz i j
    have hfun : (fun t : ℂ => (N t * M t) i j) =
        fun t : ℂ => N t i 0 * M t 0 j + N t i 1 * M t 1 j := by
      funext t
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : HasDerivAt (fun t : ℂ => N t i 0 * M t 0 j)
        (((C z * N z - N z * B z) i 0) * M z 0 j +
          N z i 0 * ((B z * M z - M z * A z) 0 j)) z := by
      exact (hN z hz i 0).mul (hM z hz 0 j)
    have h1 : HasDerivAt (fun t : ℂ => N t i 1 * M t 1 j)
        (((C z * N z - N z * B z) i 1) * M z 1 j +
          N z i 1 * ((B z * M z - M z * A z) 1 j)) z := by
      exact (hN z hz i 1).mul (hM z hz 1 j)
    have hsum : HasDerivAt
        (fun t : ℂ => N t i 0 * M t 0 j + N t i 1 * M t 1 j)
        ((((C z * N z - N z * B z) i 0) * M z 0 j +
            N z i 0 * ((B z * M z - M z * A z) 0 j)) +
          (((C z * N z - N z * B z) i 1) * M z 1 j +
            N z i 1 * ((B z * M z - M z * A z) 1 j))) z := by
      exact h0.add h1
    have hder :
        ((((C z * N z - N z * B z) i 0) * M z 0 j +
            N z i 0 * ((B z * M z - M z * A z) 0 j)) +
          (((C z * N z - N z * B z) i 1) * M z 1 j +
            N z i 1 * ((B z * M z - M z * A z) 1 j))) =
        (C z * (N z * M z) - (N z * M z) * A z) i j := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
      ring
    rw [hfun]
    rw [← hder]
    exact hsum
  · intro hM y hy z hz i
    have hfun : (fun t : ℂ => ((M t).mulVec (y t)) i) =
        fun t : ℂ => M t i 0 * y t 0 + M t i 1 * y t 1 := by
      funext t
      simp [Matrix.mulVec]
    have h0 : HasDerivAt (fun t : ℂ => M t i 0 * y t 0)
        (((B z * M z - M z * A z) i 0) * y z 0 +
          M z i 0 * ((A z).mulVec (y z) 0)) z := by
      exact (hM z hz i 0).mul (hy z hz 0)
    have h1 : HasDerivAt (fun t : ℂ => M t i 1 * y t 1)
        (((B z * M z - M z * A z) i 1) * y z 1 +
          M z i 1 * ((A z).mulVec (y z) 1)) z := by
      exact (hM z hz i 1).mul (hy z hz 1)
    have hsum : HasDerivAt
        (fun t : ℂ => M t i 0 * y t 0 + M t i 1 * y t 1)
        ((((B z * M z - M z * A z) i 0) * y z 0 +
            M z i 0 * ((A z).mulVec (y z) 0)) +
          (((B z * M z - M z * A z) i 1) * y z 1 +
            M z i 1 * ((A z).mulVec (y z) 1))) z := by
      exact h0.add h1
    have hder :
        ((((B z * M z - M z * A z) i 0) * y z 0 +
            M z i 0 * ((A z).mulVec (y z) 0)) +
          (((B z * M z - M z * A z) i 1) * y z 1 +
            M z i 1 * ((A z).mulVec (y z) 1))) =
        ((B z).mulVec ((M z).mulVec (y z))) i := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [hfun]
    rw [← hder]
    exact hsum
