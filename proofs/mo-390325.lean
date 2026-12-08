import OMAStatements.S_mo_390325

open OMA.S_mo_390325
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro l hl
    by_cases ha : l.a = 0
    · by_cases hb : l.b = 0
      · have hc : l.c ≠ 0 := by
          rcases hl with h | h | h
          · exact (h ha).elim
          · exact (h hb).elim
          · exact h
        have hjet : jetLen l = 2 := by
          simp [jetLen, ha, hb, hc]
        have hp : atP l = 0 := by
          simp [atP, ha, hb]
        rw [hjet, if_pos hp]
        norm_num
      · have hjet : jetLen l = 1 := by
          simp [jetLen, ha, hb]
        have hp : atP l ≠ 0 := by
          simpa [atP, ha] using hb
        rw [hjet, if_neg hp]
        norm_num
    · have hjet : jetLen l = 0 := by
        simp [jetLen, ha]
      rw [hjet]
      split_ifs with hp
      · norm_num
      · norm_num
  · rintro ⟨l, m, hdiv, hP⟩
    rcases hdiv with ⟨r, hr⟩
    have hpl : atP l ≠ 0 := by
      intro h
      exact hP (by simp [h])
    have hpm : atP m ≠ 0 := by
      intro h
      exact hP (by simp [h])
    have h0eval : (onJet l * onJet m).eval 0 = 0 := by
      rw [hr]
      simp
    have h0 : l.a * m.a = 0 := by
      simpa [onJet] using h0eval
    have h1eval : (onJet l * onJet m).derivative.eval 0 = 0 := by
      rw [hr]
      simp
    have h1 : l.a * m.b + l.b * m.a = 0 := by
      simpa [onJet, add_comm, add_left_comm, add_assoc] using h1eval
    have h2eval : (onJet l * onJet m).derivative.derivative.eval 0 = 0 := by
      rw [hr]
      simp
    have h2 : l.a * m.c + l.b * m.b + l.c * m.a = 0 := by
      have h := h2eval
      simp [onJet] at h
      nlinarith
    by_cases ha : l.a = 0
    · have hb : l.b ≠ 0 := by
        intro hb
        apply hpl
        simp [atP, ha, hb]
      have hd : m.a = 0 := by
        have h := h1
        rw [ha] at h
        simp only [zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hb
      have he : m.b = 0 := by
        have h := h2
        rw [ha, hd] at h
        simp only [zero_mul, zero_add, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hb
      exact hpm (by simp [atP, hd, he])
    · have hd : m.a = 0 := by
        exact (mul_eq_zero.mp h0).resolve_left ha
      have he : m.b = 0 := by
        have h := h1
        rw [hd] at h
        simp only [mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left ha
      exact hpm (by simp [atP, hd, he])
