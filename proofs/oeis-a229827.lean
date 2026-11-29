import OMAStatements.S_oeis_a229827
import Mathlib

namespace OMA.P_oeis_a229827

private lemma disprove_a229827 :
    ¬ (∀ (F : Type) [Field F],
        (Infinite F ∨ ∃ (_ : Fintype F), 7 < Fintype.card F) →
        ∀ (n : ℕ) (hn : 2 < n),
        ∀ (A : Finset F), A.card = n →
        ∀ (P : Polynomial F),
          (∀ p : ℕ, p.Prime → CharP F p → P.natDegree < p - 1) →
          (∀ c : F, P ≠ Polynomial.C c - Polynomial.X) →
          ∃ f : Fin n ≃ A,
            Function.Injective (fun i : Fin n =>
              P.eval (f i).val + (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val)) := by
  intro h
  let A : Finset ℚ := {0, 1, 2}
  have hAcard : A.card = 3 := by decide
  let P : Polynomial ℚ :=
    Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 - Polynomial.C (5 / 2 : ℚ) * Polynomial.X
  have hchar : ∀ p : ℕ, p.Prime → CharP ℚ p → P.natDegree < p - 1 := by
    intro p hp hcp
    have hp0 : (p : ℚ) = 0 := CharP.cast_eq_zero ℚ p
    have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact absurd hp0 hpne
  have hnotlin : ∀ c : ℚ, P ≠ Polynomial.C c - Polynomial.X := by
    intro c hEq
    have hcoeff := congr_arg (fun Q : Polynomial ℚ => Q.coeff 2) hEq
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
  have hinf : Infinite ℚ ∨ ∃ (_ : Fintype ℚ), 7 < Fintype.card ℚ := Or.inl inferInstance
  obtain ⟨f, hinj⟩ := h ℚ hinf 3 (by decide) A hAcard P hchar hnotlin
  have hP0 : P.eval (0 : ℚ) = 0 := by
    simp [P]
  have hP1 : P.eval (1 : ℚ) = -1 := by
    simp [P]; norm_num
  have hP2 : P.eval (2 : ℚ) = 1 := by
    simp [P]; norm_num
  have hm0 : (f ⟨0, by decide⟩).val ∈ A := (f ⟨0, by decide⟩).property
  have hm1 : (f ⟨1, by decide⟩).val ∈ A := (f ⟨1, by decide⟩).property
  have hm2 : (f ⟨2, by decide⟩).val ∈ A := (f ⟨2, by decide⟩).property
  have hne01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun hval => by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := f.injective (Subtype.ext hval)
    exact absurd this (by decide)
  have hne02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun hval => by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := f.injective (Subtype.ext hval)
    exact absurd this (by decide)
  have hne12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun hval => by
    have : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := f.injective (Subtype.ext hval)
    exact absurd this (by decide)
  have h01 : P.eval (f ⟨0, by decide⟩).val + (f ⟨1, by decide⟩).val ≠
      P.eval (f ⟨1, by decide⟩).val + (f ⟨2, by decide⟩).val := fun hEq => by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := hinj hEq
    exact absurd this (by decide)
  have h02 : P.eval (f ⟨0, by decide⟩).val + (f ⟨1, by decide⟩).val ≠
      P.eval (f ⟨2, by decide⟩).val + (f ⟨0, by decide⟩).val := fun hEq => by
    have : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := hinj hEq
    exact absurd this (by decide)
  have h12 : P.eval (f ⟨1, by decide⟩).val + (f ⟨2, by decide⟩).val ≠
      P.eval (f ⟨2, by decide⟩).val + (f ⟨0, by decide⟩).val := fun hEq => by
    have : (⟨1, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := hinj hEq
    exact absurd this (by decide)
  simp only [A, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  rcases hm0 with h0 | h0 | h0 <;>
    rcases hm1 with h1 | h1 | h1 <;>
    rcases hm2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2, hP0, hP1, hP2] at hne01 hne02 hne12 h01 h02 h12 <;>
    (first
      | exact absurd rfl hne01
      | exact absurd rfl hne02
      | exact absurd rfl hne12
      | (apply h01; norm_num; done)
      | (apply h02; norm_num; done)
      | (apply h12; norm_num))

end OMA.P_oeis_a229827

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229827.main) :=
  OMA.P_oeis_a229827.disprove_a229827
