import OMAStatements.S_mse_3268475

open OMA.S_mse_3268475

namespace CollatzTrajectoryAux

lemma trajectory (es : List ℕ) (n m : ℕ) (h : follows es n m) :
    2 ^ es.sum * m = 3 ^ es.length * n + correction es := by
  induction es generalizing n with
  | nil => simpa [follows, correction] using h.symm
  | cons e es ih =>
    obtain ⟨n', hs, ht⟩ := h
    have hi := ih n' ht
    simp only [List.sum_cons, List.length_cons, correction, pow_add, pow_succ]
    nlinarith [congrArg (fun x : ℕ => 3 ^ es.length * x) hs,
      congrArg (fun x : ℕ => 2 ^ e * x) hi]

end CollatzTrajectoryAux

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro es n m h
  have heq := CollatzTrajectoryAux.trajectory es n m h
  refine ⟨heq, ?_⟩
  simp [Nat.ModEq, heq, Nat.add_mod, Nat.mul_mod]
