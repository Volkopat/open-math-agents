import OMAStatements.S_mo_100876

open OMA.S_mo_100876

namespace OMA.S_mo_100876

private lemma prefix_of_isInit {A : ℕ → Bool} {s t : List Bool}
    (hs : IsInit s A) (ht : IsInit t A) (hlen : s.length ≤ t.length) :
    s <+: t := by
  have heq : s = t.take s.length := by
    apply List.ext_getElem
    · rw [List.length_take, Nat.min_eq_left hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_take]
      exact (hs i hi₁).trans (ht i (lt_of_lt_of_le hi₁ hlen)).symm
  rw [heq]
  exact List.take_prefix s.length t

private lemma length_lt_Q_append {Q : List Bool → List Bool}
    (hQ : ∀ s t : List Bool, t <+: s → Q t <+: Q s)
    (hInc : ∀ s : List Bool,
      ¬ Q (s ++ [false]) <+: Q (s ++ [true]) ∧
        ¬ Q (s ++ [true]) <+: Q (s ++ [false]))
    (s : List Bool) (b : Bool) :
    (Q s).length < (Q (s ++ [b])).length := by
  have hself : Q s <+: Q (s ++ [b]) :=
    hQ (s ++ [b]) s (List.prefix_append s [b])
  have hne : Q s ≠ Q (s ++ [b]) := by
    intro heq
    cases b with
    | false =>
        apply (hInc s).1
        rw [← heq]
        exact hQ (s ++ [true]) s (List.prefix_append s [true])
    | true =>
        apply (hInc s).2
        rw [← heq]
        exact hQ (s ++ [false]) s (List.prefix_append s [false])
  exact lt_of_le_of_ne hself.length_le fun hlen => hne (hself.eq_of_length hlen)

private lemma length_le_Q {Q : List Bool → List Bool}
    (hQ : ∀ s t : List Bool, t <+: s → Q t <+: Q s)
    (hInc : ∀ s : List Bool,
      ¬ Q (s ++ [false]) <+: Q (s ++ [true]) ∧
        ¬ Q (s ++ [true]) <+: Q (s ++ [false]))
    (s : List Bool) : s.length ≤ (Q s).length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
      have h := length_lt_Q_append hQ hInc s b
      simp only [List.length_append, List.length_singleton]
      omega

private lemma finite_length_le (K : ℕ) :
    {s : List Bool | s.length ≤ K}.Finite := by
  induction K with
  | zero =>
      have hset : {s : List Bool | s.length ≤ 0} = {[]} := by
        ext s
        simp
      rw [hset]
      exact Set.finite_singleton []
  | succ K ih =>
      let f : Bool × List Bool → List Bool := fun p => p.1 :: p.2
      have hsub : {s : List Bool | s.length ≤ K + 1} ⊆
          {[]} ∪ f '' (Set.univ ×ˢ {t : List Bool | t.length ≤ K}) := by
        intro s hs
        cases s with
        | nil => simp
        | cons b t =>
            right
            refine ⟨(b, t), ?_, rfl⟩
            exact ⟨Set.mem_univ b, by simpa using hs⟩
      exact ((Set.finite_singleton []).union
        ((Set.finite_univ.prod ih).image f)).subset hsub

private lemma exists_length_gt_of_infinite {S : Set (List Bool)}
    (hS : S.Infinite) (K : ℕ) : ∃ s ∈ S, K < s.length := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  apply hS
  refine (finite_length_le K).subset ?_
  intro s hs
  exact h s hs

end OMA.S_mo_100876

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro Phi hPersist Q hQ hInc hConv A hBranch _htotal n y hEval
  rcases hEval with ⟨u, huA, huval⟩
  obtain ⟨s, hsA, hslen⟩ :=
    exists_length_gt_of_infinite hBranch (max n u.length)
  change IsInit (Q s) A at hsA
  let r := s.take n
  have hn : n ≤ s.length := by omega
  have hr_len : r.length = n := by
    dsimp [r]
    rw [List.length_take, Nat.min_eq_left hn]
  have hr_pref : r <+: s := by
    simpa [r] using (List.take_prefix n s)
  have hQrQs : Q r <+: Q s := hQ s r hr_pref
  have hconv : (Phi (Q r) n).isSome := by
    simpa [hr_len] using hConv r
  have hulen : u.length ≤ (Q s).length := by
    have hlen := length_le_Q hQ hInc s
    omega
  have huQs : u <+: Q s := prefix_of_isInit huA hsA hulen
  have hPhis : Phi (Q s) n = some y :=
    hPersist u (Q s) n y huQs huval
  cases hΦ : Phi (Q r) n with
  | none =>
      simp [hΦ] at hconv
  | some z =>
      have hzval : Phi (Q s) n = some z :=
        hPersist (Q r) (Q s) n z hQrQs hΦ
      have hzy : z = y := by
        rw [hPhis] at hzval
        exact (Option.some.inj hzval).symm
      subst z
      let v : Fin n → Bool := fun i =>
        r[i.1]'(by simpa [hr_len] using i.2)
      have hv : List.ofFn v = r := by
        apply List.ext_getElem
        · simp [hr_len]
        · intro i hi₁ hi₂
          simp [v]
      have hle := Finset.le_sup
        (f := fun w : Fin n → Bool => (Phi (Q (List.ofFn w)) n).getD 0)
        (Finset.mem_univ v)
      simpa [hv, hΦ] using hle
