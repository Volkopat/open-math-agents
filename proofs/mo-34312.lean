import OMAStatements.S_mo_34312

open OMA.S_mo_34312

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

lemma mem_kseq_succ (n : ℕ) (x : L) :
    x ∈ kseq k L (n + 1) ↔ qhom k L (kseq k L n) x ∈ LieIdeal.killingCompl k (L ⧸ kseq k L n) ⊤ := by
  show x ∈ LieIdeal.comap _ _ ↔ _
  exact LieIdeal.mem_comap

lemma ker_qhom (I : LieIdeal k L) : (qhom k L I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  exact LieSubmodule.Quotient.mk_eq_zero I

lemma kseq_mono_succ (n : ℕ) : kseq k L n ≤ kseq k L (n + 1) := by
  intro x hx
  rw [mem_kseq_succ]
  have : qhom k L (kseq k L n) x = 0 := by
    rw [← LieHom.mem_ker, ker_qhom]; exact hx
  rw [this]
  exact zero_mem _

lemma comap_derived_le {L' : Type*} [LieRing L'] [LieAlgebra k L'] (f : L →ₗ⁅k⁆ L')
    (J : LieIdeal k L') (l : ℕ) :
    LieAlgebra.derivedSeriesOfIdeal k L l (J.comap f) ≤
      (LieAlgebra.derivedSeriesOfIdeal k L' l J).comap f := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact le_trans (LieSubmodule.mono_lie ih ih) (LieIdeal.comap_bracket_le f)

lemma map_derived_le {L' : Type*} [LieRing L'] [LieAlgebra k L'] (f : L →ₗ⁅k⁆ L')
    (hf : Function.Surjective f) (I : LieIdeal k L) (l : ℕ) :
    LieAlgebra.derivedSeriesOfIdeal k L' l (I.map f) ≤
      (LieAlgebra.derivedSeriesOfIdeal k L l I).map f := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.map_bracket_eq f hf]
    exact LieSubmodule.mono_lie ih ih

lemma isSolvable_kseq [CharZero k] [Module.Finite k L] (n : ℕ) : LieAlgebra.IsSolvable (kseq k L n) := by
  induction n with
  | zero =>
    show LieAlgebra.IsSolvable (⊥ : LieIdeal k L)
    infer_instance
  | succ n ih =>
    obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable k (kseq k L n)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at ha
    set J := LieIdeal.killingCompl k (L ⧸ kseq k L n) ⊤ with hJ
    have hJs : LieAlgebra.IsSolvable J := by
      rw [LieAlgebra.LieIdeal.solvable_iff_le_radical]
      exact LieAlgebra.killingCompl_top_le_radical k _
    obtain ⟨b, hb⟩ := LieAlgebra.IsSolvable.solvable k J
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hb
    refine LieAlgebra.IsSolvable.mk (R := k) (k := a + b) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff]
    have h1 : LieAlgebra.derivedSeriesOfIdeal k L b (kseq k L (n + 1)) ≤ kseq k L n := by
      have := comap_derived_le (qhom k L (kseq k L n)) J b
      rw [hb] at this
      have h2 : LieAlgebra.derivedSeriesOfIdeal k L b (kseq k L (n + 1)) ≤
          (qhom k L (kseq k L n)).ker := this
      rwa [ker_qhom] at h2
    rw [← le_bot_iff, LieAlgebra.derivedSeriesOfIdeal_add (k := a) (l := b)]
    calc LieAlgebra.derivedSeriesOfIdeal k L a (LieAlgebra.derivedSeriesOfIdeal k L b (kseq k L (n + 1)))
        ≤ LieAlgebra.derivedSeriesOfIdeal k L a (kseq k L n) :=
          LieAlgebra.derivedSeriesOfIdeal_mono h1 a
      _ = ⊥ := ha

lemma kseq_le_radical [CharZero k] [Module.Finite k L] (n : ℕ) : kseq k L n ≤ LieAlgebra.radical k L := by
  rw [← LieAlgebra.LieIdeal.solvable_iff_le_radical]
  exact isSolvable_kseq n

lemma radical_le_kseq [CharZero k] [Module.Finite k L] (n : ℕ) (h : kseq k L (n + 1) = kseq k L n) :
    LieAlgebra.radical k L ≤ kseq k L n := by
  have hK : LieAlgebra.IsKilling k (L ⧸ kseq k L n) := by
    refine ⟨?_⟩
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (kseq k L n) y
    have hx : x ∈ kseq k L (n + 1) := by
      rw [mem_kseq_succ]; exact hy
    rw [h] at hx
    exact (LieSubmodule.Quotient.mk_eq_zero (kseq k L n)).mpr hx ▸ zero_mem _
  have hsurj : Function.Surjective (qhom k L (kseq k L n)) :=
    LieSubmodule.Quotient.surjective_mk' (kseq k L n)
  have hs : LieAlgebra.IsSolvable ((LieAlgebra.radical k L).map (qhom k L (kseq k L n))) := by
    obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable k (LieAlgebra.radical k L)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at ha
    refine LieAlgebra.IsSolvable.mk (R := k) (k := a) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff, ← le_bot_iff]
    have := map_derived_le (qhom k L (kseq k L n)) hsurj (LieAlgebra.radical k L) a
    rw [ha] at this
    have hm : (⊥ : LieIdeal k L).map (qhom k L (kseq k L n)) = ⊥ := by
      simp [LieIdeal.map_eq_bot_iff]
    rwa [hm] at this
  have := hs
  have hb := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable (R := k) (L := L ⧸ kseq k L n)
    ((LieAlgebra.radical k L).map (qhom k L (kseq k L n)))
  rw [LieIdeal.map_eq_bot_iff, ker_qhom] at hb
  exact hb

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro k L _ _ _ _ _
  have hwf := LieSubmodule.wellFoundedGT_of_noetherian k L L
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    (⟨kseq k L, monotone_nat_of_le_succ kseq_mono_succ⟩ : ℕ →o LieIdeal k L)
  have hN' : ∀ n, N ≤ n → kseq k L n = kseq k L N := fun n hn => (hN n hn).symm
  refine ⟨N, fun n hn => ?_⟩
  have hs : kseq k L (N + 1) = kseq k L N := hN' _ (Nat.le_succ N)
  apply le_antisymm (kseq_le_radical n)
  rw [hN' n hn]
  exact radical_le_kseq N hs
