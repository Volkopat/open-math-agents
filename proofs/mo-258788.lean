import OMAStatements.S_mo_258788

open OMA.S_mo_258788

theorem OMA.solution : type_of% @OMA.S_mo_258788.main := by
  intro g hg
  let G : ℕ × ℕ →. ℕ := fun a =>
    (Nat.rfind fun y => (fun m => decide (m = 0)) <$>
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a.1) (Nat.pair a.2 y)).map g
  have hP : Partrec G := by
    have he : Partrec₂ (fun (a : ℕ × ℕ) (y : ℕ) =>
        Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a.1) (Nat.pair a.2 y)) :=
      Nat.Partrec.Code.eval_part.comp
        ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.fst))
        (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    have h1 : Partrec₂ (fun (a : ℕ × ℕ) (y : ℕ) =>
        (fun m => decide (m = 0)) <$>
          Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a.1) (Nat.pair a.2 y)) :=
      Partrec.map he (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0)).to_comp
    exact (Partrec.rfind h1).map (hg.comp Computable.snd)
  have hN : Nat.Partrec (fun n => G n.unpair) := by
    exact Partrec.nat_iff.1 (hP.comp Computable.unpair)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hN
  refine ⟨fun e => Encodable.encode (Nat.Partrec.Code.curry c e), ?_, ?_⟩
  · exact (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c)
      Primrec.id)).to_comp
  · intro e
    funext x
    simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hc, Nat.unpair_pair]
    simp [G, Phi]
