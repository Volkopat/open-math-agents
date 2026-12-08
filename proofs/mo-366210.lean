import OMAStatements.S_mo_366210

open OMA.S_mo_366210

namespace OMA.P366210

open Nat.Partrec Nat.Partrec.Code

/-- An r.e. predicate has a primitive recursive stagewise approximation of its characteristic
function. -/
lemma re_approx (S : ℕ → Prop) (hS : REPred S) :
    ∃ o : ℕ → ℕ → ℕ, Primrec₂ o ∧ (∀ s n, o s n = 0 ∨ o s n = 1) ∧
      (∀ n, S n → ∃ s0, ∀ s ≥ s0, o s n = 1) ∧ (∀ n s, ¬ S n → o s n = 0) := by
  have hp : Nat.Partrec fun n => Part.assert (S n) fun _ => Part.some 0 := by
    have := hS.map (Computable.const 0).to₂
    refine Partrec.nat_iff.1 (this.of_eq ?_)
    intro n
    exact Part.ext (by intro y; simp [Part.mem_assert_iff, eq_comm])
  obtain ⟨k, hk⟩ := exists_code.1 hp
  refine ⟨fun s n => if (evaln s k n).isSome then 1 else 0, ?_, ?_, ?_, ?_⟩
  · have h1 : Primrec₂ fun (s : ℕ) (n : ℕ) => (evaln s k n).isSome := by
      refine Primrec.option_isSome.comp ?_
      have h0 : Primrec fun p : ℕ × ℕ => ((p.1, k), p.2) :=
        Primrec.pair (Primrec.pair Primrec.fst (Primrec.const k)) Primrec.snd
      exact primrec_evaln.comp h0
    exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const true) |>.of_eq (by simp))
      (Primrec.const 1) (Primrec.const 0)
  · intro s n
    by_cases h : (evaln s k n).isSome <;> simp [h]
  · intro n hn
    have hmem : (0 : ℕ) ∈ eval k n := by
      rw [hk]; simp [Part.mem_assert_iff, hn]
    obtain ⟨m, hm⟩ := evaln_complete.1 hmem
    refine ⟨m, fun s hs => ?_⟩
    have := evaln_mono hs hm
    rw [Option.mem_def] at this
    simp [this]
  · intro n s hn
    by_cases h : (evaln s k n).isSome
    · exfalso
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
      have := evaln_sound (Option.mem_def.2 hy)
      rw [hk] at this
      simp [Part.mem_assert_iff] at this
      exact hn this.1
    · simp [h]

/-- Limit approximation of every function of the oracle class by primitive recursive functions. -/
lemma approx_of_PRS {c : ℕ → ℕ} (o : ℕ → ℕ → ℕ) (ho : Primrec₂ o)
    (hev : ∀ n, ∃ s0, ∀ s ≥ s0, o s n = c n) {f : ℕ → ℕ} (hf : PRS c f) :
    ∃ F : ℕ → ℕ → ℕ, Primrec₂ F ∧ ∀ x, ∃ s0, ∀ s ≥ s0, F s x = f x := by
  induction hf with
  | zero => exact ⟨fun _ _ => 0, Primrec₂.const 0, fun x => ⟨0, fun _ _ => rfl⟩⟩
  | succ => exact ⟨fun _ x => x + 1, Primrec.succ.comp Primrec.snd, fun x => ⟨0, fun _ _ => rfl⟩⟩
  | left =>
    exact ⟨fun _ x => x.unpair.1, Primrec.fst.comp (Primrec.unpair.comp Primrec.snd),
      fun x => ⟨0, fun _ _ => rfl⟩⟩
  | right =>
    exact ⟨fun _ x => x.unpair.2, Primrec.snd.comp (Primrec.unpair.comp Primrec.snd),
      fun x => ⟨0, fun _ _ => rfl⟩⟩
  | oracle => exact ⟨o, ho, hev⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨F, hF, hFe⟩ := ihf
    obtain ⟨G, hG, hGe⟩ := ihg
    refine ⟨fun s x => Nat.pair (F s x) (G s x), ?_, fun x => ?_⟩
    · exact Primrec₂.natPair.comp hF hG
    · obtain ⟨s1, h1⟩ := hFe x
      obtain ⟨s2, h2⟩ := hGe x
      refine ⟨max s1 s2, fun s hs => ?_⟩
      beta_reduce
      rw [h1 s (le_trans (le_max_left _ _) hs), h2 s (le_trans (le_max_right _ _) hs)]
  | @comp f g _ _ ihf ihg =>
    obtain ⟨F, hF, hFe⟩ := ihf
    obtain ⟨G, hG, hGe⟩ := ihg
    refine ⟨fun s x => F s (G s x), ?_, fun x => ?_⟩
    · exact hF.comp Primrec.fst hG
    · obtain ⟨s1, h1⟩ := hFe (g x)
      obtain ⟨s2, h2⟩ := hGe x
      refine ⟨max s1 s2, fun s hs => ?_⟩
      beta_reduce
      rw [h2 s (le_trans (le_max_right _ _) hs), h1 s (le_trans (le_max_left _ _) hs)]
  | @prec f g _ _ ihf ihg =>
    obtain ⟨F, hF, hFe⟩ := ihf
    obtain ⟨G, hG, hGe⟩ := ihg
    refine ⟨fun s w => Nat.rec (motive := fun _ => ℕ) (F s w.unpair.1)
      (fun y IH => G s (Nat.pair w.unpair.1 (Nat.pair y IH))) w.unpair.2, ?_, fun w => ?_⟩
    · have hw : Primrec fun a : ℕ × ℕ => a.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
      have hz : Primrec fun a : ℕ × ℕ => a.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
      have hg : Primrec fun a : ℕ × ℕ => F a.1 a.2.unpair.1 := hF.comp Primrec.fst hz
      have hh : Primrec₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
          G a.1 (Nat.pair a.2.unpair.1 (Nat.pair p.1 p.2)) := by
        refine hG.comp (Primrec.fst.comp Primrec.fst) ?_
        refine Primrec₂.natPair.comp (hz.comp Primrec.fst) ?_
        exact Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      exact Primrec.nat_rec' hw hg hh
    · show ∃ s0, ∀ s ≥ s0, (Nat.rec (motive := fun _ => ℕ) (F s w.unpair.1)
        (fun y IH => G s (Nat.pair w.unpair.1 (Nat.pair y IH))) w.unpair.2) =
        (Nat.rec (motive := fun _ => ℕ) (f w.unpair.1)
        (fun y IH => g (Nat.pair w.unpair.1 (Nat.pair y IH))) w.unpair.2)
      generalize w.unpair.1 = z
      generalize w.unpair.2 = n
      induction n with
      | zero => exact hFe z
      | succ n ih =>
        obtain ⟨s1, h1⟩ := ih
        obtain ⟨s2, h2⟩ := hGe (Nat.pair z (Nat.pair n
          (Nat.rec (motive := fun _ => ℕ) (f z)
            (fun y IH => g (Nat.pair z (Nat.pair y IH))) n)))
        refine ⟨max s1 s2, fun s hs => ?_⟩
        show G s (Nat.pair z (Nat.pair n (Nat.rec (motive := fun _ => ℕ) (F s z)
          (fun y IH => G s (Nat.pair z (Nat.pair y IH))) n))) = _
        rw [h1 s (le_trans (le_max_left _ _) hs)]
        exact h2 s (le_trans (le_max_right _ _) hs)

lemma re_exists (P : ℕ → ℕ → Prop) (hP : ComputablePred fun q : ℕ × ℕ => P q.1 q.2) :
    REPred fun n => ∃ a, P n a := by
  obtain ⟨inst, h⟩ := hP
  let d : ℕ → ℕ → Bool := fun n a => @decide (P n a) (inst (n, a))
  have h2 : Computable₂ d := h
  have h3 := Partrec.rfind (p := fun n a => Part.some (d n a))
    (Computable₂.partrec₂ h2)
  refine h3.dom_re.of_eq fun n => ?_
  refine Nat.rfind_dom.trans ?_
  have hd : ∀ a, d n a = true ↔ P n a := fun a => @decide_eq_true_iff _ (inst (n, a))
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨a, (hd a).1 (by simpa [Part.mem_some_iff] using ha)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa [Part.mem_some_iff] using (hd a).2 ha, fun _ => trivial⟩

lemma sigma2_of_approx {f : ℕ → ℕ} (F : ℕ → ℕ → ℕ) (hF : Primrec₂ F)
    (hFe : ∀ x, ∃ s0, ∀ s ≥ s0, F s x = f x) :
    ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
        ComputablePred (fun q : ℕ × ℕ × ℕ × ℕ => R q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        ∀ x z, f x = z ↔ ∃ a, ∀ b, R x z a b := by
  refine ⟨fun x z a b => b < a ∨ F b x = z, ?_, ?_⟩
  · refine PrimrecPred.computablePred ?_
    have h1 : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 := 
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have h2 : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 := 
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have h3 : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.1 := Primrec.fst
    have h4 : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
    exact PrimrecPred.or (Primrec.nat_lt.comp h1 h2) (Primrec.eq.comp (hF.comp h1 h3) h4)
  · intro x z
    constructor
    · rintro rfl
      obtain ⟨s0, hs0⟩ := hFe x
      exact ⟨s0, fun b => by
        rcases lt_or_ge b s0 with h | h
        · exact Or.inl h
        · exact Or.inr (hs0 b h)⟩
    · rintro ⟨a, ha⟩
      obtain ⟨s0, hs0⟩ := hFe x
      have := ha (max a s0)
      rcases this with h | h
      · exact absurd h (not_lt.2 (le_max_left _ _))
      · rw [← hs0 _ (le_max_right _ _)]; exact h

lemma part1 (S : ℕ → Prop) (c : ℕ → ℕ) (hS : REPred S)
    (hc : ∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) (f : ℕ → ℕ) (hf : PRS c f) :
    ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
        ComputablePred (fun q : ℕ × ℕ × ℕ × ℕ => R q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        ∀ x z, f x = z ↔ ∃ a, ∀ b, R x z a b := by
  obtain ⟨o, ho, h01, hex, hno⟩ := re_approx S hS
  have hev : ∀ n, ∃ s0, ∀ s ≥ s0, o s n = c n := by
    intro n
    by_cases hn : S n
    · obtain ⟨s0, hs0⟩ := hex n hn
      exact ⟨s0, fun s hs => by rw [hs0 s hs, (hc n).1.2 hn]⟩
    · exact ⟨0, fun s _ => by rw [hno n s hn, (hc n).2.2 hn]⟩
  obtain ⟨F, hF, hFe⟩ := approx_of_PRS o ho hev hf
  exact sigma2_of_approx F hF hFe

/-- The halting set, as a set of naturals via the standard enumeration of codes. -/
def K (n : ℕ) : Prop := (eval (Denumerable.ofNat Code n) 0).Dom

lemma K_re : REPred K :=
  (ComputablePred.halting_problem_re 0).comp (Computable.ofNat Code)

lemma K_not_computable : ¬ ComputablePred K := by
  intro h
  obtain ⟨inst, hc⟩ := h
  have h1 : ComputablePred fun c : Code => K (Encodable.encode c) :=
    ⟨fun c => inst (Encodable.encode c), hc.comp Computable.encode⟩
  refine ComputablePred.halting_problem 0 (h1.of_eq fun c => ?_)
  simp [K]

lemma part2 :
    ∃ (S : ℕ → Prop) (c : ℕ → ℕ), REPred S ∧ (∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) ∧
      ∃ f : ℕ → ℕ, PRS c f ∧
      ¬ ∃ R : ℕ → ℕ → ℕ → Prop,
        ComputablePred (fun q : ℕ × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
        ∀ x z, f x = z ↔ ∃ a, R x z a := by
  classical
  refine ⟨K, fun n => if K n then 1 else 0, K_re, ?_, _, PRS.oracle, ?_⟩
  · intro n
    by_cases h : K n <;> simp [h]
  · rintro ⟨R, hR, hf⟩
    have e1 : ∀ n, K n ↔ ∃ a, R n 1 a := by
      intro n
      rw [← hf n 1]
      by_cases h : K n <;> simp [h]
    have e0 : ∀ n, ¬ K n ↔ ∃ a, R n 0 a := by
      intro n
      rw [← hf n 0]
      by_cases h : K n <;> simp [h]
    obtain ⟨inst, hR'⟩ := hR
    have c0 : ComputablePred fun q : ℕ × ℕ => R q.1 0 q.2 :=
      ⟨fun q => inst (q.1, 0, q.2), hR'.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.const 0) Computable.snd))⟩
    refine K_not_computable (ComputablePred.computable_iff_re_compl_re'.2 ⟨K_re, ?_⟩)
    exact (re_exists _ c0).of_eq fun n => (e0 n).symm

end OMA.P366210

theorem OMA.solution : type_of% @OMA.S_mo_366210.main := by
  exact ⟨fun S c hS hc f hf => OMA.P366210.part1 S c hS hc f hf, OMA.P366210.part2⟩
