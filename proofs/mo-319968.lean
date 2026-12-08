import OMAStatements.S_mo_319968

open OMA.S_mo_319968

/-- Application of the program with number `e` to the input `c`. -/
def ap319968 (e c : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) c

theorem ap319968_partrec : Partrec₂ ap319968 :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp Computable.fst) Computable.snd

/-- Realizability of a value of a System T type by a program number. -/
def Rz319968 : (σ : Ty) → σ.denote → ℕ → Prop
  | .nat, x, e => e = (x : ℕ)
  | .bool, x, e => e = if (show Bool from x) = true then 1 else 0
  | .arr a b, f, e => ∀ (x : a.denote) (c : ℕ), Rz319968 a x c →
      ∃ r, r ∈ ap319968 e c ∧ Rz319968 b (f x) r

theorem mk1_319968 {g : ℕ → ℕ →. ℕ} (hg : Partrec fun x : ℕ => g x.unpair.1 x.unpair.2) :
    ∃ e, ∀ a, ∃ e', e' ∈ ap319968 e a ∧ ∀ b, ap319968 e' b = g a b := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  obtain ⟨f, hf, hf'⟩ := Nat.Partrec.Code.smn
  have h1 : Computable fun a => Encodable.encode (f c a) :=
    Computable.encode.comp (hf.comp (Computable.const c) Computable.id)
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 h1.partrec)
  refine ⟨Encodable.encode d, fun a => ⟨Encodable.encode (f c a), ?_, fun b => ?_⟩⟩
  · have := congrFun hd a
    simp only [ap319968, Denumerable.ofNat_encode, this]
    exact Part.mem_some _
  · simp only [ap319968, Denumerable.ofNat_encode, hf', hc, Nat.unpair_pair]

theorem mk2_319968 {g : ℕ → ℕ → ℕ →. ℕ}
    (hg : Partrec fun x : ℕ => g x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2) :
    ∃ e, ∀ a, ∃ e1, e1 ∈ ap319968 e a ∧ ∀ b, ∃ e2, e2 ∈ ap319968 e1 b ∧
      ∀ c, ap319968 e2 c = g a b c := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  obtain ⟨f, hf, hf'⟩ := Nat.Partrec.Code.smn
  have h1 : Partrec fun x : ℕ =>
      (Part.some (Encodable.encode (f c (Nat.pair x.unpair.1 x.unpair.2))) : Part ℕ) :=
    (Computable.encode.comp (hf.comp (Computable.const c) Computable.id)).partrec.of_eq
      (fun x => by simp [Nat.pair_unpair])
  obtain ⟨e, he⟩ := mk1_319968
    (g := fun a b => Part.some (Encodable.encode (f c (Nat.pair a b)))) h1
  refine ⟨e, fun a => ?_⟩
  obtain ⟨e1, h1', h2'⟩ := he a
  refine ⟨e1, h1', fun b => ⟨Encodable.encode (f c (Nat.pair a b)), ?_, fun cc => ?_⟩⟩
  · rw [h2' b]
    exact Part.mem_some _
  · simp only [ap319968, Denumerable.ofNat_encode, hf', hc, Nat.unpair_pair]

/-- The primitive recursion operator on realizers. -/
def recG319968 (a b n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some a)
    (fun k IH => IH.bind fun r => (ap319968 b k).bind fun u => ap319968 u r) n

theorem recG319968_partrec :
    Partrec fun x : ℕ => recG319968 x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 := by
  have hu : Computable fun x : ℕ => x.unpair.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  have hu0 : Computable fun x : ℕ => x.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  exact Partrec.nat_rec (f := fun x : ℕ => x.unpair.2)
    (g := fun x : ℕ => Part.some x.unpair.1.unpair.1)
    (h := fun x (p : ℕ × ℕ) => (ap319968 x.unpair.1.unpair.2 p.1).bind fun u => ap319968 u p.2)
    (Computable.snd.comp Computable.unpair) hu0.partrec
    (Partrec.bind
      (ap319968_partrec.comp (hu.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (ap319968_partrec.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂)

theorem recG319968_spec {σ : Ty} (z : σ.denote) (s : (Ty.arr .nat (.arr σ σ)).denote)
    (a b : ℕ) (hz : Rz319968 σ z a) (hs : Rz319968 (.arr .nat (.arr σ σ)) s b) :
    ∀ n : ℕ, ∃ r, r ∈ recG319968 a b n ∧
      Rz319968 σ (Nat.rec (motive := fun _ => σ.denote) z (fun k r => s k r) n) r := by
  intro n
  induction n with
  | zero => exact ⟨a, Part.mem_some _, hz⟩
  | succ n ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := hs n n rfl
    obtain ⟨r2, hr2, hr2'⟩ := hu' _ r hr'
    refine ⟨r2, ?_, hr2'⟩
    show r2 ∈ (recG319968 a b n).bind fun r => (ap319968 b n).bind fun u => ap319968 u r
    simp only [Part.mem_bind_iff]
    exact ⟨r, hr, u, hu, hr2⟩

theorem cu1_319968 : Computable fun x : ℕ => x.unpair.1 :=
  Computable.fst.comp Computable.unpair

theorem cu2_319968 : Computable fun x : ℕ => x.unpair.2 :=
  Computable.snd.comp Computable.unpair

theorem S_partrec_319968 :
    Partrec fun x : ℕ => (ap319968 x.unpair.1.unpair.1 x.unpair.2).bind fun u =>
      (ap319968 x.unpair.1.unpair.2 x.unpair.2).bind fun v => ap319968 u v := by
  have p11 : Computable fun x : ℕ => x.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp cu1_319968)
  have p12 : Computable fun x : ℕ => x.unpair.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp cu1_319968)
  have hf : Partrec fun x : ℕ => ap319968 x.unpair.1.unpair.1 x.unpair.2 :=
    ap319968_partrec.comp p11 cu2_319968
  have hg : Partrec₂ fun (x : ℕ) (u : ℕ) =>
      (ap319968 x.unpair.1.unpair.2 x.unpair.2).bind fun v => ap319968 u v := by
    have hf2 : Partrec fun q : ℕ × ℕ => ap319968 q.1.unpair.1.unpair.2 q.1.unpair.2 :=
      ap319968_partrec.comp (p12.comp Computable.fst) (cu2_319968.comp Computable.fst)
    have hg2 : Partrec₂ fun (q : ℕ × ℕ) (v : ℕ) => ap319968 q.2 v :=
      ap319968_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd
    exact Partrec.bind hf2 hg2
  exact Partrec.bind hf hg

theorem rz_zero_319968 : Rz319968 .nat Tm.zero.denote 0 := rfl

theorem rz_tt_319968 : Rz319968 .bool Tm.tt.denote 1 := rfl

theorem rz_ff_319968 : Rz319968 .bool Tm.ff.denote 0 := rfl

theorem rz_K_319968 {a b : Ty} : ∃ e, Rz319968 (.arr a (.arr b a)) Tm.K.denote e := by
  obtain ⟨e, he⟩ := mk1_319968 (g := fun a _ => Part.some a)
    (Computable.fst.comp Computable.unpair).partrec
  refine ⟨e, fun x c hx => ?_⟩
  obtain ⟨e', he', hb⟩ := he c
  refine ⟨e', he', fun y d _ => ⟨c, ?_, hx⟩⟩
  rw [hb d]
  exact Part.mem_some _

theorem rz_S_319968 {a b c : Ty} :
    ∃ e, Rz319968 (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) Tm.S.denote e := by
  obtain ⟨e, he⟩ := mk2_319968
    (g := fun f g x => (ap319968 f x).bind fun u => (ap319968 g x).bind fun v => ap319968 u v)
    S_partrec_319968
  refine ⟨e, fun F fc hF => ?_⟩
  obtain ⟨e1, h1, h2⟩ := he fc
  refine ⟨e1, h1, fun G gc hG => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 gc
  refine ⟨e2, h3, fun x xc hx => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hF x xc hx
  obtain ⟨v, hv, hv'⟩ := hG x xc hx
  obtain ⟨r, hr, hr'⟩ := hu' (G x) v hv'
  refine ⟨r, ?_, hr'⟩
  rw [h4 xc]
  simp only [Part.mem_bind_iff]
  exact ⟨u, hu, v, hv, hr⟩

theorem rz_succ_319968 : ∃ e, Rz319968 (.arr .nat .nat) Tm.succ.denote e := by
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.1
    (Partrec.nat_iff.1 (Computable.succ.partrec))
  refine ⟨Encodable.encode d, fun x c hx => ⟨c + 1, ?_, ?_⟩⟩
  · simp only [ap319968, Denumerable.ofNat_encode, hd]
    exact Part.mem_some _
  · have hx' : c = (x : ℕ) := hx
    show c + 1 = (show ℕ from x) + 1
    rw [hx']

theorem rz_cond_319968 {a : Ty} :
    ∃ e, Rz319968 (.arr .bool (.arr a (.arr a a))) Tm.cond.denote e := by
  have hp : Primrec fun x : ℕ =>
      if x.unpair.1.unpair.1 = 0 then x.unpair.2 else x.unpair.1.unpair.2 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0))
      (Primrec.snd.comp Primrec.unpair)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  obtain ⟨e, he⟩ := mk2_319968
    (g := fun a b c => Part.some (if a = 0 then c else b)) hp.to_comp.partrec
  refine ⟨e, fun B bc hB => ?_⟩
  change Bool at B
  obtain ⟨e1, h1, h2⟩ := he bc
  refine ⟨e1, h1, fun X xc hX => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 xc
  refine ⟨e2, h3, fun Y yc hY => ⟨if bc = 0 then yc else xc, ?_, ?_⟩⟩
  · rw [h4 yc]
    exact Part.mem_some _
  · have hB' : bc = if B = true then 1 else 0 := hB
    cases B
    · have hbc : bc = 0 := by simpa using hB'
      rw [hbc, if_pos rfl]
      exact hY
    · have hbc : bc = 1 := by simpa using hB'
      rw [hbc, if_neg (by decide)]
      exact hX

theorem rz_prec_319968 {a : Ty} :
    ∃ e, Rz319968 (.arr a (.arr (.arr .nat (.arr a a)) (.arr .nat a))) Tm.prec.denote e := by
  obtain ⟨e, he⟩ := mk2_319968 (g := recG319968) recG319968_partrec
  refine ⟨e, fun z zc hz => ?_⟩
  obtain ⟨e1, h1, h2⟩ := he zc
  refine ⟨e1, h1, fun s sc hs => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 sc
  refine ⟨e2, h3, fun n nc hn => ?_⟩
  have hn' : nc = n := hn
  subst hn'
  rw [h4 nc]
  exact recG319968_spec z s zc sc hz hs nc

theorem fund_319968 : ∀ {σ : Ty} (t : Tm σ), ∃ e, Rz319968 σ t.denote e := by
  intro σ t
  induction t with
  | K => exact rz_K_319968
  | S => exact rz_S_319968
  | zero => exact ⟨0, rz_zero_319968⟩
  | succ => exact rz_succ_319968
  | tt => exact ⟨1, rz_tt_319968⟩
  | ff => exact ⟨0, rz_ff_319968⟩
  | cond => exact rz_cond_319968
  | prec => exact rz_prec_319968
  | app f a ihf iha =>
    obtain ⟨ef, hf⟩ := ihf
    obtain ⟨ea, ha⟩ := iha
    obtain ⟨r, _, hr⟩ := hf _ ea ha
    exact ⟨r, hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_319968.main := by
  intro t
  obtain ⟨e, he⟩ := fund_319968 t
  let T : ℕ → Bool := @Tm.denote (.arr .nat .bool) t
  have key : ∀ n, (if T n = true then 1 else 0) ∈ ap319968 e n := by
    intro n
    obtain ⟨r, hr, hr'⟩ := he n n rfl
    have : r = if T n = true then 1 else 0 := hr'
    rw [← this]
    exact hr
  have hF : Computable fun n => if T n = true then 1 else 0 :=
    Partrec.of_eq_tot (ap319968_partrec.comp (Computable.const e) Computable.id) key
  have hT : Computable fun n => decide ((if T n = true then 1 else 0) = 1) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide).to_comp.comp hF
  have hTT : (fun n => decide ((if T n = true then 1 else 0) = 1)) = T := by
    funext n
    by_cases h : T n = true <;> simp [h]
  rw [hTT] at hT
  exact ComputablePred.computable_iff.2 ⟨T, hT, rfl⟩
