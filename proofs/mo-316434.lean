import OMAStatements.S_mo_316434

open scoped Pointwise
open OMA.S_mo_316434

universe u

namespace CF316

variable {G : Type*} [Group G]

def cyc (a : G) (m : ℕ) : Set G := (fun j : ℕ => a ^ j) '' Set.Iio m

def PF (H : Set G) (l : List (G × ℕ)) : Prop :=
  (l.map fun p => cyc p.1 p.2).prod = H ∧ (l.map Prod.snd).prod = H.ncard ∧
    ∀ p ∈ l, (cyc p.1 p.2).ncard = p.2

lemma PF_append {H H2 : Set G} {l1 l2 : List (G × ℕ)} (h2 : PF H2 l2)
    (hcov : (l1.map fun p => cyc p.1 p.2).prod * H2 = H)
    (hcard : (l1.map Prod.snd).prod * H2.ncard = H.ncard)
    (hc : ∀ p ∈ l1, (cyc p.1 p.2).ncard = p.2) : PF H (l1 ++ l2) := by
  obtain ⟨h21, h22, h23⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.prod_append, h21, hcov]
  · rw [List.map_append, List.prod_append, h22, hcard]
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hc p h
    · exact h23 p h

lemma cyc_cyclic {a : G} {m : ℕ} (hp : 0 < m) (hi : (cyc a m).ncard = m) :
    ∃ a' ∈ cyc a m, cyc a m = (fun j : ℕ => a' ^ j) '' Set.Iio (cyc a m).ncard := by
  by_cases h1 : m = 1
  · subst h1
    refine ⟨1, ⟨0, by simp, by simp⟩, ?_⟩
    rw [hi]
    ext x
    simp [cyc]
  · refine ⟨a, ⟨1, ?_, by simp⟩, ?_⟩
    · simp only [Set.mem_Iio]; omega
    · rw [hi]
      rfl


lemma ncard_cyc_le (a : G) (m : ℕ) : (cyc a m).ncard ≤ m := by
  unfold cyc
  calc _ ≤ (Set.Iio m).ncard := Set.ncard_image_le (Set.finite_Iio m)
    _ = m := by rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

lemma ncard_coe_subgroup (H : Subgroup G) : (H : Set G).ncard = Nat.card H :=
  rfl

lemma ncard_mul_le' [Finite G] (s t : Set G) : (s * t).ncard ≤ s.ncard * t.ncard := by
  have := Set.natCard_mul_le (s := s) (t := t)
  simpa [Nat.card_coe_set_eq] using this

lemma PF_tr [Finite G] (H H2 : Subgroup G) (hle : H2 ≤ H) (g : G) (hg : g ∈ H) (m : ℕ)
    (hcov : ∀ x ∈ H, ∃ j < m, (g ^ j)⁻¹ * x ∈ H2)
    (hm : m * Nat.card H2 = Nat.card H) {l2 : List (G × ℕ)} (h2 : PF (H2 : Set G) l2) :
    PF (H : Set G) ((g, m) :: l2) := by
  have hprod : cyc g m * (H2 : Set G) = (H : Set G) := by
    ext x
    constructor
    · rintro ⟨a, ⟨j, _, rfl⟩, b, hb, rfl⟩
      exact H.mul_mem (H.pow_mem hg j) (hle hb)
    · intro hx
      obtain ⟨j, hj, hjx⟩ := hcov x hx
      exact ⟨g ^ j, ⟨j, hj, rfl⟩, (g ^ j)⁻¹ * x, hjx, by simp⟩
  have hcard : (cyc g m).ncard = m := by
    have h1 := ncard_cyc_le g m
    have h2' : (H : Set G).ncard ≤ (cyc g m).ncard * (H2 : Set G).ncard := by
      rw [← hprod]; exact ncard_mul_le' _ _
    rw [ncard_coe_subgroup, ncard_coe_subgroup, ← hm] at h2'
    have hpos : 0 < Nat.card H2 := Nat.card_pos
    exact le_antisymm h1 (Nat.le_of_mul_le_mul_right h2' hpos)
  have := PF_append (l1 := [(g, m)]) h2 (by simpa using hprod)
    (by simp [ncard_coe_subgroup, hm]) (by simpa using hcard)
  simpa using this


lemma image_list_prod {Q : Type*} [Group Q] (φ : G →* Q) (L : List (Set G)) :
    φ '' L.prod = (L.map fun S => φ '' S).prod := by
  induction L with
  | nil => simp [← Set.singleton_one]
  | cons a L ih =>
    simp only [List.prod_cons, List.map_cons]
    rw [Set.image_mul, ih]

lemma PF_ext {Q : Type*} [Group Q] [Finite G] [Finite Q] (φ : G →* Q)
    (hφ : Function.Surjective φ) {lq : List (Q × ℕ)} (hq : PF (Set.univ : Set Q) lq)
    {ln : List (G × ℕ)} (hn : PF (φ.ker : Set G) ln) :
    PF (Set.univ : Set G) (lq.map (fun p => (Function.surjInv hφ p.1, p.2)) ++ ln) := by
  have himg : ∀ (a : Q) (m : ℕ), φ '' cyc (Function.surjInv hφ a) m = cyc a m := by
    intro a m
    unfold cyc
    rw [Set.image_image]
    apply Set.image_congr
    intro j _
    simp [map_pow, Function.surjInv_eq hφ]
  have hP : φ '' ((lq.map (fun p => (Function.surjInv hφ p.1, p.2))).map
      (fun p => cyc p.1 p.2)).prod = Set.univ := by
    rw [List.map_map, image_list_prod, List.map_map]
    have : ((fun S : Set G => φ '' S) ∘ (fun p : G × ℕ => cyc p.1 p.2) ∘
        (fun p : Q × ℕ => (Function.surjInv hφ p.1, p.2))) = fun p : Q × ℕ => cyc p.1 p.2 := by
      funext p
      exact himg p.1 p.2
    rw [this]
    exact hq.1
  refine PF_append hn ?_ ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    intro g
    have : φ g ∈ φ '' ((lq.map (fun p => (Function.surjInv hφ p.1, p.2))).map
      (fun p => cyc p.1 p.2)).prod := by rw [hP]; trivial
    obtain ⟨p, hp, hpg⟩ := this
    refine ⟨p, hp, p⁻¹ * g, ?_, by simp⟩
    simp [MonoidHom.mem_ker, hpg]
  · have h1 : Nat.card G = Nat.card Q * Nat.card φ.ker := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker]
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv]
    rw [List.map_map]
    have : (Prod.snd ∘ fun p : Q × ℕ => (Function.surjInv hφ p.1, p.2)) = Prod.snd := by
      funext p; rfl
    rw [this, hq.2.1, Set.ncard_univ, Set.ncard_univ, ncard_coe_subgroup, h1]
  · rintro p hp
    obtain ⟨⟨a, m⟩, hpq, rfl⟩ := List.mem_map.mp hp
    have h1 := ncard_cyc_le (Function.surjInv hφ a) m
    have h2 : m = (cyc a m).ncard := (hq.2.2 _ hpq).symm
    have h3 : (cyc a m).ncard ≤ (cyc (Function.surjInv hφ a) m).ncard := by
      rw [← himg a m]
      exact Set.ncard_image_le (Set.toFinite _)
    show (cyc (Function.surjInv hφ a) m).ncard = m
    exact le_antisymm h1 (le_trans h2.le h3)


lemma image_cyc {G' : Type*} [Group G'] (ι : G' →* G) (a : G') (m : ℕ) :
    ι '' cyc a m = cyc (ι a) m := by
  unfold cyc
  rw [Set.image_image]
  apply Set.image_congr
  intro j _
  simp [map_pow]

lemma PF_map {G' : Type*} [Group G'] (ι : G' →* G) (hι : Function.Injective ι)
    {l : List (G' × ℕ)} (h : PF (Set.univ : Set G') l) :
    PF (ι.range : Set G) (l.map fun p => (ι p.1, p.2)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : ι '' (l.map fun p => cyc p.1 p.2).prod = _ := image_list_prod ι _
    rw [h1, Set.image_univ] at this
    rw [MonoidHom.coe_range, this, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact (image_cyc ι p.1 p.2).symm
  · have : (ι.range : Set G).ncard = (Set.univ : Set G').ncard := by
      rw [MonoidHom.coe_range, ← Set.image_univ]
      exact Set.ncard_image_of_injective _ hι
    rw [this, ← h2, List.map_map]
    rfl
  · intro p hp
    obtain ⟨⟨a, m⟩, hpq, rfl⟩ := List.mem_map.mp hp
    show (cyc (ι a) m).ncard = m
    rw [← image_cyc, Set.ncard_image_of_injective _ hι]
    exact h3 _ hpq


lemma PF_zpowers [Finite G] (g : G) : PF ((Subgroup.zpowers g : Subgroup G) : Set G) [(g, orderOf g)] := by
  classical
  have hcyc : cyc g (orderOf g) = (Subgroup.zpowers g : Set G) := by
    ext y
    have := mem_zpowers_iff_mem_range_orderOf (x := g) (y := y)
    simp only [SetLike.mem_coe, this]
    simp [cyc]
  have hn : (Subgroup.zpowers g : Set G).ncard = orderOf g := by
    rw [ncard_coe_subgroup, Nat.card_zpowers]
  refine ⟨?_, ?_, ?_⟩
  · simp [hcyc]
  · simp [hn]
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [hcyc, hn]

lemma PF_comm : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
    (∀ a b : G, a * b = b * a) → ∃ l : List (G × ℕ), PF (Set.univ : Set G) l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn hcomm
    by_cases h : ∀ g : G, g = 1
    · have : Subsingleton G := ⟨fun a b => (h a).trans (h b).symm⟩
      refine ⟨[], ?_, ?_, ?_⟩
      · simp only [List.map_nil, List.prod_nil]
        ext x; simp [Set.mem_one, h x]
      · simp only [List.map_nil, List.prod_nil, Set.ncard_univ]
        exact (Nat.card_unique).symm
      · simp
    · push Not at h
      obtain ⟨g, hg⟩ := h
      set C : Subgroup G := Subgroup.zpowers g with hC
      have : C.Normal := ⟨fun x hx y => by rw [hcomm y x, mul_inv_cancel_right]; exact hx⟩
      have hcomm' : ∀ a b : G ⧸ C, a * b = b * a := by
        intro a b
        induction a using QuotientGroup.induction_on with
        | H a =>
          induction b using QuotientGroup.induction_on with
          | H b =>
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm a b]
      have hlt : Nat.card (G ⧸ C) < n := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup C
        have h2 : 1 < Nat.card C := by
          have : orderOf g ≠ 1 := by simpa using hg
          rw [hC, Nat.card_zpowers]
          have := orderOf_pos g
          omega
        have h3 : 0 < Nat.card (G ⧸ C) := Nat.card_pos
        rw [← hn, h1]
        nlinarith
      obtain ⟨lq, hlq⟩ := ih _ hlt (G ⧸ C) rfl hcomm'
      have hker : (QuotientGroup.mk' C).ker = C := QuotientGroup.ker_mk' C
      have hn2 : PF (((QuotientGroup.mk' C).ker : Subgroup G) : Set G) [(g, orderOf g)] := by
        rw [hker]; exact PF_zpowers g
      exact ⟨_, PF_ext (QuotientGroup.mk' C) (QuotientGroup.mk'_surjective C) hlq hn2⟩


section LinAlg

variable (K : Type*) [Field K]

lemma singer [Finite K] (V : Type u) [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V] :
    ∃ (g : V ≃ₗ[K] V) (v0 : V), v0 ≠ 0 ∧
      ∀ w : V, w ≠ 0 → ∃ j < Nat.card V - 1, (g ^ j) v0 = w := by
  classical
  have hfin : Module.Finite K V := Module.Finite.of_finite
  have hnpos : 0 < Module.finrank K V := Module.finrank_pos
  have : NeZero (Module.finrank K V) := ⟨hnpos.ne'⟩
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  let L := FiniteField.Extension K (ringChar K) (Module.finrank K V)
  let e : L ≃ₗ[K] V := LinearEquiv.ofFinrankEq L V (by
    rw [FiniteField.finrank_extension])
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Lˣ)
  let M : L ≃ₗ[K] L := Units.mulLeftLinearEquiv K L ω
  let g : V ≃ₗ[K] V := e.symm.trans (M.trans e)
  have hg : ∀ x : L, g (e x) = e ((ω : L) * x) := by
    intro x; simp [g, M]
  have hgpow : ∀ (j : ℕ) (x : L), (g ^ j) (e x) = e ((ω : L) ^ j * x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ, LinearEquiv.mul_apply, hg, ih, pow_succ, mul_assoc]
  have hcard : Nat.card Lˣ = Nat.card V - 1 := by
    rw [Nat.card_units, Nat.card_congr e.toEquiv]
  refine ⟨g, e 1, ?_, ?_⟩
  · intro h
    have : (1 : L) = 0 := e.injective (by rw [h, map_zero])
    exact one_ne_zero this
  · intro w hw
    have hx : e.symm w ≠ 0 := by
      intro h; apply hw; simpa using congrArg e h
    obtain ⟨j, hj, hjx⟩ := (mem_zpowers_iff_mem_range_orderOf (x := ω)
      (y := Units.mk0 (e.symm w) hx)).mp (hω _) |> Finset.mem_image.mp |>.imp fun j hj => hj
    refine ⟨j, ?_, ?_⟩
    · have h1 := Finset.mem_range.mp hj
      have h2 : orderOf ω ≤ Nat.card Lˣ := orderOf_le_card
      omega
    · rw [hgpow, mul_one, ← Units.val_pow_eq_pow_val, hjx]
      simp

lemma exists_lift (V : Type u) [AddCommGroup V] [Module K V] [Finite V] (p : Submodule K V)
    (ψ : (V ⧸ p) ≃ₗ[K] (V ⧸ p)) :
    ∃ g : V ≃ₗ[K] V, (∀ u ∈ p, g u = u) ∧
      ∀ x, (Submodule.Quotient.mk (g x) : V ⧸ p) = ψ (Submodule.Quotient.mk x) := by
  have : Module.Finite K V := Module.Finite.of_finite
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl p
  set e := p.quotientEquivOfIsCompl W hW with he
  let f : V →ₗ[K] V := p.projection W hW +
    W.subtype ∘ₗ ((e : (V ⧸ p) →ₗ[K] W) ∘ₗ ((ψ : (V ⧸ p) →ₗ[K] (V ⧸ p)) ∘ₗ p.mkQ))
  have hf : ∀ x, f x = p.projection W hW x + ((e (ψ (Submodule.Quotient.mk x)) : W) : V) := by
    intro x; rfl
  have hmk : ∀ x, (Submodule.Quotient.mk (f x) : V ⧸ p) = ψ (Submodule.Quotient.mk x) := by
    intro x
    rw [hf, Submodule.Quotient.mk_add]
    have h1 : (Submodule.Quotient.mk (p.projection W hW x) : V ⧸ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero p).mpr (Submodule.projection_apply_mem hW x)
    rw [h1, zero_add]
    exact Submodule.mk_quotientEquivOfIsCompl_apply hW _
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : (Submodule.Quotient.mk (f x) : V ⧸ p) = 0 := by rw [hx]; rfl
    rw [hmk] at h0
    have h1 : (Submodule.Quotient.mk x : V ⧸ p) = 0 := by
      simpa using h0
    have h2 : x ∈ p := (Submodule.Quotient.mk_eq_zero p).mp h1
    rw [hf, Submodule.projection_apply_of_mem_left hW h2, h1] at hx
    simpa using hx
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, ?_, ?_⟩
  · intro u h2
    have h1 : (Submodule.Quotient.mk u : V ⧸ p) = 0 := (Submodule.Quotient.mk_eq_zero p).mpr h2
    show f u = u
    rw [hf, Submodule.projection_apply_of_mem_left hW h2, h1]
    simp
  · intro x
    exact hmk x

end LinAlg


lemma PF_subsingleton (H : Type*) [Group H] [Subsingleton H] : PF (Set.univ : Set H) [] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_nil, List.prod_nil]
    ext x; simp [Set.mem_one, Subsingleton.elim x 1]
  · simp only [List.map_nil, List.prod_nil, Set.ncard_univ]
    exact (Nat.card_unique).symm
  · simp

section Stab

variable {K : Type*} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

lemma map_span_eq (g : V ≃ₗ[K] V) (v0 : V) (hg : g v0 = v0) :
    (Submodule.span K {v0}).map (g : V →ₗ[K] V) = Submodule.span K {v0} := by
  rw [Submodule.map_span, Set.image_singleton]
  simp [hg]

lemma mem_stab_iff (g : V ≃ₗ[K] V) (v0 : V) :
    g ∈ MulAction.stabilizer (V ≃ₗ[K] V) v0 ↔ g v0 = v0 := by
  rw [MulAction.mem_stabilizer_iff]; rfl

noncomputable def stabHom (v0 : V) :
    MulAction.stabilizer (V ≃ₗ[K] V) v0 →*
      ((V ⧸ Submodule.span K {v0}) ≃ₗ[K] (V ⧸ Submodule.span K {v0})) where
  toFun g := Submodule.Quotient.equiv _ _ g.1 (map_span_eq g.1 v0 ((mem_stab_iff g.1 v0).mp g.2))
  map_one' := by
    ext x
    induction x using Submodule.Quotient.induction_on
    simp
  map_mul' a b := by
    ext x
    induction x using Submodule.Quotient.induction_on
    simp

lemma stabHom_mk (v0 : V) (g : MulAction.stabilizer (V ≃ₗ[K] V) v0) (x : V) :
    stabHom v0 g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g.1 x) := rfl

lemma stabHom_surj [Finite V] (v0 : V) : Function.Surjective (stabHom (K := K) v0) := by
  intro ψ
  obtain ⟨g, hg1, hg2⟩ := exists_lift K V (Submodule.span K {v0}) ψ
  have hv : g v0 = v0 := hg1 v0 (Submodule.mem_span_singleton_self v0)
  refine ⟨⟨g, (mem_stab_iff g v0).mpr hv⟩, ?_⟩
  ext x
  induction x using Submodule.Quotient.induction_on
  rw [stabHom_mk]
  exact hg2 _

lemma ker_comm (v0 : V) (a b : (stabHom (K := K) (V := V) v0).ker) : a * b = b * a := by
  have key : ∀ s : (stabHom (K := K) (V := V) v0).ker, ∀ x, s.1.1 x - x ∈ Submodule.span K {v0} := by
    intro s x
    have h := (MonoidHom.mem_ker.mp s.2)
    have h2 := congrArg (fun f => f (Submodule.Quotient.mk x)) h
    simp only [stabHom_mk, LinearEquiv.coe_one, id_eq] at h2
    exact (Submodule.Quotient.eq _).mp h2
  have fix : ∀ s : MulAction.stabilizer (V ≃ₗ[K] V) v0, ∀ u ∈ Submodule.span K {v0}, s.1 u = u := by
    intro s u hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, (mem_stab_iff s.1 v0).mp s.2]
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  show a.1.1 (b.1.1 x) = b.1.1 (a.1.1 x)
  have e1 : b.1.1 x = x + (b.1.1 x - x) := by abel
  have e2 : a.1.1 x = x + (a.1.1 x - x) := by abel
  rw [e1, map_add, fix a.1 _ (key b x), e2, map_add, fix b.1 _ (key a x)]
  abel

end Stab


lemma finite_linEquiv (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [Finite V] :
    Finite (V ≃ₗ[K] V) :=
  Finite.of_injective (fun f : V ≃ₗ[K] V => (f : V → V)) DFunLike.coe_injective

theorem gl_PF (K : Type*) [Field K] [Finite K] :
    ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V] [Finite V],
      Module.finrank K V = n →
        ∃ l : List ((V ≃ₗ[K] V) × ℕ), PF (Set.univ : Set (V ≃ₗ[K] V)) l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn
  have hfinG : Finite (V ≃ₗ[K] V) := finite_linEquiv K V
  by_cases hV : Subsingleton V
  · have : Subsingleton (V ≃ₗ[K] V) := ⟨fun a b => LinearEquiv.ext fun x => Subsingleton.elim _ _⟩
    exact ⟨[], PF_subsingleton _⟩
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    obtain ⟨g, v0, hv0, hcov⟩ := singer K V
    have hfinV : Module.Finite K V := Module.Finite.of_finite
    have hdim : Module.finrank K (V ⧸ Submodule.span K {v0}) < n := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {v0})
      have h2 : Module.finrank K (Submodule.span K {v0}) = 1 := finrank_span_singleton hv0
      omega
    have hfinQ : Finite (V ⧸ Submodule.span K {v0}) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hfinGQ : Finite ((V ⧸ Submodule.span K {v0}) ≃ₗ[K] (V ⧸ Submodule.span K {v0})) :=
      finite_linEquiv K _
    obtain ⟨lq, hlq⟩ := ih _ hdim (V ⧸ Submodule.span K {v0}) rfl
    obtain ⟨ln0, hln0⟩ := PF_comm _ ((stabHom (K := K) v0).ker) rfl (ker_comm v0)
    have hln := PF_map ((stabHom (K := K) v0).ker.subtype) (Subgroup.subtype_injective _) hln0
    rw [Subgroup.range_subtype] at hln
    have hS := PF_ext (stabHom (K := K) v0) (stabHom_surj v0) hlq hln
    have hS' := PF_map (MulAction.stabilizer (V ≃ₗ[K] V) v0).subtype
      (Subgroup.subtype_injective _) hS
    rw [Subgroup.range_subtype] at hS'
    have horb : MulAction.orbit (V ≃ₗ[K] V) v0 = ({0}ᶜ : Set V) := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩ h
        apply hv0
        have : x • v0 = 0 := h
        have h2 := congrArg (fun y => x⁻¹ • y) this
        simpa using h2
      · intro hw
        obtain ⟨j, _, hj⟩ := hcov w hw
        exact ⟨g ^ j, hj⟩
    have hm : (Nat.card V - 1) * Nat.card (MulAction.stabilizer (V ≃ₗ[K] V) v0) =
        Nat.card (⊤ : Subgroup (V ≃ₗ[K] V)) := by
      rw [Subgroup.card_top, ← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
        (V ≃ₗ[K] V) v0), Nat.card_prod]
      congr 1
      have : Nat.card (MulAction.orbit (V ≃ₗ[K] V) v0) = (MulAction.orbit (V ≃ₗ[K] V) v0).ncard :=
        rfl
      rw [this, horb, Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
        Set.ncard_univ]
    have hcover : ∀ x ∈ (⊤ : Subgroup (V ≃ₗ[K] V)), ∃ j < Nat.card V - 1,
        (g ^ j)⁻¹ * x ∈ MulAction.stabilizer (V ≃ₗ[K] V) v0 := by
      intro x _
      have hx : x v0 ≠ 0 := by
        intro h
        apply hv0
        simpa using congrArg x.symm h
      obtain ⟨j, hj, hjx⟩ := hcov _ hx
      refine ⟨j, hj, ?_⟩
      rw [mem_stab_iff]
      show (g ^ j)⁻¹ (x v0) = v0
      rw [← hjx]
      exact LinearEquiv.symm_apply_apply (g ^ j) v0
    have hT := PF_tr ⊤ (MulAction.stabilizer (V ≃ₗ[K] V) v0) le_top g trivial
      (Nat.card V - 1) hcover hm hS'
    rw [Subgroup.coe_top] at hT
    exact ⟨_, hT⟩

lemma PF_to_cyclic [Finite G] {l : List (G × ℕ)} (h : PF (Set.univ : Set G) l) :
    ∃ (k : ℕ) (A : Fin k → Set G), IsCyclicFactorization A := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpos : ∀ p ∈ l, 0 < p.2 := by
    intro p hp
    have hd : p.2 ∣ (l.map Prod.snd).prod := List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hN : 0 < (Set.univ : Set G).ncard := by
      rw [Set.ncard_univ]; exact Nat.card_pos
    rw [h2] at hd
    exact Nat.pos_of_dvd_of_pos hd hN
  refine ⟨l.length, fun i => cyc (l.get i).1 (l.get i).2, ?_, ?_, ?_⟩
  · have : (List.ofFn fun i : Fin l.length => cyc (l.get i).1 (l.get i).2)
        = l.map fun p => cyc p.1 p.2 := by
      apply List.ext_getElem <;> simp
    rw [this, h1]
  · have : ∏ i : Fin l.length, (cyc (l.get i).1 (l.get i).2).ncard = (l.map Prod.snd).prod := by
      rw [← List.prod_ofFn]
      have : (List.ofFn fun i : Fin l.length => (cyc (l.get i).1 (l.get i).2).ncard)
          = l.map Prod.snd := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_map]
          exact h3 _ (List.getElem_mem _)
      rw [this]
    rw [this, h2, Set.ncard_univ]
  · intro i
    exact cyc_cyclic (hpos _ (List.get_mem l i)) (h3 _ (List.get_mem l i))

end CF316

theorem OMA.solution : type_of% @OMA.S_mo_316434.main := by
  intro K _ _ n
  obtain ⟨l, hl⟩ := CF316.gl_PF K (Module.finrank K (Fin n → K)) (Fin n → K) rfl
  let e : ((Fin n → K) ≃ₗ[K] (Fin n → K)) ≃* Matrix.GeneralLinearGroup (Fin n) K :=
    ((Matrix.GeneralLinearGroup.toLin).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))).symm
  have hfin : Finite (Matrix.GeneralLinearGroup (Fin n) K) :=
    have := CF316.finite_linEquiv K (Fin n → K)
    Finite.of_equiv _ e.toEquiv
  have h := CF316.PF_map e.toMonoidHom e.injective hl
  have hr : ((e.toMonoidHom.range : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
      Set (Matrix.GeneralLinearGroup (Fin n) K)) = Set.univ := by
    rw [MonoidHom.coe_range]
    exact Set.range_eq_univ.mpr e.surjective
  rw [hr] at h
  exact CF316.PF_to_cyclic h
