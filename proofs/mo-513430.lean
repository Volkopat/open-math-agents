import OMAStatements.S_mo_513430

open CategoryTheory Limits

namespace Aux513430

theorem not_regular_of {D : Type*} [Category D] {A B C P : D} {p : A ⟶ B} {g : C ⟶ B}
    {fst : P ⟶ A} {snd : P ⟶ C} (h : IsPullback fst snd p g) (hp : IsRegularEpi p)
    (hm : Mono snd) (hni : ¬ IsIso snd) : ¬ Regular D := by
  intro hR
  have h1 : IsRegularEpi snd :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback h hp
  exact hni (isIso_of_regularEpi_of_mono snd (IsRegularEpi.getStruct snd))

inductive PA
  | x0 | x1 | y1 | x2
  deriving DecidableEq

def PA.R (a b : PA) : Prop := a = b ∨ (a = .x0 ∧ b = .x1) ∨ (a = .y1 ∧ b = .x2)

instance : Fintype PA :=
  ⟨⟨{PA.x0, PA.x1, PA.y1, PA.x2}, by decide⟩, by intro a; cases a <;> decide⟩

instance (a b : PA) : Decidable (PA.R a b) := by unfold PA.R; infer_instance

instance : PartialOrder PA where
  le := PA.R
  le_refl a := Or.inl rfl
  le_trans := fun a b c => by
    revert a b c
    exact (by decide : ∀ a b c : PA, PA.R a b → PA.R b c → PA.R a c)
  le_antisymm := fun a b => by
    revert a b
    exact (by decide : ∀ a b : PA, PA.R a b → PA.R b a → a = b)

def pf : PA → Fin 3
  | .x0 => 0
  | .x1 => 1
  | .y1 => 1
  | .x2 => 2

theorem pf_mono : Monotone pf := fun a b =>
  (by decide : ∀ a b : PA, PA.R a b → pf a ≤ pf b) a b

def sig : Fin 3 → PA
  | 0 => .x0
  | 1 => .x1
  | 2 => .x2


section PreordPart

def Wobj : Preord.{0} := Preord.of {x : PA × PA // pf x.1 = pf x.2}

def Aobj : Preord.{0} := Preord.of PA
def Bobj : Preord.{0} := Preord.of (Fin 3)
def Cobj : Preord.{0} := Preord.of {b : Fin 3 // b ≠ 1}
def Pobj : Preord.{0} := Preord.of {a : PA // a = PA.x0 ∨ a = PA.x2}

def pP : Aobj ⟶ Bobj := Preord.ofHom ⟨pf, pf_mono⟩

def gP : Cobj ⟶ Bobj := Preord.ofHom ⟨fun c => c.1, fun _ _ h => h⟩

def fstP : Pobj ⟶ Aobj := Preord.ofHom ⟨fun a => a.1, fun _ _ h => h⟩

theorem pf_ne (a : PA) (h : a = PA.x0 ∨ a = PA.x2) : pf a ≠ 1 := by
  rcases h with h | h <;> subst h <;> decide

def sndP : Pobj ⟶ Cobj :=
  Preord.ofHom ⟨fun a => ⟨pf a.1, pf_ne a.1 a.2⟩, fun _ _ h => pf_mono h⟩

theorem sqP : fstP ≫ pP = sndP ≫ gP := by
  ext a
  rfl

def leftP : Wobj ⟶ Aobj := Preord.ofHom ⟨fun x => x.1.1, fun _ _ h => h.1⟩
def rightP : Wobj ⟶ Aobj := Preord.ofHom ⟨fun x => x.1.2, fun _ _ h => h.2⟩

theorem wP : leftP ≫ pP = rightP ≫ pP := by
  ext x
  exact x.2


theorem lift_mem (s : PullbackCone pP gP) (x : s.pt) :
    s.fst x = PA.x0 ∨ s.fst x = PA.x2 := by
  have h3 : pf (s.fst x) = (s.snd x).1 := ConcreteCategory.congr_hom s.condition x
  have h2 := (s.snd x).2
  revert h3 h2
  generalize s.fst x = a
  generalize s.snd x = c
  rcases c with ⟨c, hc⟩
  cases a
  · intro _ _
    exact Or.inl rfl
  · intro h3 h2
    exact absurd h3.symm h2
  · intro h3 h2
    exact absurd h3.symm h2
  · intro _ _
    exact Or.inr rfl

def liftP (s : PullbackCone pP gP) : s.pt ⟶ Pobj :=
  ConcreteCategory.ofHom (C := Preord)
    (⟨fun x => ⟨s.fst x, lift_mem s x⟩, fun _ _ h => (s.fst).hom.monotone h⟩ : s.pt →o Pobj)

theorem snd_eq (s : PullbackCone pP gP) (x : s.pt) : pf (s.fst x) = (s.snd x).1 :=
  ConcreteCategory.congr_hom s.condition x

theorem isLimitP : IsPullback fstP sndP pP gP :=
  IsPullback.of_isLimit (c := PullbackCone.mk fstP sndP sqP)
    (PullbackCone.IsLimit.mk sqP liftP (fun _ => rfl)
      (fun s => by
        ext x
        exact Subtype.ext (snd_eq s x))
      (fun s m h1 _ => by
        ext x
        exact Subtype.ext (ConcreteCategory.congr_hom h1 x)))

instance monoSndP : Mono sndP :=
  ConcreteCategory.mono_of_injective sndP (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h' : pf a = pf b := congrArg Subtype.val h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact absurd h' (by decide))

def pp0 : Pobj := ⟨PA.x0, Or.inl rfl⟩
def pp2 : Pobj := ⟨PA.x2, Or.inr rfl⟩

theorem sndP_not_iso : ¬ IsIso sndP := by
  intro hi
  have key : ∀ a : Pobj, (inv sndP) (sndP a) = a := fun a => by
    have := ConcreteCategory.congr_hom (IsIso.hom_inv_id sndP) a
    exact this
  have hle : sndP pp0 ≤ sndP pp2 := by
    show (0 : Fin 3) ≤ 2
    decide
  have h2 : (inv sndP) (sndP pp0) ≤ (inv sndP) (sndP pp2) := (inv sndP).hom.monotone hle
  rw [key, key] at h2
  have h3 : PA.R PA.x0 PA.x2 := h2
  exact absurd h3 (by decide)

def desc0 (s : Cofork leftP rightP) : Bobj ⟶ s.pt := by
  have hcond : ∀ a a' : PA, pf a = pf a' → s.π a = s.π a' := fun a a' h =>
    ConcreteCategory.congr_hom s.condition (⟨(a, a'), h⟩ : Wobj)
  have hm : ∀ a a' : PA, PA.R a a' → s.π a ≤ s.π a' := fun a a' h => s.π.hom.monotone h
  have e01 : s.π PA.x0 ≤ s.π PA.x1 := hm _ _ (by decide)
  have e12 : s.π PA.x1 ≤ s.π PA.x2 := by
    rw [hcond PA.x1 PA.y1 rfl]
    exact hm _ _ (by decide)
  have e02 : s.π PA.x0 ≤ s.π PA.x2 := le_trans e01 e12
  have hmono : ∀ b b' : Fin 3, b ≤ b' → s.π (sig b) ≤ s.π (sig b') := by
    intro b b' h
    fin_cases b <;> fin_cases b' <;>
      first | exact absurd h (by decide) | exact le_rfl | exact e01 | exact e12 | exact e02
  exact ConcreteCategory.ofHom (C := Preord)
    (⟨fun b => s.π (sig b), fun b b' h => hmono b b' h⟩ : Bobj →o s.pt)


def regP : RegularEpi pP where
  W := Wobj
  left := leftP
  right := rightP
  w := wP
  isColimit := Cofork.IsColimit.mk _ desc0
    (fun s => by
      ext a
      cases a
      · rfl
      · rfl
      · exact ConcreteCategory.congr_hom s.condition (⟨(PA.x1, PA.y1), rfl⟩ : Wobj)
      · rfl)
    (fun s m hm => by
      have key : ∀ b : Fin 3, m b = desc0 s b := by
        intro b
        fin_cases b
        · exact ConcreteCategory.congr_hom hm PA.x0
        · exact ConcreteCategory.congr_hom hm PA.x1
        · exact ConcreteCategory.congr_hom hm PA.x2
      ext b
      exact key b)

theorem notRegularPreord : ¬ Regular Preord.{0} :=
  not_regular_of isLimitP (isRegularEpi_of_regularEpi regP) monoSndP sndP_not_iso

end PreordPart

section PartOrdPart

def WobjQ : PartOrd.{0} := PartOrd.of {x : PA × PA // pf x.1 = pf x.2}

def AobjQ : PartOrd.{0} := PartOrd.of PA
def BobjQ : PartOrd.{0} := PartOrd.of (Fin 3)
def CobjQ : PartOrd.{0} := PartOrd.of {b : Fin 3 // b ≠ 1}
def PobjQ : PartOrd.{0} := PartOrd.of {a : PA // a = PA.x0 ∨ a = PA.x2}

def pPQ : AobjQ ⟶ BobjQ := PartOrd.ofHom ⟨pf, pf_mono⟩

def gPQ : CobjQ ⟶ BobjQ := PartOrd.ofHom ⟨fun c => c.1, fun _ _ h => h⟩

def fstPQ : PobjQ ⟶ AobjQ := PartOrd.ofHom ⟨fun a => a.1, fun _ _ h => h⟩

theorem pf_neQ (a : PA) (h : a = PA.x0 ∨ a = PA.x2) : pf a ≠ 1 := by
  rcases h with h | h <;> subst h <;> decide

def sndPQ : PobjQ ⟶ CobjQ :=
  PartOrd.ofHom ⟨fun a => ⟨pf a.1, pf_neQ a.1 a.2⟩, fun _ _ h => pf_mono h⟩

theorem sqPQ : fstPQ ≫ pPQ = sndPQ ≫ gPQ := by
  ext a
  rfl

def leftPQ : WobjQ ⟶ AobjQ := PartOrd.ofHom ⟨fun x => x.1.1, fun _ _ h => h.1⟩
def rightPQ : WobjQ ⟶ AobjQ := PartOrd.ofHom ⟨fun x => x.1.2, fun _ _ h => h.2⟩

theorem wPQ : leftPQ ≫ pPQ = rightPQ ≫ pPQ := by
  ext x
  exact x.2


theorem lift_memQ (s : PullbackCone pPQ gPQ) (x : s.pt) :
    s.fst x = PA.x0 ∨ s.fst x = PA.x2 := by
  have h3 : pf (s.fst x) = (s.snd x).1 := ConcreteCategory.congr_hom s.condition x
  have h2 := (s.snd x).2
  revert h3 h2
  generalize s.fst x = a
  generalize s.snd x = c
  rcases c with ⟨c, hc⟩
  cases a
  · intro _ _
    exact Or.inl rfl
  · intro h3 h2
    exact absurd h3.symm h2
  · intro h3 h2
    exact absurd h3.symm h2
  · intro _ _
    exact Or.inr rfl

def liftPQ (s : PullbackCone pPQ gPQ) : s.pt ⟶ PobjQ :=
  ConcreteCategory.ofHom (C := PartOrd)
    (⟨fun x => ⟨s.fst x, lift_memQ s x⟩, fun _ _ h => (s.fst).hom.monotone h⟩ : s.pt →o PobjQ)

theorem snd_eqQ (s : PullbackCone pPQ gPQ) (x : s.pt) : pf (s.fst x) = (s.snd x).1 :=
  ConcreteCategory.congr_hom s.condition x

theorem isLimitPQ : IsPullback fstPQ sndPQ pPQ gPQ :=
  IsPullback.of_isLimit (c := PullbackCone.mk fstPQ sndPQ sqPQ)
    (PullbackCone.IsLimit.mk sqPQ liftPQ (fun _ => rfl)
      (fun s => by
        ext x
        exact Subtype.ext (snd_eqQ s x))
      (fun s m h1 _ => by
        ext x
        exact Subtype.ext (ConcreteCategory.congr_hom h1 x)))

instance monoSndPQ : Mono sndPQ :=
  ConcreteCategory.mono_of_injective sndPQ (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h' : pf a = pf b := congrArg Subtype.val h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact absurd h' (by decide))

def pp0Q : PobjQ := ⟨PA.x0, Or.inl rfl⟩
def pp2Q : PobjQ := ⟨PA.x2, Or.inr rfl⟩

theorem sndP_not_isoQ : ¬ IsIso sndPQ := by
  intro hi
  have key : ∀ a : PobjQ, (inv sndPQ) (sndPQ a) = a := fun a => by
    have := ConcreteCategory.congr_hom (IsIso.hom_inv_id sndPQ) a
    exact this
  have hle : sndPQ pp0Q ≤ sndPQ pp2Q := by
    show (0 : Fin 3) ≤ 2
    decide
  have h2 : (inv sndPQ) (sndPQ pp0Q) ≤ (inv sndPQ) (sndPQ pp2Q) := (inv sndPQ).hom.monotone hle
  rw [key, key] at h2
  have h3 : PA.R PA.x0 PA.x2 := h2
  exact absurd h3 (by decide)

def desc0Q (s : Cofork leftPQ rightPQ) : BobjQ ⟶ s.pt := by
  have hcond : ∀ a a' : PA, pf a = pf a' → s.π a = s.π a' := fun a a' h =>
    ConcreteCategory.congr_hom s.condition (⟨(a, a'), h⟩ : WobjQ)
  have hm : ∀ a a' : PA, PA.R a a' → s.π a ≤ s.π a' := fun a a' h => s.π.hom.monotone h
  have e01 : s.π PA.x0 ≤ s.π PA.x1 := hm _ _ (by decide)
  have e12 : s.π PA.x1 ≤ s.π PA.x2 := by
    rw [hcond PA.x1 PA.y1 rfl]
    exact hm _ _ (by decide)
  have e02 : s.π PA.x0 ≤ s.π PA.x2 := le_trans e01 e12
  have hmono : ∀ b b' : Fin 3, b ≤ b' → s.π (sig b) ≤ s.π (sig b') := by
    intro b b' h
    fin_cases b <;> fin_cases b' <;>
      first | exact absurd h (by decide) | exact le_rfl | exact e01 | exact e12 | exact e02
  exact ConcreteCategory.ofHom (C := PartOrd)
    (⟨fun b => s.π (sig b), fun b b' h => hmono b b' h⟩ : BobjQ →o s.pt)


def regPQ : RegularEpi pPQ where
  W := WobjQ
  left := leftPQ
  right := rightPQ
  w := wPQ
  isColimit := Cofork.IsColimit.mk _ desc0Q
    (fun s => by
      ext a
      cases a
      · rfl
      · rfl
      · exact ConcreteCategory.congr_hom s.condition (⟨(PA.x1, PA.y1), rfl⟩ : WobjQ)
      · rfl)
    (fun s m hm => by
      have key : ∀ b : Fin 3, m b = desc0Q s b := by
        intro b
        fin_cases b
        · exact ConcreteCategory.congr_hom hm PA.x0
        · exact ConcreteCategory.congr_hom hm PA.x1
        · exact ConcreteCategory.congr_hom hm PA.x2
      ext b
      exact key b)

theorem notRegularPartOrd : ¬ Regular PartOrd.{0} :=
  not_regular_of isLimitPQ (isRegularEpi_of_regularEpi regPQ) monoSndPQ sndP_not_isoQ

end PartOrdPart


section TopPart

open Topology Topology.WithUpperSet

abbrev TA : TopCat.{0} := TopCat.of (WithUpperSet PA)
abbrev TB : TopCat.{0} := TopCat.of (WithUpperSet (Fin 3))
abbrev TC : TopCat.{0} := TopCat.of (WithUpperSet {b : Fin 3 // b ≠ 1})
abbrev TP : TopCat.{0} :=
  TopCat.of {a : WithUpperSet PA // a = toUpperSet PA.x0 ∨ a = toUpperSet PA.x2}

theorem pf_mono' : Monotone (fun a : WithUpperSet PA => toUpperSet (pf (ofUpperSet a))) :=
  fun _ _ h => pf_mono h

def pT : TA ⟶ TB :=
  TopCat.ofHom ⟨fun a => toUpperSet (pf (ofUpperSet a)),
    IsUpperSet.monotone_iff_continuous.1 pf_mono'⟩

def gT : TC ⟶ TB :=
  TopCat.ofHom ⟨fun c => toUpperSet (ofUpperSet c).1,
    IsUpperSet.monotone_iff_continuous.1 (fun _ _ h => h)⟩

theorem isOpen_01 : IsOpen ({toUpperSet PA.x0, toUpperSet PA.x1} : Set (WithUpperSet PA)) := by
  rw [IsUpperSet.isOpen_iff_isUpperSet]
  intro a b h ha
  have key : ∀ a b : PA, PA.R a b → (a = PA.x0 ∨ a = PA.x1) → (b = PA.x0 ∨ b = PA.x1) := by
    decide
  exact key a b h ha

theorem isOpen_2 : IsOpen ({toUpperSet PA.x2} : Set (WithUpperSet PA)) := by
  rw [IsUpperSet.isOpen_iff_isUpperSet]
  intro a b h ha
  have key : ∀ a b : PA, PA.R a b → a = PA.x2 → b = PA.x2 := by
    decide
  exact key a b h ha

instance discreteTP : DiscreteTopology TP := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨a, ha | ha⟩
  · rw [isOpen_induced_iff]
    refine ⟨{toUpperSet PA.x0, toUpperSet PA.x1}, isOpen_01, ?_⟩
    ext ⟨b, hb⟩
    rcases hb with rfl | rfl <;> simp_all
  · rw [isOpen_induced_iff]
    refine ⟨{toUpperSet PA.x2}, isOpen_2, ?_⟩
    ext ⟨b, hb⟩
    rcases hb with rfl | rfl <;> simp_all


theorem pf_ne' (a : WithUpperSet PA) (h : a = toUpperSet PA.x0 ∨ a = toUpperSet PA.x2) :
    pf (ofUpperSet a) ≠ 1 := by
  rcases h with h | h <;> subst h <;> decide

def fstT : TP ⟶ TA := TopCat.ofHom ⟨fun a => a.1, continuous_subtype_val⟩

def sndT : TP ⟶ TC :=
  TopCat.ofHom ⟨fun a => toUpperSet ⟨pf (ofUpperSet a.1), pf_ne' a.1 a.2⟩, continuous_of_discreteTopology⟩

theorem sqT : fstT ≫ pT = sndT ≫ gT := by
  ext a
  rfl

theorem lift_memT (s : PullbackCone pT gT) (x : s.pt) :
    s.fst x = toUpperSet PA.x0 ∨ s.fst x = toUpperSet PA.x2 := by
  have h3 : pf (ofUpperSet (s.fst x)) = (ofUpperSet (s.snd x)).1 :=
    ConcreteCategory.congr_hom s.condition x
  have h2 := (ofUpperSet (s.snd x)).2
  revert h3 h2
  generalize s.fst x = a
  generalize ofUpperSet (s.snd x) = c
  rcases c with ⟨c, hc⟩
  cases a
  · intro _ _
    exact Or.inl rfl
  · intro h3 h2
    exact absurd h3.symm h2
  · intro h3 h2
    exact absurd h3.symm h2
  · intro _ _
    exact Or.inr rfl

def liftT (s : PullbackCone pT gT) : s.pt ⟶ TP :=
  TopCat.ofHom ⟨fun x => ⟨s.fst x, lift_memT s x⟩,
    Continuous.subtype_mk (s.fst).hom.continuous _⟩

theorem snd_eqT (s : PullbackCone pT gT) (x : s.pt) :
    pf (ofUpperSet (s.fst x)) = (ofUpperSet (s.snd x)).1 :=
  ConcreteCategory.congr_hom s.condition x

theorem isLimitT : IsPullback fstT sndT pT gT :=
  IsPullback.of_isLimit (c := PullbackCone.mk fstT sndT sqT)
    (PullbackCone.IsLimit.mk sqT liftT (fun _ => rfl)
      (fun s => by
        ext x
        exact congrArg toUpperSet (Subtype.ext (snd_eqT s x)))
      (fun s m h1 _ => by
        ext x
        exact ConcreteCategory.congr_hom h1 x))

instance monoSndT : Mono sndT :=
  ConcreteCategory.mono_of_injective sndT (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h' : pf (ofUpperSet a) = pf (ofUpperSet b) :=
      congrArg (fun c : WithUpperSet {b : Fin 3 // b ≠ 1} => (ofUpperSet c).1) h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd h' (by decide))

theorem sndT_not_iso : ¬ IsIso sndT := by
  intro hi
  have hh := ((TopCat.isIso_iff_isHomeomorph sndT).1 hi).isOpenMap
  have h1 : IsOpen ({⟨toUpperSet PA.x0, Or.inl rfl⟩} : Set TP) := isOpen_discrete _
  have h2 := hh _ h1
  rw [Set.image_singleton] at h2
  rw [IsUpperSet.isOpen_iff_isUpperSet] at h2
  have h3 : toUpperSet (⟨0, by decide⟩ : {b : Fin 3 // b ≠ 1}) ≤
      toUpperSet (⟨2, by decide⟩ : {b : Fin 3 // b ≠ 1}) := by
    show (0 : Fin 3) ≤ 2
    decide
  have h4 := h2 h3 (show _ = _ from rfl)
  exact absurd (congrArg (fun c : WithUpperSet {b : Fin 3 // b ≠ 1} => (ofUpperSet c).1) h4)
    (by decide)

theorem pT_quot : IsQuotientMap pT := by
  rw [isQuotientMap_iff]
  refine And.symm ⟨?_, ?_⟩
  · intro b
    refine ⟨toUpperSet (sig (ofUpperSet b)), ?_⟩
    show toUpperSet (pf (sig (ofUpperSet b))) = b
    have : ∀ c : Fin 3, pf (sig c) = c := by decide
    rw [this]
    rfl
  · rw [isCoinducing_iff]
    intro U
    constructor
    · intro hU
      rw [IsUpperSet.isOpen_iff_isUpperSet] at hU ⊢
      have h01 : toUpperSet (0 : Fin 3) ∈ U → toUpperSet (1 : Fin 3) ∈ U := fun h0 =>
        hU (show toUpperSet PA.x0 ≤ toUpperSet PA.x1 from Or.inr (Or.inl ⟨rfl, rfl⟩)) h0
      have h12 : toUpperSet (1 : Fin 3) ∈ U → toUpperSet (2 : Fin 3) ∈ U := fun h1 =>
        hU (show toUpperSet PA.y1 ≤ toUpperSet PA.x2 from Or.inr (Or.inr ⟨rfl, rfl⟩)) h1
      have key : ∀ b b' : Fin 3, b ≤ b' → toUpperSet b ∈ U → toUpperSet b' ∈ U := by
        intro b b' h hb
        fin_cases b <;> fin_cases b' <;> first | exact absurd h (by decide) | exact hb | exact h01 hb | exact h12 hb | exact h12 (h01 hb)
      intro b b' hle hb
      exact key b b' hle hb
    · intro hU
      exact hU.preimage pT.hom.continuous

theorem notRegularTop : ¬ Regular TopCat.{0} := by
  have hq : EffectiveEpi pT := (TopCat.effectiveEpi_iff_isQuotientMap pT).2 pT_quot
  exact not_regular_of isLimitT inferInstance monoSndT sndT_not_iso

end TopPart

end Aux513430

open Aux513430 in
theorem OMA.solution : type_of% @OMA.S_mo_513430.main := by
  exact ⟨notRegularPreord, notRegularPartOrd, notRegularTop⟩
