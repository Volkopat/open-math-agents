import OMAStatements.S_mo_51393

open OMA.S_mo_51393

def unitWordToZ : Word Unit →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

def zToUnitWord : Multiplicative ℤ →* Word Unit :=
  zpowersHom (Word Unit) (FreeGroup.of ())

lemma zToUnitWord_unitWordToZ (w : Word Unit) :
    zToUnitWord (unitWordToZ w) = w := by
  have h : zToUnitWord.comp unitWordToZ = MonoidHom.id (Word Unit) := by
    apply FreeGroup.ext_hom
    intro i
    cases i
    simp [zToUnitWord, unitWordToZ]
  simpa using congrArg (fun k : Word Unit →* Word Unit => k w) h

lemma unitWordToZ_injective : Function.Injective unitWordToZ := by
  intro x y h
  have h' := congrArg zToUnitWord h
  simpa only [zToUnitWord_unitWordToZ] using h'

lemma unit_left_aux (w : Word (Bool × Unit))
    (h₁ : sub FreeGroup.of (fun _ => 1) w = FreeGroup.of ())
    (h₂ : sub (fun _ => 1) FreeGroup.of w = FreeGroup.of ()) :
    sub (fun _ => (FreeGroup.of ())⁻¹) FreeGroup.of w = 1 := by
  let P := unitWordToZ.comp (sub FreeGroup.of (fun _ => 1))
  let Q := unitWordToZ.comp (sub (fun _ => 1) FreeGroup.of)
  let L := unitWordToZ.comp
    (sub (fun _ => (FreeGroup.of ())⁻¹) FreeGroup.of)
  have h : L = P⁻¹ * Q := by
    apply FreeGroup.ext_hom
    rintro ⟨b, i⟩
    cases i
    cases b <;> simp [L, P, Q, sub]
  have hp : P w = unitWordToZ (FreeGroup.of ()) := by
    simp [P, h₁]
  have hq : Q w = unitWordToZ (FreeGroup.of ()) := by
    simp [Q, h₂]
  have hl : L w = 1 := by
    have hw : L w = (P w)⁻¹ * Q w := by
      simpa using congrArg
        (fun k : Word (Bool × Unit) →* Multiplicative ℤ => k w) h
    rw [hp, hq] at hw
    simpa using hw
  apply unitWordToZ_injective
  simpa [L] using hl

lemma unit_right_aux (w : Word (Bool × Unit))
    (h₁ : sub FreeGroup.of (fun _ => 1) w = FreeGroup.of ())
    (h₂ : sub (fun _ => 1) FreeGroup.of w = FreeGroup.of ()) :
    sub FreeGroup.of (fun _ => (FreeGroup.of ())⁻¹) w = 1 := by
  let P := unitWordToZ.comp (sub FreeGroup.of (fun _ => 1))
  let Q := unitWordToZ.comp (sub (fun _ => 1) FreeGroup.of)
  let L := unitWordToZ.comp
    (sub FreeGroup.of (fun _ => (FreeGroup.of ())⁻¹))
  have h : L = P * Q⁻¹ := by
    apply FreeGroup.ext_hom
    rintro ⟨b, i⟩
    cases i
    cases b <;> simp [L, P, Q, sub]
  have hp : P w = unitWordToZ (FreeGroup.of ()) := by
    simp [P, h₁]
  have hq : Q w = unitWordToZ (FreeGroup.of ()) := by
    simp [Q, h₂]
  have hl : L w = 1 := by
    have hw : L w = P w * (Q w)⁻¹ := by
      simpa using congrArg
        (fun k : Word (Bool × Unit) →* Multiplicative ℤ => k w) h
    rw [hp, hq] at hw
    simpa using hw
  apply unitWordToZ_injective
  simpa [L] using hl

def badComult : Comult Bool
  | false =>
      FreeGroup.of (false, false) * FreeGroup.of (true, false) *
        (FreeGroup.of (false, true) * FreeGroup.of (true, false) *
          (FreeGroup.of (false, true))⁻¹ * (FreeGroup.of (true, false))⁻¹)
  | true =>
      FreeGroup.of (false, true) * FreeGroup.of (true, true) *
        (FreeGroup.of (false, false) * FreeGroup.of (true, false) *
          (FreeGroup.of (false, false))⁻¹ * (FreeGroup.of (true, false))⁻¹)

lemma badComult_coH : CoH badComult := by
  intro i
  cases i <;> constructor <;> simp [badComult, sub]

def permS : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def permT : Equiv.Perm (Fin 3) := Equiv.swap 0 2

def wordPerm : Word Bool →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift (fun i => if i then permT else permS)

lemma perm_right_obstruction (u : Equiv.Perm (Fin 3)) :
    permS * u * (permT * u * permT⁻¹ * u⁻¹) ≠ 1 := by
  revert u
  decide

lemma perm_left_obstruction (u v : Equiv.Perm (Fin 3))
    (h₀ : u * permS * (v * permS * v⁻¹ * permS⁻¹) = 1)
    (h₁ : v * permT * (u * permS * u⁻¹ * permS⁻¹) = 1) : False := by
  revert u v
  decide

lemma badComult_not_left : ¬ LeftInv badComult := by
  rintro ⟨f, hf⟩
  apply perm_left_obstruction (wordPerm (f false)) (wordPerm (f true))
  · have h := congrArg (fun w : Word Bool => wordPerm w) (hf false)
    simpa [badComult, sub, wordPerm] using h
  · have h := congrArg (fun w : Word Bool => wordPerm w) (hf true)
    simpa [badComult, sub, wordPerm] using h

lemma badComult_not_right : ¬ RightInv badComult := by
  rintro ⟨f, hf⟩
  apply perm_right_obstruction (wordPerm (f false))
  have h := congrArg (fun w : Word Bool => wordPerm w) (hf false)
  simpa [badComult, sub, wordPerm] using h

theorem OMA.solution : type_of% @OMA.S_mo_51393.main := by
  constructor
  · intro c hc
    have hc0 := hc ()
    constructor
    · refine ⟨fun _ => (FreeGroup.of ())⁻¹, ?_⟩
      intro i
      cases i
      exact unit_left_aux (c ()) hc0.1 hc0.2
    · refine ⟨fun _ => (FreeGroup.of ())⁻¹, ?_⟩
      intro i
      cases i
      exact unit_right_aux (c ()) hc0.1 hc0.2
  · exact ⟨badComult, badComult_coH, badComult_not_left, badComult_not_right⟩
