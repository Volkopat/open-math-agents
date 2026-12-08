import OMAStatements.S_mo_119906

open OMA.S_mo_119906

private lemma sameBallTreeOrbit_translate (K : Type*) [NormedAddCommGroup K] (x y : K) :
    SameBallTreeOrbit K x y := by
  let e : K ≃ K :=
    { toFun := fun z => z + (y - x)
      invFun := fun z => z - (y - x)
      left_inv := by
        intro z
        dsimp
        abel
      right_inv := by
        intro z
        dsimp
        abel }
  refine ⟨e, ?_, ?_, ?_⟩
  · change x + (y - x) = y
    abel
  · intro c r
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change dist (w + (y - x)) (c + (y - x)) ≤ r
      change dist w c ≤ r at hw
      rwa [dist_add_right]
    · intro hz
      change dist z (c + (y - x)) ≤ r at hz
      refine ⟨z - (y - x), ?_, ?_⟩
      · change dist (z - (y - x)) c ≤ r
        calc
          dist (z - (y - x)) c =
              dist ((z - (y - x)) + (y - x)) (c + (y - x)) := by
                rw [dist_add_right]
          _ = dist z (c + (y - x)) := by rw [sub_add_cancel]
          _ ≤ r := hz
      · change (z - (y - x)) + (y - x) = z
        exact sub_add_cancel z (y - x)
  · intro A B
    constructor
    · intro h a ha
      have ha' : e a ∈ e '' B := h ⟨a, ha, rfl⟩
      rcases ha' with ⟨b, hb, hab⟩
      have hba : b = a := e.injective hab
      simpa [hba] using hb
    · intro h z hz
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, h ha, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  constructor
  · intro K _ x y
    exact sameBallTreeOrbit_translate K x y
  · intro p _ x y _ _
    exact sameBallTreeOrbit_translate (PadicComplex p) x y
