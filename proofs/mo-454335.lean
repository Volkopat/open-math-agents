import OMAStatements.S_mo_454335

open OMA.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro R _ I _ _ _ X hX
  classical
  constructor
  · intro hQI φ
    let φX : X →ₗ[R] I := φ.comp X.subtype
    let A : Submodule R X := X.comap φX
    let h : A →ₗ[R] X :=
      (φX.comp A.subtype).codRestrict X (fun a => a.property)
    obtain ⟨f, hf⟩ := hQI A h
    obtain ⟨F, hF⟩ :=
      Module.Injective.out X.subtype X.injective_subtype (X.subtype.comp f)
    have hF' (x : X) : F (x : I) = (f x : I) := hF x
    let g : I →ₗ[R] I := φ - F
    let gX : X →ₗ[R] I := g.comp X.subtype
    let K : Submodule R I := LinearMap.range gX
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    by_contra hφx
    let xX : X := ⟨x, hx⟩
    have hgx : gX xX ≠ 0 := by
      intro hg
      apply hφx
      have hg' : φ x - F x = 0 := by
        simpa [gX, g, xX] using hg
      have hEq : φ x = F x := sub_eq_zero.mp hg'
      rw [hEq]
      have hx' : F x = (f xX : I) := by
        simpa [xX] using hF' xX
      rw [hx']
      exact (f xX).property
    have hK : K ≠ ⊥ := by
      intro hKb
      have hm : gX xX ∈ K := LinearMap.mem_range.mpr ⟨xX, rfl⟩
      rw [hKb] at hm
      exact hgx (by simpa using hm)
    have hEss := hX K hK
    have hzExists : ∃ z : I, z ∈ K ⊓ X ∧ z ≠ 0 := by
      by_contra hn
      apply hEss
      apply le_antisymm
      · intro z hz
        have hz0 : z = 0 := by
          by_contra hzne
          exact hn ⟨z, hz, hzne⟩
        simp [hz0]
      · exact bot_le
    obtain ⟨z, hz, hz0⟩ := hzExists
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hz.1
    have hgu : φ (u : I) - F (u : I) = z := by
      simpa [gX, g] using hu
    have hgu' : φ (u : I) - (f u : I) = z := by
      rw [← hF' u]
      exact hgu
    have huφ : φ (u : I) = (f u : I) + z := by
      calc
        φ (u : I) = z + (f u : I) := sub_eq_iff_eq_add.mp hgu'
        _ = (f u : I) + z := add_comm _ _
    have huX : φ (u : I) ∈ X := by
      rw [huφ]
      exact X.add_mem (f u).property hz.2
    have huA : u ∈ A := by
      change φX u ∈ X
      exact huX
    have hval : (f u : I) = φ (u : I) :=
      congrArg (fun v : X => (v : I)) (hf ⟨u, huA⟩)
    have hFu : F (u : I) = φ (u : I) := (hF' u).trans hval
    apply hz0
    calc
      z = φ (u : I) - F (u : I) := hgu.symm
      _ = 0 := by rw [hFu, sub_self]
  · intro hInv A h
    let e : A →ₗ[R] I := X.subtype.comp A.subtype
    have he : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact hab
    obtain ⟨F, hF⟩ := Module.Injective.out e he (X.subtype.comp h)
    have hF' (a : A) : F (e a) = (h a : I) := hF a
    let f : X →ₗ[R] X :=
      (F.comp X.subtype).codRestrict X (fun x =>
        hInv F (Submodule.mem_map.mpr ⟨(x : I), x.property, rfl⟩))
    refine ⟨f, ?_⟩
    intro a
    apply Subtype.ext
    exact hF' a
