import OMAStatements.S_mo_16218

open OMA.S_mo_16218

theorem OMA.solution : type_of% @OMA.S_mo_16218.main := by
  intro A instA T instAddT instModT i m d hi hrange happrox
  have hcyc : ∀ t : T, ∃ g : Module.End A T, g (i 1) = t := by
    intro t
    let f : A →ₗ[A] T := LinearMap.id.smulRight t
    obtain ⟨g, hg⟩ :=
      happrox T LinearMap.id LinearMap.id (by ext x; rfl) f
    refine ⟨g, ?_⟩
    simpa [f] using LinearMap.congr_fun hg 1
  let q : Module.End A T →ₗ[Module.End A T] T :=
    { toFun := fun e => e (i 1)
      map_add' := by
        intro e f
        rfl
      map_smul' := by
        intro e f
        rfl }
  have hproj_of_split :
      (∃ r : T →ₗ[A] A, r.comp i = LinearMap.id) →
        Module.Projective (Module.End A T) T := by
    rintro ⟨r, hr⟩
    have hr_one : r (i 1) = 1 := by
      simpa using LinearMap.congr_fun hr 1
    let s : T →ₗ[Module.End A T] Module.End A T :=
      { toFun := fun t =>
          { toFun := fun x => r x • t
            map_add' := by
              intro x y
              simp [add_smul]
            map_smul' := by
              intro a x
              simp [smul_smul] }
        map_add' := by
          intro t u
          ext x
          simp [smul_add]
        map_smul' := by
          intro e t
          ext x
          exact (e.map_smul (r x) t).symm }
    have hqs : q.comp s = LinearMap.id := by
      ext t
      change r (i 1) • t = t
      rw [hr_one, one_smul]
    exact Module.Projective.of_split s q hqs
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨e, he⟩ := hcyc t
    exact ⟨e, he⟩
  have lift_of_projective [Module.Projective (Module.End A T) T] :
      ∃ s : T →ₗ[Module.End A T] Module.End A T, q.comp s = LinearMap.id := by
    exact Module.projective_lifting_property (R := Module.End A T)
      q (LinearMap.id : T →ₗ[Module.End A T] T) hq
  have hsplit_of_proj :
      Module.Projective (Module.End A T) T →
        ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    intro hT
    obtain ⟨s, hs⟩ := @lift_of_projective hT
    have hi_smul (a : A) : i a = a • i 1 := by
      simpa using i.map_smul a 1
    have hs_one : (s (i 1)) (i 1) = i 1 := by
      simpa [q] using LinearMap.congr_fun hs (i 1)
    have hk : ∀ x : T, (s (i 1)) x ∈ LinearMap.range i := by
      intro x
      rw [hrange]
      change d ((s (i 1)) x) = 0
      funext n
      let e : Module.End A T := (LinearMap.proj n).comp d
      have hv : d (i 1) = 0 := by
        have hmem : i 1 ∈ LinearMap.ker d := by
          rw [← hrange]
          exact ⟨1, rfl⟩
        exact hmem
      have he_zero : e (i 1) = 0 := by
        change (d (i 1)) n = 0
        rw [hv]
        rfl
      have hecomm : s (e (i 1)) = e.comp (s (i 1)) := by
        exact s.map_smul e (i 1)
      have heval : (s (e (i 1))) x = e ((s (i 1)) x) := by
        exact LinearMap.congr_fun hecomm x
      change e ((s (i 1)) x) = 0
      calc
        e ((s (i 1)) x) = (s (e (i 1))) x := heval.symm
        _ = 0 := by simp [he_zero]
    let k : T →ₗ[A] LinearMap.range i :=
      (s (i 1)).codRestrict (LinearMap.range i) hk
    let ie : A ≃ₗ[A] LinearMap.range i := LinearEquiv.ofInjective i hi
    let r : T →ₗ[A] A := ie.symm.toLinearMap.comp k
    refine ⟨r, ?_⟩
    have hir (x : T) : i (r x) = (s (i 1)) x := by
      change i (ie.symm (k x)) = (s (i 1)) x
      exact congrArg (fun y : LinearMap.range i => (y : T))
        (ie.apply_symm_apply (k x))
    apply LinearMap.ext
    intro a
    apply hi
    calc
      i (r (i a)) = (s (i 1)) (i a) := hir (i a)
      _ = (s (i 1)) (a • i 1) := congrArg (s (i 1)) (hi_smul a)
      _ = a • (s (i 1)) (i 1) := (s (i 1)).map_smul a (i 1)
      _ = a • i 1 := by rw [hs_one]
      _ = i a := (hi_smul a).symm
  have hsplit_of_gen :
      (∃ (n : ℕ) (j : A →ₗ[A] (Fin n → T)) (p : (Fin n → T) →ₗ[A] A),
        p.comp j = LinearMap.id) →
      ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    rintro ⟨n, j, p, hjp⟩
    have h_each (k : Fin n) :
        ∃ g : T →ₗ[A] T, g.comp i = (LinearMap.proj k).comp j := by
      exact happrox T LinearMap.id LinearMap.id (by ext x; rfl) ((LinearMap.proj k).comp j)
    choose g hg using h_each
    let G : T →ₗ[A] (Fin n → T) := LinearMap.pi g
    refine ⟨p.comp G, ?_⟩
    apply LinearMap.ext
    intro a
    change p (G (i a)) = a
    have hGa : G (i a) = j a := by
      funext k
      change g k (i a) = j a k
      simpa using LinearMap.congr_fun (hg k) a
    rw [hGa]
    simpa using LinearMap.congr_fun hjp a
  have hgen_of_split :
      (∃ r : T →ₗ[A] A, r.comp i = LinearMap.id) →
      ∃ (n : ℕ) (j : A →ₗ[A] (Fin n → T)) (p : (Fin n → T) →ₗ[A] A),
        p.comp j = LinearMap.id := by
    rintro ⟨r, hr⟩
    let j : A →ₗ[A] (Fin 1 → T) :=
      { toFun := fun a _ => i a
        map_add' := by
          intro a b
          funext x
          simp
        map_smul' := by
          intro a b
          funext x
          change i (a • b) = a • i b
          exact i.map_smul a b }
    let p : (Fin 1 → T) →ₗ[A] A :=
      { toFun := fun x => r (x 0)
        map_add' := by
          intro x y
          simp
        map_smul' := by
          intro a x
          simp }
    refine ⟨1, j, p, ?_⟩
    apply LinearMap.ext
    intro a
    have ha : r (i a) = a := by
      simpa using LinearMap.congr_fun hr a
    simpa [j, p] using ha
  refine ⟨hcyc, ?_, ?_⟩
  · exact ⟨hsplit_of_proj, hproj_of_split⟩
  · constructor
    · intro hT
      exact hgen_of_split (hsplit_of_proj hT)
    · intro hG
      exact hproj_of_split (hsplit_of_gen hG)
