import OMAStatements.S_mo_128822

open OMA.S_mo_128822

theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  intro G I _ _ A P _ _ w hA hfree hw i j
  classical
  let Q := Quotient (MulAction.orbitRel G (P i j))
  let q : P i j → Q := Quotient.mk''
  have hq : Function.Surjective q := by
    intro x
    refine Quotient.inductionOn' x ?_
    intro p
    exact ⟨p, rfl⟩
  letI : Fintype Q := Fintype.ofFinite Q
  choose r hr using hq
  have hq_smul (g : G) (p : P i j) : q (g • p) = q p := by
    apply Quotient.sound
    exact ⟨g, rfl⟩
  have hsurj : Function.Surjective (fun x : Q × G => x.2 • r x.1) := by
    intro p
    have hrel : p ∈ MulAction.orbit G (r (q p)) :=
      Quotient.exact (hr (q p)).symm
    rcases hrel with ⟨g, hg⟩
    exact ⟨(q p, g), hg⟩
  have hinj : Function.Injective (fun x : Q × G => x.2 • r x.1) := by
    rintro ⟨x, g⟩ ⟨y, k⟩ h
    change g • r x = k • r y at h
    have hxy : x = y := by
      calc
        x = q (r x) := (hr x).symm
        _ = q (g • r x) := (hq_smul g (r x)).symm
        _ = q (k • r y) := by rw [h]
        _ = q (r y) := hq_smul k (r y)
        _ = y := hr y
    subst y
    have hgk : g = k := hfree i j (r x) h
    subst k
    rfl
  let e : Q × G ≃ P i j :=
    Equiv.ofBijective (fun x : Q × G => x.2 • r x.1) ⟨hinj, hsurj⟩
  rw [hA i j]
  refine ⟨∑ x : Q, w i j (r x), ?_⟩
  calc
    ∑ p, w i j p = ∑ x : Q × G, w i j (x.2 • r x.1) := by
      exact (Fintype.sum_equiv e
        (fun x : Q × G => w i j (x.2 • r x.1))
        (fun p => w i j p) (fun _ => rfl)).symm
    _ = ∑ x : Q × G, w i j (r x.1) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hw i j x.2 (r x.1)
    _ = ∑ x : Q, ∑ _g : G, w i j (r x) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : Q, (Fintype.card G : ℤ) * w i j (r x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = (Fintype.card G : ℤ) * ∑ x : Q, w i j (r x) := by
      rw [Finset.mul_sum]
