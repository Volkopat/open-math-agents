import OMAStatements.S_mo_431022

open OMA.S_mo_431022

lemma mo431022_sq_of_per {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {x : A} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (h : x ^ (2 * m) = x ^ m) : x * x = x := by
  have hsa : IsSelfAdjoint x := IsSelfAdjoint.of_nonneg hx
  have h1 : cfc (fun t : ℝ => t ^ (2 * m)) x = cfc (fun t : ℝ => t ^ m) x := by
    have e1 : cfc (fun t : ℝ => t ^ (2 * m)) x = (cfc (fun t : ℝ => t) x) ^ (2 * m) :=
      cfc_pow (fun t : ℝ => t) (2 * m) x
    have e2 : cfc (fun t : ℝ => t ^ m) x = (cfc (fun t : ℝ => t) x) ^ m :=
      cfc_pow (fun t : ℝ => t) m x
    rw [e1, e2, cfc_id' ℝ x, h]
  have h2 := eqOn_of_cfc_eq_cfc h1
  have h3 : (spectrum ℝ x).EqOn (fun t : ℝ => t * t) (fun t => t) := by
    intro t ht
    have h4 : t ^ (2 * m) = t ^ m := h2 ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hx ht
    show t * t = t
    rcases eq_or_lt_of_le ht0 with h5 | h5
    · rw [← h5]; ring
    · have h6 : t ^ m * (t ^ m - 1) = 0 := by
        have : t ^ (2 * m) = t ^ m * t ^ m := by rw [two_mul, pow_add]
        rw [this] at h4
        linarith
      have h7 : t ^ m ≠ 0 := pow_ne_zero _ h5.ne'
      have h8 : t ^ m = 1 := by
        rcases mul_eq_zero.mp h6 with h9 | h9
        · exact absurd h9 h7
        · linarith
      have h9 : t = 1 := (pow_eq_one_iff_of_nonneg ht0 (by omega)).mp h8
      rw [h9]; ring
  have h10 := cfc_congr h3
  have e3 : cfc (fun t : ℝ => t * t) x = cfc (fun t : ℝ => t) x * cfc (fun t : ℝ => t) x :=
    cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) x
  rw [e3, cfc_id' ℝ x] at h10
  exact h10

lemma mo431022_part1 {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (S : Set A)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hstar : ∀ a ∈ S, star a ∈ S)
    (hper : ∀ a ∈ S, ∃ m : ℕ, 1 ≤ m ∧ a ^ (2 * m) = a ^ m) :
    ∀ x ∈ S, x * star x * x = x := by
  intro a ha
  have hx : star a * a ∈ S := hmul _ (hstar a ha) a ha
  obtain ⟨m, hm, hmm⟩ := hper _ hx
  have hsq : (star a * a) * (star a * a) = star a * a :=
    mo431022_sq_of_per (star_mul_self_nonneg a) hm hmm
  have hd : star (a * star a * a - a) * (a * star a * a - a) = 0 := by
    have : star (a * star a * a - a) * (a * star a * a - a)
        = star a * a * (star a * a) * (star a * a) - 2 • (star a * a * (star a * a)) + star a * a := by
      simp only [star_sub, star_mul, star_star, sub_mul, mul_sub, mul_assoc, two_smul]
      abel
    rw [this]
    simp only [hsq]
    abel
  have := (CStarRing.star_mul_self_eq_zero_iff _).mp hd
  exact sub_eq_zero.mp this

lemma mo431022_idem {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {x : A} (h : x * star x * x = x) :
    (x * star x) * (x * star x) = x * star x := by
  calc x * star x * (x * star x) = x * star x * x * star x := by simp only [mul_assoc]
    _ = x * star x := by rw [h]

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro A _ S hmul hstar hper
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 := mo431022_part1 S hmul hstar hper
  refine ⟨h1, ?_⟩
  intro x hx y hy
  set e := x * star x with he
  set f := y * star y with hf
  have heS : e ∈ S := hmul _ hx _ (hstar x hx)
  have hfS : f ∈ S := hmul _ hy _ (hstar y hy)
  have hee : e * e = e := mo431022_idem (h1 x hx)
  have hff : f * f = f := mo431022_idem (h1 y hy)
  have hes : star e = e := by simp [he, star_mul]
  have hfs : star f = f := by simp [hf, star_mul]
  have hefS : e * f ∈ S := hmul _ heS _ hfS
  have h2 := h1 _ hefS
  rw [star_mul, hes, hfs] at h2
  have h3 : e * f * (e * f) = e * f := by
    have h4 : e * f * (f * e) * (e * f) = e * f * (e * f) := by
      calc e * f * (f * e) * (e * f) = e * (f * f) * (e * e) * f := by simp only [mul_assoc]
        _ = e * f * (e * f) := by rw [hff, hee]; simp only [mul_assoc]
    exact h4.symm.trans h2
  have hee' : ∀ z : A, e * (e * z) = e * z := fun z => by rw [← mul_assoc, hee]
  have hff' : ∀ z : A, f * (f * z) = f * z := fun z => by rw [← mul_assoc, hff]
  have h3' : e * (f * (e * f)) = e * f := by rw [← mul_assoc, h3]
  have hd : star (e * f - f * e * f) * (e * f - f * e * f) = 0 := by
    simp only [star_sub, star_mul, hes, hfs, sub_mul, mul_sub, mul_assoc, hee', hff', h3']
    abel
  have hd2 := (CStarRing.star_mul_self_eq_zero_iff _).mp hd
  have hd3 : e * f = f * e * f := sub_eq_zero.mp hd2
  have hd4 : f * e = f * e * f := by
    have := congrArg star hd3
    simpa [star_mul, hes, hfs, mul_assoc] using this
  rw [hd3]
  exact hd4.symm
