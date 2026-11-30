import OMAStatements.S_mo_10783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_10783.main := by
  classical
  let ι : Polynomial ℚ → OMA.S_mo_10783.K :=
    fun p => algebraMap (Polynomial ℚ) OMA.S_mo_10783.K p
  have hι : Function.Injective ι := by
    dsimp [ι]
    exact IsFractionRing.injective _ _
  have hι0 {q : Polynomial ℚ} (hq : Polynomial.eval 0 q ≠ 0) : ι q ≠ 0 := by
    intro h
    have hq0 : q = 0 := hι (by simpa [ι] using h)
    exact hq (by simp [hq0])
  have hP0 : OMA.S_mo_10783.P 0 := Or.inl rfl
  have hP1 : OMA.S_mo_10783.P 1 := by
    apply Or.inr
    exact ⟨1, 1, by simp, by simp, by simp⟩
  have hgood_ne_zero {x : OMA.S_mo_10783.K} {p q : Polynomial ℚ}
      (hq : Polynomial.eval 0 q ≠ 0)
      (hx : x = ι p / ι q)
      (hp : 0 < Polynomial.eval 0 p / Polynomial.eval 0 q) : x ≠ 0 := by
    intro hx0
    have hdiv : ι p / ι q = 0 := by
      rw [← hx, hx0]
    have hpmap : ι p = 0 := by
      rcases (div_eq_zero_iff).mp hdiv with h | h
      · exact h
      · exact (hι0 hq h).elim
    have hp0 : p = 0 := hι (by simpa [ι] using hpmap)
    simp [hp0] at hp
  have hgood_add {x y : OMA.S_mo_10783.K} {p q r s : Polynomial ℚ}
      (hq : Polynomial.eval 0 q ≠ 0)
      (hx : x = ι p / ι q)
      (hp : 0 < Polynomial.eval 0 p / Polynomial.eval 0 q)
      (hs : Polynomial.eval 0 s ≠ 0)
      (hy : y = ι r / ι s)
      (hr : 0 < Polynomial.eval 0 r / Polynomial.eval 0 s) :
      ∃ a b : Polynomial ℚ,
        Polynomial.eval 0 b ≠ 0 ∧
        x + y = ι a / ι b ∧
        0 < Polynomial.eval 0 a / Polynomial.eval 0 b := by
    have hqK := hι0 hq
    have hsK := hι0 hs
    refine ⟨p * s + r * q, q * s, ?_, ?_, ?_⟩
    · simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs
    · rw [hx, hy]
      have hden : ι (q * s) = ι q * ι s := by
        simp [ι]
      have hnum : ι (p * s + r * q) = ι p * ι s + ι r * ι q := by
        simp [ι]
      rw [hnum, hden]
      field_simp [hqK, hsK] <;> ring
    · simp only [Polynomial.eval_add, Polynomial.eval_mul]
      have he :
          (Polynomial.eval 0 p * Polynomial.eval 0 s +
              Polynomial.eval 0 r * Polynomial.eval 0 q) /
              (Polynomial.eval 0 q * Polynomial.eval 0 s) =
            Polynomial.eval 0 p / Polynomial.eval 0 q +
              Polynomial.eval 0 r / Polynomial.eval 0 s := by
        field_simp [hq, hs] <;> ring
      rw [he]
      exact add_pos hp hr
  have hgood_mul {x y : OMA.S_mo_10783.K} {p q r s : Polynomial ℚ}
      (hq : Polynomial.eval 0 q ≠ 0)
      (hx : x = ι p / ι q)
      (hp : 0 < Polynomial.eval 0 p / Polynomial.eval 0 q)
      (hs : Polynomial.eval 0 s ≠ 0)
      (hy : y = ι r / ι s)
      (hr : 0 < Polynomial.eval 0 r / Polynomial.eval 0 s) :
      ∃ a b : Polynomial ℚ,
        Polynomial.eval 0 b ≠ 0 ∧
        x * y = ι a / ι b ∧
        0 < Polynomial.eval 0 a / Polynomial.eval 0 b := by
    have hqK := hι0 hq
    have hsK := hι0 hs
    refine ⟨p * r, q * s, ?_, ?_, ?_⟩
    · simpa only [Polynomial.eval_mul] using mul_ne_zero hq hs
    · rw [hx, hy]
      have hden : ι (q * s) = ι q * ι s := by
        simp [ι]
      have hnum : ι (p * r) = ι p * ι r := by
        simp [ι]
      rw [hnum, hden]
      field_simp [hqK, hsK] <;> ring
    · simp only [Polynomial.eval_mul]
      have he :
          (Polynomial.eval 0 p * Polynomial.eval 0 r) /
              (Polynomial.eval 0 q * Polynomial.eval 0 s) =
            (Polynomial.eval 0 p / Polynomial.eval 0 q) *
              (Polynomial.eval 0 r / Polynomial.eval 0 s) := by
        field_simp [hq, hs] <;> ring
      rw [he]
      exact mul_pos hp hr
  have hP_add : ∀ x y : OMA.S_mo_10783.K,
      OMA.S_mo_10783.P x → OMA.S_mo_10783.P y →
        OMA.S_mo_10783.P (x + y) := by
    intro x y hx hy
    rcases hx with hx0 | hx
    · subst x
      simpa using hy
    rcases hy with hy0 | hy
    · subst y
      simpa using (show OMA.S_mo_10783.P x from Or.inr hx)
    rcases hx with ⟨p, q, hq, hx, hp⟩
    rcases hy with ⟨r, s, hs, hy, hr⟩
    exact Or.inr (hgood_add hq hx hp hs hy hr)
  have hP_mul : ∀ x y : OMA.S_mo_10783.K,
      OMA.S_mo_10783.P x → OMA.S_mo_10783.P y →
        OMA.S_mo_10783.P (x * y) := by
    intro x y hx hy
    rcases hx with hx0 | hx
    · subst x
      simpa using hP0
    rcases hy with hy0 | hy
    · subst y
      simpa using hP0
    rcases hx with ⟨p, q, hq, hx, hp⟩
    rcases hy with ⟨r, s, hs, hy, hr⟩
    exact Or.inr (hgood_mul hq hx hp hs hy hr)
  have hP_neg : ∀ x : OMA.S_mo_10783.K,
      OMA.S_mo_10783.P x → OMA.S_mo_10783.P (-x) → x = 0 := by
    intro x hx hnx
    rcases hx with hx0 | hx
    · exact hx0
    rcases hnx with hnx0 | hnx
    · exact neg_eq_zero.mp hnx0
    rcases hx with ⟨p, q, hq, hx, hp⟩
    rcases hnx with ⟨r, s, hs, hnx, hr⟩
    have hsum := hgood_add hq hx hp hs hnx hr
    have hzero : x + -x = 0 := add_neg_cancel x
    rw [hzero] at hsum
    rcases hsum with ⟨a, b, hb, h0, ha⟩
    exact ((hgood_ne_zero hb h0 ha) rfl).elim
  have hX0 : OMA.S_mo_10783.X ≠ 0 := by
    intro h
    have hx0 : (Polynomial.X : Polynomial ℚ) = 0 := by
      apply hι
      simpa [ι, OMA.S_mo_10783.X] using h
    exact Polynomial.X_ne_zero hx0
  have hXsign : ∀ z a : OMA.S_mo_10783.K,
      OMA.S_mo_10783.P z → OMA.S_mo_10783.P a →
        (z * OMA.S_mo_10783.X = a ∨ z * OMA.S_mo_10783.X = -a) → z = 0 := by
    intro z a hz ha heq
    rcases hz with hz0 | hz
    · exact hz0
    rcases ha with ha0 | ha
    · have hzx : z * OMA.S_mo_10783.X = 0 := by
        rcases heq with h | h
        · simpa [ha0] using h
        · simpa [ha0] using h
      rcases mul_eq_zero.mp hzx with hz0 | hx0
      · exact hz0
      · exact (hX0 hx0).elim
    rcases hz with ⟨p, q, hq, hz, _hp⟩
    rcases ha with ⟨r, s, hs, ha, hr⟩
    have hqK := hι0 hq
    have hsK := hι0 hs
    have hr0 : Polynomial.eval 0 r ≠ 0 := by
      intro h
      simp [h] at hr
    exfalso
    rcases heq with heq | heq
    · rw [hz, ha] at heq
      have heq' := heq
      change (ι p / ι q) * ι Polynomial.X = ι r / ι s at heq'
      field_simp [hqK, hsK] at heq'
      have heqK : ι (p * Polynomial.X * s) = ι (r * q) := by
        simp only [ι, map_mul]
        linear_combination heq'
      have hpol : p * Polynomial.X * s = r * q := hι heqK
      have hev := congrArg (Polynomial.eval 0) hpol
      have hzr : Polynomial.eval 0 r * Polynomial.eval 0 q = 0 := by
        simpa using hev.symm
      rcases mul_eq_zero.mp hzr with hrz | hqz
      · exact hr0 hrz
      · exact hq hqz
    · rw [hz, ha] at heq
      have heq' := heq
      change (ι p / ι q) * ι Polynomial.X = -(ι r / ι s) at heq'
      field_simp [hqK, hsK] at heq'
      have heqK : ι (p * Polynomial.X * s) = ι (-(r * q)) := by
        simp only [ι, map_mul, map_neg]
        linear_combination heq'
      have hpol : p * Polynomial.X * s = -(r * q) := hι heqK
      have hev := congrArg (Polynomial.eval 0) hpol
      have hev' : -(Polynomial.eval 0 r * Polynomial.eval 0 q) = 0 := by
        simpa using hev.symm
      have hzr : Polynomial.eval 0 r * Polynomial.eval 0 q = 0 :=
        neg_eq_zero.mp hev'
      rcases mul_eq_zero.mp hzr with hrz | hqz
      · exact hr0 hrz
      · exact hq hqz
  have hPX : ∀ z : OMA.S_mo_10783.K,
      OMA.S_mo_10783.P z →
        OMA.S_mo_10783.P (z * OMA.S_mo_10783.X) → z = 0 := by
    intro z hz hzx
    exact hXsign z (z * OMA.S_mo_10783.X) hz hzx (Or.inl rfl)
  have hCpoint : ∀ v : OMA.S_mo_10783.K × OMA.S_mo_10783.K,
      v ∈ OMA.S_mo_10783.C → -v ∈ OMA.S_mo_10783.C → v = 0 := by
    intro v hv hnv
    rcases hv with ⟨r1, r2, r3, hr1, hr2, hr3, rfl⟩
    rcases hnv with ⟨s1, s2, s3, hs1, hs2, hs3, hvneg⟩
    have h1 : -(r1 + r3 * OMA.S_mo_10783.X) =
        s1 + s3 * OMA.S_mo_10783.X :=
      congrArg (fun u : OMA.S_mo_10783.K × OMA.S_mo_10783.K => u.1) hvneg
    have h2 : -(r2 + r3 * OMA.S_mo_10783.X) =
        s2 + s3 * OMA.S_mo_10783.X :=
      congrArg (fun u : OMA.S_mo_10783.K × OMA.S_mo_10783.K => u.2) hvneg
    have hb : (r3 + s3) * OMA.S_mo_10783.X = -(r2 + s2) := by
      linear_combination -h2
    have hsum0 : r3 + s3 = 0 :=
      hXsign (r3 + s3) (r2 + s2) (hP_add _ _ hr3 hs3)
        (hP_add _ _ hr2 hs2) (Or.inr hb)
    have hs3neg : s3 = -r3 := by
      linear_combination hsum0
    have hnr3 : OMA.S_mo_10783.P (-r3) := by
      rwa [← hs3neg]
    have hr30 : r3 = 0 := hP_neg r3 hr3 hnr3
    have hs30 : s3 = 0 := by
      simpa [hr30] using hs3neg
    have hnr1 : OMA.S_mo_10783.P (-r1) := by
      have he : -r1 = s1 := by
        simpa [hr30, hs30] using h1
      rwa [he]
    have hr10 : r1 = 0 := hP_neg r1 hr1 hnr1
    have hnr2 : OMA.S_mo_10783.P (-r2) := by
      have he : -r2 = s2 := by
        simpa [hr30, hs30] using h2
      rwa [he]
    have hr20 : r2 = 0 := hP_neg r2 hr2 hnr2
    simp [hr10, hr20, hr30]
  have hw : OMA.S_mo_10783.w ∉ OMA.S_mo_10783.C := by
    intro h
    rcases h with ⟨r1, r2, r3, hr1, hr2, hr3, heq⟩
    have hfirst : OMA.S_mo_10783.X = r1 + r3 * OMA.S_mo_10783.X :=
      congrArg (fun u : OMA.S_mo_10783.K × OMA.S_mo_10783.K => u.1) heq
    have hsecond : (0 : OMA.S_mo_10783.K) = r2 + r3 * OMA.S_mo_10783.X :=
      congrArg (fun u : OMA.S_mo_10783.K × OMA.S_mo_10783.K => u.2) heq
    have h3 : r3 * OMA.S_mo_10783.X = -r2 := by
      linear_combination -hsecond
    have hr30 : r3 = 0 := hXsign r3 r2 hr3 hr2 (Or.inr h3)
    have hr1X : r1 = OMA.S_mo_10783.X := by
      have h := hfirst.symm
      simpa [hr30] using h
    have hposX : OMA.S_mo_10783.P OMA.S_mo_10783.X := by
      simpa [hr1X] using hr1
    have h10 : (1 : OMA.S_mo_10783.K) = 0 :=
      hPX 1 hP1 (by simpa using hposX)
    exact one_ne_zero h10
  have hfun : ∀ f : (OMA.S_mo_10783.K × OMA.S_mo_10783.K) →ₗ[OMA.S_mo_10783.K]
      OMA.S_mo_10783.K,
      (∀ c : OMA.S_mo_10783.K × OMA.S_mo_10783.K,
        c ∈ OMA.S_mo_10783.C → OMA.S_mo_10783.P (f c)) →
      OMA.S_mo_10783.P (f OMA.S_mo_10783.w) := by
    intro f hf
    let a : OMA.S_mo_10783.K := f (1, 0)
    let b : OMA.S_mo_10783.K := f (0, 1)
    have hc1 : (1, 0) ∈ OMA.S_mo_10783.C := by
      refine ⟨1, 0, 0, hP1, hP0, hP0, ?_⟩
      ext <;> simp
    have hc2 : (0, 1) ∈ OMA.S_mo_10783.C := by
      refine ⟨0, 1, 0, hP0, hP1, hP0, ?_⟩
      ext <;> simp
    have hc3 : (OMA.S_mo_10783.X, OMA.S_mo_10783.X) ∈ OMA.S_mo_10783.C := by
      refine ⟨0, 0, 1, hP0, hP0, hP1, ?_⟩
      ext <;> simp
    have ha : OMA.S_mo_10783.P a := hf (1, 0) hc1
    have hb : OMA.S_mo_10783.P b := hf (0, 1) hc2
    have hfc : f (OMA.S_mo_10783.X, OMA.S_mo_10783.X) =
        (a + b) * OMA.S_mo_10783.X := by
      calc
        f (OMA.S_mo_10783.X, OMA.S_mo_10783.X) =
            f (OMA.S_mo_10783.X • (1, 0) + OMA.S_mo_10783.X • (0, 1)) := by
          apply congrArg f
          ext <;> simp
        _ = OMA.S_mo_10783.X * f (1, 0) + OMA.S_mo_10783.X * f (0, 1) := by
          simp only [map_add, map_smul, smul_eq_mul]
        _ = (a + b) * OMA.S_mo_10783.X := by
          dsimp [a, b]
          ring
    have hcpos := hf (OMA.S_mo_10783.X, OMA.S_mo_10783.X) hc3
    rw [hfc] at hcpos
    have hab0 : a + b = 0 := hPX (a + b) (hP_add _ _ ha hb) hcpos
    have hbneg : b = -a := by
      linear_combination hab0
    have hna : OMA.S_mo_10783.P (-a) := by
      rwa [← hbneg]
    have ha0 : a = 0 := hP_neg a ha hna
    have hfw : f OMA.S_mo_10783.w = 0 := by
      change f (OMA.S_mo_10783.X, 0) = 0
      calc
        f (OMA.S_mo_10783.X, 0) = f (OMA.S_mo_10783.X • (1, 0)) := by
          apply congrArg f
          ext <;> simp
        _ = OMA.S_mo_10783.X * f (1, 0) := by
          simp only [map_smul, smul_eq_mul]
        _ = 0 := by
          change OMA.S_mo_10783.X * a = 0
          rw [ha0, mul_zero]
    rw [hfw]
    exact hP0
  refine ⟨hP0, hP1, hP_add, hP_mul, hP_neg, ?_, hCpoint, hw, hfun, ?_⟩
  · refine ⟨(1, 0), (0, 1), (OMA.S_mo_10783.X, OMA.S_mo_10783.X), ?_⟩
    apply Set.ext
    intro v
    constructor
    · rintro ⟨r1, r2, r3, hr1, hr2, hr3, hv⟩
      refine ⟨r1, r2, r3, hr1, hr2, hr3, ?_⟩
      rw [hv]
      ext <;> simp
    · rintro ⟨r1, r2, r3, hr1, hr2, hr3, hv⟩
      refine ⟨r1, r2, r3, hr1, hr2, hr3, ?_⟩
      rw [hv]
      ext <;> simp
  · intro hC
    apply hw
    rw [hC]
    intro f hf
    exact hfun f hf
