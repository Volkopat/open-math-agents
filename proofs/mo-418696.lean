import OMAStatements.S_mo_418696

open OMA.S_mo_418696

private lemma exists_symmetry {R : Type*} [Ring R] [StarRing R] (a b : R)
    (ha : star a * a = 1) (hb : star b * b = 1)
    (hab : star a * b = 0) (hba : star b * a = 0) :
    ∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ a - Q * b = 0 := by
  let p : R := a * star a
  let q : R := b * star b
  let u : R := a * star b + b * star a
  let r : R := p + q
  have hp : star p = p := by
    simp [p, star_mul]
  have hq : star q = q := by
    simp [q, star_mul]
  have hu : star u = u := by
    simp [u, star_mul, add_comm]
  have hr : star r = r := by
    simp [r, hp, hq]
  have hpp : p * p = p := by
    calc
      p * p = a * (star a * a) * star a := by
        simp only [p]
        noncomm_ring
      _ = p := by rw [ha]; simp [p]
  have hqq : q * q = q := by
    calc
      q * q = b * (star b * b) * star b := by
        simp only [q]
        noncomm_ring
      _ = q := by rw [hb]; simp [q]
  have hpq : p * q = 0 := by
    calc
      p * q = a * (star a * b) * star b := by
        simp only [p, q]
        noncomm_ring
      _ = 0 := by rw [hab]; simp
  have hqp : q * p = 0 := by
    calc
      q * p = b * (star b * a) * star a := by
        simp only [p, q]
        noncomm_ring
      _ = 0 := by rw [hba]; simp
  have hpb : p * b = 0 := by
    calc
      p * b = a * (star a * b) := by
        simp only [p]
        noncomm_ring
      _ = 0 := by rw [hab]; simp
  have hqb : q * b = b := by
    calc
      q * b = b * (star b * b) := by
        simp only [q]
        noncomm_ring
      _ = b := by rw [hb]; simp
  have hpu : p * u = a * star b := by
    calc
      p * u = a * (star a * a) * star b + a * (star a * b) * star a := by
        simp only [p, u]
        noncomm_ring
      _ = a * star b := by rw [ha, hab]; simp
  have hqu : q * u = b * star a := by
    calc
      q * u = b * (star b * a) * star b + b * (star b * b) * star a := by
        simp only [q, u]
        noncomm_ring
      _ = b * star a := by rw [hba, hb]; simp
  have hup : u * p = b * star a := by
    calc
      u * p = a * (star b * a) * star a + b * (star a * a) * star a := by
        simp only [p, u]
        noncomm_ring
      _ = b * star a := by rw [hba, ha]; simp
  have huq : u * q = a * star b := by
    calc
      u * q = a * (star b * b) * star b + b * (star a * b) * star b := by
        simp only [q, u]
        noncomm_ring
      _ = a * star b := by rw [hb, hab]; simp
  have huu : u * u = r := by
    calc
      u * u = a * (star b * a) * star b + a * (star b * b) * star a +
          b * (star a * a) * star b + b * (star a * b) * star a := by
        simp only [u]
        noncomm_ring
      _ = r := by rw [hba, hb, ha, hab]; simp [r, p, q]
  have hrr : r * r = r := by
    simp [r, add_mul, mul_add, hpp, hpq, hqp, hqq]
  have hru : r * u = u := by
    calc
      r * u = p * u + q * u := by simp [r, add_mul]
      _ = u := by simp [hpu, hqu, u]
  have hur : u * r = u := by
    calc
      u * r = u * p + u * q := by simp [r, mul_add]
      _ = u := by
        rw [hup, huq]
        exact add_comm _ _
  have hrb : r * b = b := by
    simp [r, add_mul, hpb, hqb]
  have hub : u * b = a := by
    calc
      u * b = a * (star b * b) + b * (star a * b) := by
        simp only [u]
        noncomm_ring
      _ = a := by rw [hb, hab]; simp
  have hQstar : star (1 - r + u) = 1 - r + u := by
    simp [hr, hu]
  have hQQ : (1 - r + u) * (1 - r + u) = 1 := by
    calc
      (1 - r + u) * (1 - r + u) =
          1 - r + u - r + r * r - r * u + u - u * r + u * u := by
        noncomm_ring
      _ = 1 := by rw [hrr, hru, hur, huu]; noncomm_ring
  have hQb : (1 - r + u) * b = a := by
    calc
      (1 - r + u) * b = b - r * b + u * b := by noncomm_ring
      _ = a := by rw [hrb, hub]; simp
  refine ⟨1 - r + u, hQstar, hQQ, ?_⟩
  rw [hQb]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by
    simpa using congrArg star hst
  have ha : star (s * t) * (s * t) = 1 := by
    rw [star_mul]
    calc
      (star t * star s) * (s * t) = star t * (star s * s) * t := by
        noncomm_ring
      _ = 1 := by rw [hs]; simp [ht]
  have hb : star (t * s) * (t * s) = 1 := by
    rw [star_mul]
    calc
      (star s * star t) * (t * s) = star s * (star t * t) * s := by
        noncomm_ring
      _ = 1 := by rw [ht]; simp [hs]
  have hab : star (s * t) * (t * s) = 0 := by
    rw [star_mul]
    calc
      (star t * star s) * (t * s) = star t * (star s * t) * s := by
        noncomm_ring
      _ = 0 := by rw [hst]; simp
  have hba : star (t * s) * (s * t) = 0 := by
    rw [star_mul]
    calc
      (star s * star t) * (s * t) = star s * (star t * s) * t := by
        noncomm_ring
      _ = 0 := by rw [hts]; simp
  constructor
  · exact exists_symmetry (s * t) (t * s) ha hb hab hba
  · rintro ⟨q, hq, hcomm⟩
    have heq : s * t = q * (t * s) := sub_eq_zero.mp hcomm
    have hz : t = 0 := by
      calc
        t = star s * (s * t) := by rw [← mul_assoc, hs, one_mul]
        _ = star s * (q * (t * s)) := by rw [heq]
        _ = q * (star s * t) * s := by
          calc
            star s * (q * (t * s)) = (star s * q) * t * s := by noncomm_ring
            _ = (q * star s) * t * s := by rw [← hq (star s)]
            _ = q * (star s * t) * s := by noncomm_ring
        _ = 0 := by rw [hst]; simp
    have hone : (1 : R) = 0 := by
      calc
        1 = star t * t := ht.symm
        _ = 0 := by rw [hz]; simp
    exact one_ne_zero hone
