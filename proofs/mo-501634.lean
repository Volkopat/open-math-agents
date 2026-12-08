import OMAStatements.S_mo_501634

open OMA.S_mo_501634
open scoped commutatorElement
open scoped PowerSeries.WithPiTopology

section
variable {R : Type*} [CommRing R]

def xe (a : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

def ye (b : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; b, 1], by simp [Matrix.det_fin_two]⟩

def hh (w w' : R) (h : w * w' = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![w, 0; 0, w'], by simp [Matrix.det_fin_two, h]⟩

lemma xe_val (a : R) : ((xe a : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
lemma ye_val (a : R) : ((ye a : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
lemma hh_val (w w' : R) (h : w * w' = 1) : ((hh w w' h : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![w, 0; 0, w'] := rfl

lemma map_xe {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    Matrix.SpecialLinearGroup.map f (xe a) = xe (f a) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe, xe_val, xe_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma map_ye {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    Matrix.SpecialLinearGroup.map f (ye a) = ye (f a) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe, ye_val, ye_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma xe_zero : (xe (0 : R)) = 1 := by
  apply Subtype.ext
  rw [xe_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma ye_zero : (ye (0 : R)) = 1 := by
  apply Subtype.ext
  rw [ye_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma prod_id (a b w w' : R) (hw : w = 1 + a * b) (h : w * w' = 1) :
    xe a * ye b * xe (-a * w') * ye (-b * w) = hh w w' h := by
  subst hw
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, xe_val, ye_val, xe_val, ye_val, hh_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(a*b*(1+a*b))) * h
  · linear_combination (-a) * h
  · linear_combination (a*b^2) * h
  · linear_combination (-1) * h

lemma comm_eq {G : Type*} [Group G] (g h t : G) (H : g * h = t * (h * g)) : ⁅g, h⁆ = t := by
  rw [commutatorElement_def, H]; group

lemma comm_x (w w' c : R) (h : w * w' = 1) :
    ⁅hh w w' h, xe c⁆ = xe (c * (w * w - 1)) := by
  apply comm_eq
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, xe_val, hh_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(c * w)) * h

lemma comm_y (w w' c : R) (h : w * w' = 1) :
    ⁅hh w w' h, ye c⁆ = ye (c * (w' * w' - 1)) := by
  apply comm_eq
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, ye_val, hh_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(c * w')) * h

end


section PS

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)

lemma fix_inv {u u' : PowerSeries (ZMod p)} (hu : PowerSeries.evalNegHom u = u) (h : u * u' = 1) :
    PowerSeries.evalNegHom u' = u' := by
  have h1 : u * PowerSeries.evalNegHom u' = 1 := by
    have := congrArg PowerSeries.evalNegHom h
    rw [map_mul, hu, map_one] at this
    exact this
  linear_combination (-(PowerSeries.evalNegHom u')) * h + u' * h1

lemma sigma_X_pow_two_mul (n : ℕ) :
    PowerSeries.evalNegHom (PowerSeries.X ^ (2 * n) : PowerSeries (ZMod p)) = PowerSeries.X ^ (2 * n) := by
  rw [map_pow, PowerSeries.evalNegHom_X]
  exact Even.neg_pow (by simp) _

def Pn (D : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) (n : ℕ) : Prop :=
  ∀ r : PowerSeries (ZMod p), PowerSeries.evalNegHom r = r →
    xe (PowerSeries.X ^ n * r) ∈ D ∧ ye (PowerSeries.X ^ n * r) ∈ D

lemma Pn_step (hp : p ≠ 2) (D : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))))
    (n : ℕ) (hn : 1 ≤ n) (h : Pn D n) : Pn ⁅D, D⁆ (3 * n) := by
  have hX : ∀ m : ℕ, 1 ≤ m → PowerSeries.constantCoeff (PowerSeries.X ^ m : PowerSeries (ZMod p)) = 0 := by
    intro m hm
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hwc : PowerSeries.constantCoeff (1 + PowerSeries.X ^ (2 * n) : PowerSeries (ZMod p)) ≠ 0 := by
    rw [map_add, map_one, hX _ (by omega), add_zero]; exact one_ne_zero
  have hPc : PowerSeries.constantCoeff (2 + PowerSeries.X ^ (2 * n) : PowerSeries (ZMod p)) ≠ 0 := by
    rw [map_add, hX _ (by omega), add_zero]
    have : PowerSeries.constantCoeff (2 : PowerSeries (ZMod p)) = 2 := map_ofNat _ 2
    rw [this]; exact two_ne_zero_zmod hp
  have hww := PowerSeries.mul_inv_cancel _ hwc
  have hvv := PowerSeries.mul_inv_cancel _ hPc
  set w' : PowerSeries (ZMod p) := (1 + PowerSeries.X ^ (2 * n))⁻¹ with hw'
  set v : PowerSeries (ZMod p) := (2 + PowerSeries.X ^ (2 * n))⁻¹ with hv
  have hσw : PowerSeries.evalNegHom (1 + PowerSeries.X ^ (2 * n) : PowerSeries (ZMod p)) = 1 + PowerSeries.X ^ (2 * n) := by
    rw [map_add, map_one, sigma_X_pow_two_mul]
  have hσP : PowerSeries.evalNegHom (2 + PowerSeries.X ^ (2 * n) : PowerSeries (ZMod p)) = 2 + PowerSeries.X ^ (2 * n) := by
    rw [map_add, map_ofNat, sigma_X_pow_two_mul]
  have hσw' := fix_inv hσw hww
  have hσv := fix_inv hσP hvv
  have h1 : ∀ m : ℕ, m = n → xe (PowerSeries.X ^ m : PowerSeries (ZMod p)) ∈ D ∧ ye (PowerSeries.X ^ m : PowerSeries (ZMod p)) ∈ D := by
    intro m hm
    subst hm
    have := h 1 (map_one _)
    simpa using this
  have hhmem : hh (1 + PowerSeries.X ^ (2 * n)) w' hww ∈ D := by
    have e := prod_id (PowerSeries.X ^ n) (PowerSeries.X ^ n) (1 + PowerSeries.X ^ (2 * n)) w'
      (by ring) hww
    rw [← e]
    refine D.mul_mem (D.mul_mem (D.mul_mem (h1 n rfl).1 (h1 n rfl).2) ?_) ?_
    · have := (h (-w') (by rw [map_neg, hσw'])).1
      have e2 : -(PowerSeries.X ^ n : PowerSeries (ZMod p)) * w' = PowerSeries.X ^ n * -w' := by ring
      rw [e2]; exact this
    · have := (h (-(1 + PowerSeries.X ^ (2 * n))) (by rw [map_neg, hσw])).2
      have e2 : -(PowerSeries.X ^ n : PowerSeries (ZMod p)) * (1 + PowerSeries.X ^ (2 * n)) =
          PowerSeries.X ^ n * -(1 + PowerSeries.X ^ (2 * n)) := by ring
      rw [e2]; exact this
  intro r hr
  constructor
  · have hc := (h (r * v) (by rw [map_mul, hr, hσv])).1
    have := Subgroup.commutator_mem_commutator hhmem hc
    rw [comm_x] at this
    have e : PowerSeries.X ^ n * (r * v) * ((1 + PowerSeries.X ^ (2 * n)) * (1 + PowerSeries.X ^ (2 * n)) - 1) =
        PowerSeries.X ^ (3 * n) * r := by
      linear_combination (PowerSeries.X ^ (3 * n) * r) * hvv
    rw [e] at this
    exact this
  · have hc := (h (-(r * v * (1 + PowerSeries.X ^ (2 * n)) * (1 + PowerSeries.X ^ (2 * n)))) (by
      rw [map_neg, map_mul, map_mul, map_mul, hr, hσv, hσw])).2
    have := Subgroup.commutator_mem_commutator hhmem hc
    rw [comm_y] at this
    have e : PowerSeries.X ^ n * (-(r * v * (1 + PowerSeries.X ^ (2 * n)) * (1 + PowerSeries.X ^ (2 * n)))) *
        (w' * w' - 1) = PowerSeries.X ^ (3 * n) * r := by
      linear_combination (PowerSeries.X ^ (3 * n) * r) * hvv - (PowerSeries.X ^ n * r * v * ((1 + PowerSeries.X ^ (2 * n)) * w' + 1)) * hww
    rw [e] at this
    exact this

end PS


section PS2

variable {p : ℕ} [Fact p.Prime]

noncomputable def sigmaSL (p : ℕ) [Fact p.Prime] :
    Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)) →*
      Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)) :=
  Matrix.SpecialLinearGroup.map (PowerSeries.evalNegHom (A := ZMod p))

noncomputable def GG (p : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))) :=
  Gamma1 p ⊓ MonoidHom.eqLocus (sigmaSL p) (MonoidHom.id _)

lemma xe_mem_GG (a : PowerSeries (ZMod p)) (h0 : PowerSeries.constantCoeff a = 0)
    (hσ : PowerSeries.evalNegHom a = a) : xe a ∈ GG p := by
  constructor
  · show Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff (xe a) = 1
    rw [map_xe, h0, xe_zero]
  · show sigmaSL p (xe a) = xe a
    rw [sigmaSL, map_xe, hσ]

lemma ye_mem_GG (a : PowerSeries (ZMod p)) (h0 : PowerSeries.constantCoeff a = 0)
    (hσ : PowerSeries.evalNegHom a = a) : ye a ∈ GG p := by
  constructor
  · show Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff (ye a) = 1
    rw [map_ye, h0, ye_zero]
  · show sigmaSL p (ye a) = ye a
    rw [sigmaSL, map_ye, hσ]

lemma Pn_GG : Pn (GG p) 2 := by
  intro r hr
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries (ZMod p)) ^ 2 * r) = 0 := by
    simp
  have hσ : PowerSeries.evalNegHom ((PowerSeries.X : PowerSeries (ZMod p)) ^ 2 * r) =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ 2 * r := by
    rw [map_mul, hr]
    have := sigma_X_pow_two_mul (p := p) 1
    rw [mul_one] at this
    rw [this]
  exact ⟨xe_mem_GG _ h0 hσ, ye_mem_GG _ h0 hσ⟩

def Dk {G : Type*} [Group G] (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | k + 1 => ⁅Dk K k, Dk K k⁆

lemma Pn_Dk (hp : p ≠ 2) (k : ℕ) : Pn (Dk (GG p) k) (2 * 3 ^ k) := by
  induction k with
  | zero => simpa [Dk] using Pn_GG (p := p)
  | succ k ih =>
    have := Pn_step hp _ _ (by have := Nat.one_le_pow k 3 (by norm_num); omega) ih
    have e : 3 * (2 * 3 ^ k) = 2 * 3 ^ (k + 1) := by ring
    rw [e] at this
    exact this

lemma Dk_le {G : Type*} [Group G] (K : Subgroup G) (k : ℕ) :
    Dk K k ≤ (derivedSeries K k).map K.subtype := by
  induction k with
  | zero =>
    intro x hx
    exact ⟨⟨x, hx⟩, by simp [derivedSeries_zero], rfl⟩
  | succ k ih =>
    show ⁅Dk K k, Dk K k⁆ ≤ _
    rw [derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

lemma xe_ne_one {a : PowerSeries (ZMod p)} (h : a ≠ 0) : xe a ≠ 1 := by
  intro h1
  apply h
  have := congrFun (congrFun (congrArg Subtype.val h1) 0) 1
  simpa [xe_val] using this

lemma not_solvable_GG (hp : p ≠ 2) : ¬ Group.IsSolvable (GG p) := by
  intro hs
  obtain ⟨n, hn⟩ := hs.solvable
  have h1 := (Pn_Dk hp n 1 (map_one _)).1
  have h2 := Dk_le (GG p) n h1
  rw [hn, Subgroup.map_bot, Subgroup.mem_bot] at h2
  refine xe_ne_one ?_ h2
  rw [mul_one]
  exact pow_ne_zero _ PowerSeries.X_ne_zero

end PS2


section PS3

open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

lemma coeff_sigma (n : ℕ) (f : PowerSeries (ZMod p)) :
    PowerSeries.coeff n (PowerSeries.evalNegHom f) = (-1) ^ n * PowerSeries.coeff n f := by
  simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

lemma cont_sigma501634 : Continuous (PowerSeries.evalNegHom (A := ZMod p)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp only [coeff_sigma]
  exact (continuous_const.mul (PowerSeries.WithPiTopology.continuous_coeff (ZMod p) d)).tendsto x

lemma isClosed_GG : IsClosed ((GG p : Subgroup (Matrix.SpecialLinearGroup (Fin 2)
    (PowerSeries (ZMod p)))) : Set (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) := by
  have h1 : IsClosed ((Gamma1 p : Subgroup (Matrix.SpecialLinearGroup (Fin 2)
      (PowerSeries (ZMod p)))) : Set (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) := by
    have hc : Continuous (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (PowerSeries.constantCoeff (R := ZMod p))) :=
      Continuous.specialLinearGroup_map (PowerSeries.WithPiTopology.continuous_constantCoeff (ZMod p))
    exact isClosed_singleton.preimage hc
  have h2 : IsClosed ((MonoidHom.eqLocus (sigmaSL p) (MonoidHom.id _) : Subgroup
      (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) :
      Set (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) := by
    have hc : Continuous (sigmaSL p) :=
      Continuous.specialLinearGroup_map cont_sigma501634
    exact isClosed_eq hc continuous_id
  exact h1.inter h2

end PS3


section PS4

variable {p : ℕ} [Fact p.Prime]

lemma xe_mul (a b : PowerSeries (ZMod p)) : xe a * xe b = xe (a + b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, xe_val, xe_val, xe_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma xe_neg (a : PowerSeries (ZMod p)) : (xe a)⁻¹ = xe (-a) := by
  rw [inv_eq_iff_mul_eq_one, xe_mul, add_neg_cancel, xe_zero]

lemma xe_mem_Gamma1 (a : PowerSeries (ZMod p)) (h0 : PowerSeries.constantCoeff a = 0) :
    xe a ∈ Gamma1 p := by
  show Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff (xe a) = 1
  rw [map_xe, h0, xe_zero]

lemma odd_coeff_zero (hp : p ≠ 2) (d : PowerSeries (ZMod p)) (hd : PowerSeries.evalNegHom d = d)
    (m : ℕ) (hm : Odd m) : PowerSeries.coeff m d = 0 := by
  have h := congrArg (PowerSeries.coeff m) hd
  rw [coeff_sigma, hm.neg_one_pow] at h
  have h2 : (2 : ZMod p) * PowerSeries.coeff m d = 0 := by linear_combination (-1) * h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (two_ne_zero_zmod hp)
  · exact h3

lemma relIndex_GG (hp : p ≠ 2) : (GG p).relIndex (Gamma1 p) = 0 := by
  by_contra hne
  have : ((GG p).subgroupOf (Gamma1 p)).FiniteIndex := ⟨hne⟩
  have hfin : Finite (↥(Gamma1 p) ⧸ (GG p).subgroupOf (Gamma1 p)) :=
    Subgroup.finite_quotient_of_finiteIndex
  let f : ℕ → ↥(Gamma1 p) ⧸ (GG p).subgroupOf (Gamma1 p) := fun k =>
    QuotientGroup.mk ⟨xe (PowerSeries.X ^ (2 * k + 1)), xe_mem_Gamma1 _ (by simp)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne2
    have hne3 : 2 * i + 1 ≠ 2 * j + 1 := by omega
    have h1 := QuotientGroup.eq.mp hij
    rw [Subgroup.mem_subgroupOf] at h1
    have h2 : xe (PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1) :
        PowerSeries (ZMod p)) ∈ GG p := by
      have : ((⟨xe (PowerSeries.X ^ (2 * i + 1)), xe_mem_Gamma1 _ (by simp)⟩ : ↥(Gamma1 p))⁻¹ *
          ⟨xe (PowerSeries.X ^ (2 * j + 1)), xe_mem_Gamma1 _ (by simp)⟩ : ↥(Gamma1 p)) =
          ⟨xe (PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1)), by
            apply xe_mem_Gamma1; simp⟩ := by
        apply Subtype.ext
        show (xe (PowerSeries.X ^ (2 * i + 1)))⁻¹ * xe (PowerSeries.X ^ (2 * j + 1)) = _
        rw [xe_neg, xe_mul]
        congr 1
        ring
      rw [this] at h1
      exact h1
    have h3 : sigmaSL p (xe (PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1) :
        PowerSeries (ZMod p))) = xe (PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1)) :=
      h2.2
    rw [sigmaSL, map_xe] at h3
    have h4 := congrFun (congrFun (congrArg Subtype.val h3) 0) 1
    simp only [xe_val] at h4
    have h5 : PowerSeries.evalNegHom (PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1) :
        PowerSeries (ZMod p)) = PowerSeries.X ^ (2 * j + 1) - PowerSeries.X ^ (2 * i + 1) := by
      simpa using h4
    have h6 := odd_coeff_zero hp _ h5 (2 * j + 1) ⟨j, rfl⟩
    rw [map_sub, PowerSeries.coeff_X_pow_self, PowerSeries.coeff_X_pow] at h6
    have hji : j ≠ i := fun h => hne2 h.symm
    simp [hji] at h6
  have : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

end PS4


section PS5

variable {p : ℕ} [Fact p.Prime]

abbrev MatR (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p))

def Lev (m : ℕ) (M : MatR p) : Prop := ∀ i j, (PowerSeries.X : PowerSeries (ZMod p)) ^ m ∣ M i j

lemma Lev_mul {a b : ℕ} {M N : MatR p} (hM : Lev a M) (hN : Lev b N) : Lev (a + b) (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => ?_
  rw [pow_add]
  exact mul_dvd_mul (hM i k) (hN k j)

lemma Lev_pow {M : MatR p} (hM : Lev 1 M) (m : ℕ) : Lev m (M ^ m) := by
  induction m with
  | zero =>
    intro i j
    simp
  | succ m ih =>
    rw [pow_succ]
    exact Lev_mul ih hM

lemma Lev_of_mem_Gamma1 {g : Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))}
    (hg : g ∈ Gamma1 p) : Lev 1 ((g : MatR p) - 1) := by
  intro i j
  have hg' : Matrix.SpecialLinearGroup.map PowerSeries.constantCoeff g = 1 := hg
  have h := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)) i j) hg'
  simp only [Matrix.SpecialLinearGroup.map_apply_coe] at h
  rw [pow_one, PowerSeries.X_dvd_iff, Matrix.sub_apply, map_sub]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  rw [h, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp

lemma pow_level {g : Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))}
    (hg : g ∈ Gamma1 p) (k : ℕ) : Lev (p ^ k) (((g : MatR p)) ^ (p ^ k) - 1) := by
  have hM := Lev_of_mem_Gamma1 hg
  have hc : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (f := PowerSeries.C (R := ZMod p)) (PowerSeries.C_injective) p
  have h1 : ((g : MatR p)) ^ (p ^ k) = 1 + ((g : MatR p) - 1) ^ (p ^ k) := by
    have := add_pow_char_pow_of_commute p k (Commute.one_left ((g : MatR p) - 1))
    rw [one_pow] at this
    simpa using this
  rw [h1, add_sub_cancel_left]
  exact Lev_pow hM _

lemma tendsto_pow_GG (g : ↥(GG p)) :
    Filter.Tendsto (fun k : ℕ => g ^ (p ^ k)) Filter.atTop (nhds 1) := by
  have hg : (g : Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))) ∈ Gamma1 p := g.2.1
  have key : Filter.Tendsto (fun k : ℕ => ((g : Matrix.SpecialLinearGroup (Fin 2)
      (PowerSeries (ZMod p))) : MatR p) ^ (p ^ k)) Filter.atTop (nhds (1 : MatR p)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    have hlev := pow_level hg k i j
    have hlt : n < p ^ k := lt_of_le_of_lt hk (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    have h := (PowerSeries.X_pow_dvd_iff.mp hlev) n hlt
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
    exact h.symm
  have key2 : Filter.Tendsto (fun k : ℕ => (g : Matrix.SpecialLinearGroup (Fin 2)
      (PowerSeries (ZMod p))) ^ (p ^ k)) Filter.atTop (nhds 1) := by
    refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.tendsto_nhds_iff).2 ?_
    exact key.congr fun k => (Matrix.SpecialLinearGroup.coe_pow _ _).symm
  exact tendsto_subtype_rng.2 (by simpa using key2)

end PS5

theorem OMA.solution : type_of% @OMA.S_mo_501634.main := by
  intro p _ hp
  refine ⟨GG p, inf_le_left, isClosed_GG, ?_, not_solvable_GG hp, relIndex_GG hp⟩
  intro N _ hN x
  induction x using QuotientGroup.induction_on with
  | H g =>
    have hev := (tendsto_pow_GG g).eventually (hN.mem_nhds N.one_mem)
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
