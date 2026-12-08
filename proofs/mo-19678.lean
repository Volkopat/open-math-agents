import OMAStatements.S_mo_19678

open OMA.S_mo_19678

namespace MO19678

def EventuallyConstant (f : ℕ → ℚ) : Prop :=
  ∃ c N, ∀ n, N ≤ n → f n = c

def seqRing : Subring (ℕ → ℚ) where
  carrier := {f | EventuallyConstant f}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨a, na, ha⟩ := hf
    obtain ⟨b, nb, hb⟩ := hg
    refine ⟨a + b, max na nb, ?_⟩
    intro n hn
    have hna : na ≤ n := le_trans (le_max_left _ _) hn
    have hnb : nb ≤ n := le_trans (le_max_right _ _) hn
    change f n + g n = a + b
    rw [ha n hna, hb n hnb]
  neg_mem' := by
    intro f hf
    obtain ⟨a, na, ha⟩ := hf
    refine ⟨-a, na, ?_⟩
    intro n hn
    change -f n = -a
    rw [ha n hn]
  mul_mem' := by
    intro f g hf hg
    obtain ⟨a, na, ha⟩ := hf
    obtain ⟨b, nb, hb⟩ := hg
    refine ⟨a * b, max na nb, ?_⟩
    intro n hn
    have hna : na ≤ n := le_trans (le_max_left _ _) hn
    have hnb : nb ≤ n := le_trans (le_max_right _ _) hn
    change f n * g n = a * b
    rw [ha n hna, hb n hnb]

abbrev R : Type := ↥seqRing

def const (q : ℚ) : R :=
  ⟨fun _ => q, by exact ⟨q, 0, fun _ _ => rfl⟩⟩

def e (n : ℕ) : R :=
  ⟨fun m => if m = n then 1 else 0, by
    refine ⟨0, n + 1, ?_⟩
    intro m hm
    have hmn : m ≠ n := by omega
    simp [hmn]⟩

def eval (n : ℕ) : R →+* ℚ where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_const (n : ℕ) (q : ℚ) : eval n (const q) = q := rfl

def P (n : ℕ) : PrimeSpectrum R where
  asIdeal := RingHom.ker (eval n)
  isPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have hone : (1 : R) ∈ RingHom.ker (eval n) :=
        (Ideal.eq_top_iff_one _).mp htop
      change eval n 1 = 0 at hone
      norm_num [eval] at hone
    · intro x y hxy
      change eval n (x * y) = 0 at hxy
      have hxy' : eval n x * eval n y = 0 := by
        rw [← map_mul]
        exact hxy
      change eval n x = 0 ∨ eval n y = 0
      exact mul_eq_zero.mp hxy'

lemma mem_P_iff (n : ℕ) (x : R) : x ∈ (P n).asIdeal ↔ eval n x = 0 := Iff.rfl

lemma e_not_mem_P (n : ℕ) : e n ∉ (P n).asIdeal := by
  rw [mem_P_iff]
  simp [eval, e]

lemma P_inj {m n : ℕ} (h : P m = P n) : m = n := by
  by_contra hmn
  have he : e n ∈ (P m).asIdeal := by
    rw [mem_P_iff]
    simp [eval, e, hmn]
  rw [h] at he
  exact e_not_mem_P n he

def idealI : Ideal R := Ideal.span (Set.range e)

lemma P_mem_U (n : ℕ) : P n ∈ U idealI := by
  intro hle
  apply e_not_mem_P n
  apply hle
  exact Ideal.subset_span ⟨n, rfl⟩

lemma mul_e (n : ℕ) (x : R) :
    x * e n = const (eval n x) * e n := by
  ext m
  by_cases h : m = n
  · subst m
    simp [eval, e, const]
  · simp [eval, e, const, h]

lemma eq_P_of_e_not_mem {p : PrimeSpectrum R} {n : ℕ}
    (hn : e n ∉ p.asIdeal) : p = P n := by
  classical
  apply PrimeSpectrum.ext
  ext x
  constructor
  · intro hx
    rw [mem_P_iff]
    by_contra hq
    have hprod : x * e n ∈ p.asIdeal := by
      rw [mul_comm]
      exact p.asIdeal.mul_mem_left _ hx
    rw [mul_e n x] at hprod
    have hc : const (eval n x) ∈ p.asIdeal :=
      (p.isPrime.mem_or_mem hprod).resolve_right hn
    have hprod' : const ((eval n x)⁻¹) * const (eval n x) ∈ p.asIdeal :=
      p.asIdeal.mul_mem_left _ hc
    have heq : const ((eval n x)⁻¹) * const (eval n x) = 1 := by
      ext m
      simp [const, hq]
    rw [heq] at hprod'
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hprod')
  · intro hx
    rw [mem_P_iff] at hx
    have hprod : x * e n ∈ p.asIdeal := by
      rw [mul_e n x, hx]
      have hzero : const (0 : ℚ) = 0 := by
        ext m
        rfl
      rw [hzero, zero_mul]
      exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem hprod).resolve_right hn

lemma mem_U_iff (p : PrimeSpectrum R) : p ∈ U idealI ↔ ∃ n, p = P n := by
  classical
  constructor
  · intro hp
    by_cases h : ∀ n, e n ∈ p.asIdeal
    · exfalso
      apply hp
      refine Ideal.span_le.2 ?_
      rintro x ⟨n, rfl⟩
      exact h n
    · simp only [not_forall] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, eq_P_of_e_not_mem hn⟩
  · rintro ⟨n, rfl⟩
    exact P_mem_U n

lemma basicOpen_e (n : ℕ) :
    (PrimeSpectrum.basicOpen (e n) : Set (PrimeSpectrum R)) = {P n} := by
  classical
  ext p
  constructor
  · intro hp
    change e n ∉ p.asIdeal at hp
    have hpU : p ∈ U idealI := by
      intro hle
      exact hp (hle (Ideal.subset_span ⟨n, rfl⟩))
    obtain ⟨m, rfl⟩ := (mem_U_iff p).mp hpU
    have hmn : m = n := by
      by_contra hmn
      apply hp
      rw [mem_P_iff]
      simp [eval, e, hmn]
    subst m
    simp
  · intro hp
    have hp' : p = P n := by simpa using hp
    subst p
    change e n ∉ (P n).asIdeal
    exact e_not_mem_P n

noncomputable def sigma (p : PrimeSpectrum R) :
    Localization.AtPrime p.asIdeal := by
  classical
  exact if h : ∃ n : ℕ, p = P n then
    algebraMap R (Localization.AtPrime p.asIdeal)
      (const ((Classical.choose h : ℕ) : ℚ))
  else 0

lemma sigma_P (n : ℕ) :
    sigma (P n) =
      algebraMap R (Localization.AtPrime (P n).asIdeal) (const (n : ℚ)) := by
  classical
  unfold sigma
  split
  next h =>
    have hm : Classical.choose h = n :=
      (P_inj (Classical.choose_spec h)).symm
    rw [hm]
  next h =>
    exact (h ⟨n, rfl⟩).elim

noncomputable def locEval (n : ℕ) :
    Localization.AtPrime (P n).asIdeal →+* ℚ :=
  IsLocalization.lift (M := (P n).asIdeal.primeCompl) (g := eval n) (by
    intro y
    rw [isUnit_iff_ne_zero]
    intro hzero
    exact y.2 ((mem_P_iff n (y : R)).2 hzero))

lemma locEval_algebraMap (n : ℕ) (x : R) :
    locEval n (algebraMap R (Localization.AtPrime (P n).asIdeal) x) = eval n x := by
  unfold locEval
  apply IsLocalization.lift_eq

lemma sigma_regular : IsRegularOn (U idealI) sigma := by
  intro p hp
  obtain ⟨n, rfl⟩ := (mem_U_iff p).mp hp
  refine ⟨PrimeSpectrum.basicOpen (e n),
    PrimeSpectrum.isOpen_basicOpen, ?_, ?_, ?_⟩
  · change e n ∉ (P n).asIdeal
    exact e_not_mem_P n
  · rw [basicOpen_e n]
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    exact P_mem_U n
  · refine ⟨const (n : ℚ), 1, ?_⟩
    intro q hq
    have hqmem : q ∈ ({P n} : Set (PrimeSpectrum R)) := by
      rw [← basicOpen_e n]
      exact hq
    have hq' : q = P n := Set.mem_singleton_iff.mp hqmem
    subst q
    constructor
    · intro hone
      exact (P n).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hone)
    · rw [sigma_P]
      simp

end MO19678

open MO19678

theorem OMA.solution : type_of% @OMA.S_mo_19678.main := by
  intro h
  obtain ⟨a, s, hs, hsec⟩ := h R idealI sigma sigma_regular
  have hs' : ∀ p ∈ U idealI, s ∉ p.asIdeal := hs
  have hs_ne (n : ℕ) : eval n s ≠ 0 := by
    intro hzero
    have hsn : s ∈ (P n).asIdeal := (mem_P_iff n s).2 hzero
    exact hs' (P n) (P_mem_U n) hsn
  have hfrac (n : ℕ) : eval n s * (n : ℚ) = eval n a := by
    have hmap := congrArg (locEval n) (hsec (P n) (P_mem_U n))
    simpa only [map_mul, sigma_P, locEval_algebraMap, eval_const] using hmap
  have ha : EventuallyConstant a.1 := a.2
  have hs_evt : EventuallyConstant s.1 := s.2
  obtain ⟨A, Na, hA⟩ := ha
  obtain ⟨S, Ns, hS⟩ := hs_evt
  let N := max Na Ns
  have hNaN : Na ≤ N := le_max_left _ _
  have hNsN : Ns ≤ N := le_max_right _ _
  have hNaN1 : Na ≤ N + 1 := le_trans hNaN (Nat.le_succ N)
  have hNsN1 : Ns ≤ N + 1 := le_trans hNsN (Nat.le_succ N)
  have heqN : S * (N : ℚ) = A := by
    have hval := hfrac N
    change s.1 N * (N : ℚ) = a.1 N at hval
    rw [hA N hNaN, hS N hNsN] at hval
    exact hval
  have heqN1 : S * ((N + 1 : ℕ) : ℚ) = A := by
    have hval := hfrac (N + 1)
    change s.1 (N + 1) * ((N + 1 : ℕ) : ℚ) = a.1 (N + 1) at hval
    rw [hA (N + 1) hNaN1, hS (N + 1) hNsN1] at hval
    exact hval
  have hNcast : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by
    norm_num
  rw [hNcast] at heqN1
  have hS0 : S = 0 := by
    nlinarith [heqN, heqN1]
  have hSN : eval N s = S := hS N hNsN
  exact hs_ne N (hSN.trans hS0)
