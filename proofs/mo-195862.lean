import OMAStatements.S_mo_195862

open OMA.S_mo_195862 LaurentPolynomial Finset

namespace NekAux

section Alg

variable {Λ : Type*} [CommRing Λ]

/-- the truncated geometric sum `1 + x + ... + x^(t-1)` -/
def br (x : Λ) (t : ℕ) : Λ := ∑ j ∈ range t, x ^ j

lemma br_succ (x : Λ) (t : ℕ) : br x (t + 1) = br x t + x ^ t := by
  unfold br
  rw [sum_range_succ]

lemma br_succ' (x : Λ) (t : ℕ) : br x (t + 1) = 1 + x * br x t := by
  unfold br
  rw [sum_range_succ', mul_sum]
  simp [pow_succ, mul_comm, add_comm]

lemma br_add (x : Λ) (a b : ℕ) : br x (a + b) = br x a + x ^ a * br x b := by
  unfold br
  rw [sum_range_add, mul_sum]
  simp [pow_add]

lemma br_cross (x : Λ) (a b : ℕ) : (x ^ a - 1) * br x b = (x ^ b - 1) * br x a := by
  have h1 := br_add x a b
  have h2 := br_add x b a
  rw [add_comm b a] at h2
  linear_combination h2 - h1

lemma br_rev (x y : Λ) (hxy : x * y = 1) (p : ℕ) : y * x ^ p * br y p = br x p := by
  induction p with
  | zero => simp [br]
  | succ p ih =>
    rw [br_succ' x, br_succ y]
    have h : x ^ (p + 1) * y ^ (p + 1) = 1 := by rw [← mul_pow, hxy, one_pow]
    linear_combination x * ih + h

lemma br_geom (y : Λ) (m : ℕ) : (1 - y) * br y m = 1 - y ^ m := by
  unfold br
  rw [mul_comm]
  exact geom_sum_mul_neg y m

lemma ite_sum (g : ℕ → Λ) (m p : ℕ) :
    ∑ j ∈ range p, (if j < m then g j else 0) = ∑ j ∈ range (min m p), g j := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, ih]
    by_cases h : m ≤ p
    · rw [if_neg (by omega), add_zero, min_eq_left h, min_eq_left (by omega)]
    · rw [if_pos (by omega), min_eq_right (by omega), min_eq_right (by omega), sum_range_succ]

/-- number of the first `s` rows that are longer than `j` -/
def cnt (m : ℕ → ℕ) (s j : ℕ) : ℕ := ((range s).filter (fun i => j < m i)).card

lemma cnt_zero (m : ℕ → ℕ) (j : ℕ) : cnt m 0 j = 0 := by simp [cnt]

lemma cnt_succ (m : ℕ → ℕ) (s j : ℕ) :
    cnt m (s + 1) j = cnt m s j + if j < m s then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  by_cases h : j < m s
  · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]
    simp

lemma cnt_eq {m : ℕ → ℕ} (hm : Antitone m) {s j : ℕ} (h : j < m s) : cnt m s j = s := by
  unfold cnt
  rw [filter_true_of_mem, card_range]
  intro i hi
  have := hm (le_of_lt (mem_range.mp hi))
  omega

def Sone (x y : Λ) (m : ℕ → ℕ) (s p : ℕ) : Λ :=
  ∑ i ∈ range s, x ^ (i + 1) * y ^ (m i) * br x (min (m i) p)

def Stwo (x y : Λ) (m : ℕ → ℕ) (s p : ℕ) : Λ :=
  ∑ j ∈ range p, x ^ (cnt m s j) * y ^ j

def Fp (x y : Λ) (m : ℕ → ℕ) (s : ℕ) : Λ := ∑ i ∈ range s, x ^ i * br y (m i)

lemma Stwo_succ {m : ℕ → ℕ} (hm : Antitone m) (x y : Λ) (s p : ℕ) :
    Stwo x y m (s + 1) p = Stwo x y m s p + (x - 1) * x ^ s * br y (min (m s) p) := by
  unfold Stwo
  have h : ∀ j ∈ range p, x ^ (cnt m (s + 1) j) * y ^ j =
      x ^ (cnt m s j) * y ^ j + (if j < m s then (x - 1) * x ^ s * y ^ j else 0) := by
    intro j _
    rw [cnt_succ]
    by_cases hj : j < m s
    · rw [if_pos hj, if_pos hj, cnt_eq hm hj]
      ring
    · rw [if_neg hj, if_neg hj]
      ring
  rw [sum_congr rfl h, sum_add_distrib, ite_sum (fun j => (x - 1) * x ^ s * y ^ j) (m s) p]
  unfold br
  rw [mul_sum]

lemma Sone_succ (x y : Λ) (m : ℕ → ℕ) (s p : ℕ) :
    Sone x y m (s + 1) p = Sone x y m s p + x ^ (s + 1) * y ^ (m s) * br x (min (m s) p) := by
  unfold Sone
  rw [sum_range_succ]

lemma Fp_succ (x y : Λ) (m : ℕ → ℕ) (s : ℕ) :
    Fp x y m (s + 1) = Fp x y m s + x ^ s * br y (m s) := by
  unfold Fp
  rw [sum_range_succ]

lemma key1 (x y : Λ) (hxy : x * y = 1) (m p : ℕ) :
    y * x ^ p * br y (min m p) - y ^ m * br x (min m p) = br x p * (1 - y ^ m) := by
  rcases le_total p m with h | h
  · rw [min_eq_right h, br_rev x y hxy]
    ring
  · rw [min_eq_left h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := br_rev x y hxy m
    have h2 := br_add x m d
    have h3 : y ^ m * x ^ m = 1 := by rw [← mul_pow, mul_comm, hxy, one_pow]
    have h4 := br_cross x d m
    rw [h2]
    have h5 : y * x ^ (m + d) * br y m = x ^ d * br x m := by
      rw [pow_add]
      linear_combination x ^ d * h1
    rw [h5]
    linear_combination (br x d) * h3 + h4

lemma key (x y : Λ) (hxy : x * y = 1) (m p : ℕ) :
    (y - 1) * x * y ^ m * br x (min m p) + y * x ^ p * (x - 1) * br y (min m p) =
      br x p * (x + y - 2) * br y m := by
  have h1 := key1 x y hxy m p
  have h2 := br_geom y m
  linear_combination (y ^ m * br x (min m p) - br x p * br y m) * hxy + (x - 1) * h1
    - br x p * (x - 1) * h2

lemma star (x y : Λ) (hxy : x * y = 1) {m : ℕ → ℕ} (hm : Antitone m) (p s : ℕ) :
    (y - 1) * Sone x y m s p + y * x ^ p * Stwo x y m s p =
      br x p * (1 + Fp x y m s * (x + y - 2)) := by
  induction s with
  | zero =>
    have : Stwo x y m 0 p = br y p := by simp [Stwo, cnt_zero, br]
    rw [this]
    simp [Sone, Fp, br_rev x y hxy p]
  | succ s ih =>
    rw [Sone_succ, Stwo_succ hm, Fp_succ]
    have hk := key x y hxy (m s) p
    linear_combination ih + x ^ s * hk


def Aa (x y : Λ) (m v : ℕ → ℕ) (N r : ℕ) : Λ :=
  ∑ i ∈ range N, ∑ j ∈ range (m i), x ^ (i + 1) * y ^ (m i) * x ^ j * y ^ (cnt v r j)

def Bb (x y : Λ) (m v : ℕ → ℕ) (N r : ℕ) : Λ :=
  ∑ k ∈ range r, ∑ j ∈ range (v k), x ^ (cnt m N j) * x ^ (v k) * y ^ k * y ^ j * y

def Fv (x y : Λ) (v : ℕ → ℕ) (r : ℕ) : Λ := ∑ k ∈ range r, y ^ k * br x (v k)

lemma Aa_succ (x y : Λ) {v : ℕ → ℕ} (hv : Antitone v) (m : ℕ → ℕ) (N r : ℕ) :
    Aa x y m v N (r + 1) = Aa x y m v N r + (y - 1) * y ^ r * Sone x y m N (v r) := by
  unfold Aa Sone
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  have h : ∀ j ∈ range (m i), x ^ (i + 1) * y ^ (m i) * x ^ j * y ^ (cnt v (r + 1) j) =
      x ^ (i + 1) * y ^ (m i) * x ^ j * y ^ (cnt v r j) +
        (if j < v r then (y - 1) * y ^ r * (x ^ (i + 1) * y ^ (m i) * x ^ j) else 0) := by
    intro j _
    rw [cnt_succ]
    by_cases hj : j < v r
    · rw [if_pos hj, if_pos hj, cnt_eq hv hj]
      ring
    · rw [if_neg hj, if_neg hj]
      ring
  rw [sum_congr rfl h, sum_add_distrib,
    ite_sum (fun j => (y - 1) * y ^ r * (x ^ (i + 1) * y ^ (m i) * x ^ j)) (v r) (m i),
    min_comm]
  unfold br
  congr 1
  simp only [mul_sum]

lemma Bb_succ (x y : Λ) (m v : ℕ → ℕ) (N r : ℕ) :
    Bb x y m v N (r + 1) = Bb x y m v N r + y ^ (r + 1) * x ^ (v r) * Stwo x y m N (v r) := by
  unfold Bb Stwo
  rw [sum_range_succ, mul_sum]
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  ring

lemma Fv_succ (x y : Λ) (v : ℕ → ℕ) (r : ℕ) :
    Fv x y v (r + 1) = Fv x y v r + y ^ r * br x (v r) := by
  unfold Fv
  rw [sum_range_succ]

lemma Aa_zero (x y : Λ) (hxy : x * y = 1) (m v : ℕ → ℕ) (N : ℕ) :
    Aa x y m v N 0 = Fp x y m N := by
  unfold Aa Fp
  refine sum_congr rfl (fun i _ => ?_)
  have h := br_rev y x (by rw [mul_comm]; exact hxy) (m i)
  have : ∑ j ∈ range (m i), x ^ (i + 1) * y ^ (m i) * x ^ j * y ^ (cnt v 0 j) =
      x ^ i * (x * y ^ (m i) * br x (m i)) := by
    unfold br
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [cnt_zero]
    ring
  rw [this, h]

lemma main_gen (x y : Λ) (hxy : x * y = 1) {m v : ℕ → ℕ} (hm : Antitone m) (hv : Antitone v)
    (N r : ℕ) :
    Aa x y m v N r + Bb x y m v N r =
      Fp x y m N + Fv x y v r + Fp x y m N * Fv x y v r * (x + y - 2) := by
  induction r with
  | zero =>
    rw [Aa_zero x y hxy]
    simp [Bb, Fv]
  | succ r ih =>
    rw [Aa_succ x y hv, Bb_succ, Fv_succ]
    have hs := star x y hxy hm (v r) N
    linear_combination ih + y ^ r * hs

end Alg

section Bridge

lemma sum_cells {Λ : Type*} [CommRing Λ] (R : YoungDiagram) (g : ℕ × ℕ → Λ) :
    ∑ c ∈ R.cells, g c = ∑ i ∈ range (R.colLen 0), ∑ j ∈ range (R.rowLen i), g (i, j) := by
  have hcells : R.cells = (range (R.colLen 0) ×ˢ range (R.rowLen 0)).filter
      (fun c => c.2 < R.rowLen c.1) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_range, YoungDiagram.mem_cells]
    constructor
    · intro h
      have hj := YoungDiagram.mem_iff_lt_rowLen.mp h
      refine ⟨⟨?_, ?_⟩, hj⟩
      · exact YoungDiagram.mem_iff_lt_colLen.mp (R.up_left_mem le_rfl (Nat.zero_le j) h)
      · exact lt_of_lt_of_le hj (R.rowLen_anti 0 i (Nat.zero_le i))
    · rintro ⟨_, hj⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  rw [hcells, sum_filter, sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [ite_sum (fun j => g (i, j)) (R.rowLen i) (R.rowLen 0),
    min_eq_left (R.rowLen_anti 0 i (Nat.zero_le i))]

lemma cnt_col (R : YoungDiagram) (j : ℕ) : cnt R.rowLen (R.colLen 0) j = R.colLen j := by
  unfold cnt
  have : (range (R.colLen 0)).filter (fun i => j < R.rowLen i) = range (R.colLen j) := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    · intro h
      have hm : (i, j) ∈ R := YoungDiagram.mem_iff_lt_colLen.mpr h
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp (R.up_left_mem le_rfl (Nat.zero_le j) hm),
        YoungDiagram.mem_iff_lt_rowLen.mp hm⟩
  rw [this, card_range]


abbrev Lp : Type := LaurentPolynomial ℤ

lemma xpow (a : ℕ) : (T 1 : Lp) ^ a = T (a : ℤ) := by
  rw [T_pow]
  simp

lemma ypow (a : ℕ) : (T (-1) : Lp) ^ a = T (-(a : ℤ)) := by
  rw [T_pow]
  congr 1
  ring

lemma hxy : (T 1 : Lp) * T (-1) = 1 := by
  rw [← T_add]
  simp [T_zero]

lemma Aa_eq (R₁ R₂ : YoungDiagram) :
    Aa (T 1 : Lp) (T (-1)) R₁.rowLen R₂.rowLen (R₁.colLen 0) (R₂.colLen 0) =
      ∑ c ∈ R₁.cells, (T (-(leg R₂ c + arm R₁ c + 1)) : Lp) := by
  rw [sum_cells R₁ (fun c => (T (-(leg R₂ c + arm R₁ c + 1)) : Lp))]
  unfold Aa
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [cnt_col, xpow, ypow, xpow, ypow, ← T_add, ← T_add, ← T_add]
  congr 1
  simp only [leg, arm]
  push_cast
  ring

lemma Bb_eq (R₁ R₂ : YoungDiagram) :
    Bb (T 1 : Lp) (T (-1)) R₁.rowLen R₂.rowLen (R₁.colLen 0) (R₂.colLen 0) =
      ∑ c ∈ R₂.cells, (T (leg R₁ c + arm R₂ c + 1) : Lp) := by
  rw [sum_cells R₂ (fun c => (T (leg R₁ c + arm R₂ c + 1) : Lp))]
  unfold Bb
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [cnt_col, xpow, xpow, ypow, ypow, ← T_add, ← T_add, ← T_add, ← T_add]
  congr 1
  simp only [leg, arm]
  ring

lemma ch_eq (R : YoungDiagram) :
    ch R = ∑ i ∈ range (R.colLen 0), ∑ j ∈ range (R.rowLen i), (T ((j : ℤ) - i) : Lp) := by
  unfold ch
  rw [sum_cells R (fun c => (T ((c.2 : ℤ) - c.1) : Lp))]

lemma Fp_eq (R : YoungDiagram) :
    Fp (T 1 : Lp) (T (-1)) R.rowLen (R.colLen 0) = ch R.transpose := by
  have h : ch R.transpose = ∑ c ∈ R.cells, (T ((c.1 : ℤ) - c.2) : Lp) := by
    unfold ch
    simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, sum_map]
    rfl
  rw [h, sum_cells R (fun c => (T ((c.1 : ℤ) - c.2) : Lp))]
  unfold Fp br
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [xpow, ypow, ← T_add]
  congr 1

lemma Fv_eq (R : YoungDiagram) :
    Fv (T 1 : Lp) (T (-1)) R.rowLen (R.colLen 0) = ch R := by
  rw [ch_eq]
  unfold Fv br
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [xpow, ypow, ← T_add]
  congr 1
  ring

lemma core (R₁ R₂ : YoungDiagram) :
    ∑ c ∈ R₁.cells, (T (-(leg R₂ c + arm R₁ c + 1)) : Lp) +
      ∑ c ∈ R₂.cells, (T (leg R₁ c + arm R₂ c + 1) : Lp) =
    ch R₁.transpose + ch R₂ + ch R₁.transpose * ch R₂ * (T 1 + T (-1) - 2) := by
  rw [← Aa_eq, ← Bb_eq, ← Fp_eq, ← Fv_eq]
  exact main_gen (T 1 : Lp) (T (-1)) hxy (fun a b h => R₁.rowLen_anti a b h)
    (fun a b h => R₂.rowLen_anti a b h) _ _


lemma coeff_sum_T {α : Type*} (s : Finset α) (e : α → ℤ) (k : ℤ) :
    (∑ c ∈ s, (T (e c) : Lp)).coeff k = ((s.filter (fun c => e c = k)).card : ℤ) := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [T_apply]
  rw [Finset.sum_boole]

lemma support_sub {α : Type*} (s : Finset α) (e : α → ℤ) (g : ℤ → ℝ) :
    Function.mulSupport (fun k : ℤ => g k ^ (s.filter (fun c => e c = k)).card) ⊆
      ((s.image e : Finset ℤ) : Set ℤ) := by
  intro k hk
  by_contra h
  apply hk
  have : s.filter (fun c => e c = k) = ∅ := by
    rw [filter_eq_empty_iff]
    intro c hc hck
    exact h (by simpa [hck] using mem_image_of_mem e hc)
  simp [this]

lemma finprod_form {α : Type*} (s : Finset α) (e : α → ℤ) (g : ℤ → ℝ) :
    ∏ c ∈ s, g (e c) = ∏ᶠ k : ℤ, g k ^ (s.filter (fun c => e c = k)).card := by
  classical
  rw [prod_comp]
  symm
  exact finprod_eq_prod_of_mulSupport_subset _ (support_sub s e g)

end Bridge

theorem final_main : ∀ (R₁ R₂ : YoungDiagram) (b : ℝ),
    (∏ s ∈ R₁.cells, (1 - b * ((leg R₂ s + arm R₁ s + 1 : ℤ) : ℝ))⁻¹) *
      (∏ s ∈ R₂.cells, (1 + b * ((leg R₁ s + arm R₂ s + 1 : ℤ) : ℝ))⁻¹) =
    ∏ᶠ k : ℤ, (1 + b * (k : ℝ)) ^ (-(Ck R₁.transpose R₂ k)) := by
  intro R₁ R₂ b
  classical
  have h1 : ∏ s ∈ R₁.cells, (1 - b * ((leg R₂ s + arm R₁ s + 1 : ℤ) : ℝ))⁻¹ =
      ∏ᶠ k : ℤ, ((1 + b * (k : ℝ))⁻¹) ^
        (R₁.cells.filter (fun s => -(leg R₂ s + arm R₁ s + 1) = k)).card := by
    calc _ = ∏ s ∈ R₁.cells, (fun k : ℤ => (1 + b * (k : ℝ))⁻¹)
            (-(leg R₂ s + arm R₁ s + 1)) := by
          refine prod_congr rfl (fun s _ => ?_)
          push_cast
          ring_nf
      _ = _ := finprod_form R₁.cells (fun s => -(leg R₂ s + arm R₁ s + 1))
            (fun k : ℤ => (1 + b * (k : ℝ))⁻¹)
  have h2 : ∏ s ∈ R₂.cells, (1 + b * ((leg R₁ s + arm R₂ s + 1 : ℤ) : ℝ))⁻¹ =
      ∏ᶠ k : ℤ, ((1 + b * (k : ℝ))⁻¹) ^
        (R₂.cells.filter (fun s => leg R₁ s + arm R₂ s + 1 = k)).card :=
    finprod_form R₂.cells (fun s => leg R₁ s + arm R₂ s + 1) (fun k : ℤ => (1 + b * (k : ℝ))⁻¹)
  rw [h1, h2, ← finprod_mul_distrib
      ((Set.Finite.subset (R₁.cells.image _).finite_toSet (support_sub _ _ _)))
      ((Set.Finite.subset (R₂.cells.image _).finite_toSet (support_sub _ _ _)))]
  refine finprod_congr (fun k => ?_)
  have hC : Ck R₁.transpose R₂ k =
      ((R₁.cells.filter (fun s => -(leg R₂ s + arm R₁ s + 1) = k)).card : ℤ) +
      ((R₂.cells.filter (fun s => leg R₁ s + arm R₂ s + 1 = k)).card : ℤ) := by
    unfold Ck
    rw [← core, ← coeff_sum_T, ← coeff_sum_T]
    simp
  rw [hC, ← Nat.cast_add, zpow_neg, zpow_natCast, pow_add, mul_inv, inv_pow, inv_pow]

end NekAux

theorem OMA.solution : type_of% @OMA.S_mo_195862.main := by
  exact NekAux.final_main
