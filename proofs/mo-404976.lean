import OMAStatements.S_mo_404976

open OMA.S_mo_404976

namespace CoxGeo

lemma S_eval (φ : ℝ) (n : ℤ) :
    (Polynomial.Chebyshev.S ℝ n).eval (2 * Real.cos φ) * Real.sin φ = Real.sin ((n + 1) * φ) := by
  have h := Polynomial.Chebyshev.S_comp_two_mul_X (R := ℝ) n
  have h2 := congrArg (Polynomial.eval (Real.cos φ)) h
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at h2
  rw [h2]
  exact Polynomial.Chebyshev.U_real_cos φ n

lemma refl_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V] {x y : V} {f g : Module.Dual ℝ V}
    (hf : f x = 2) (hg : g y = 2) (m : ℕ) (hm : 2 ≤ m)
    (hfy : f y = -2 * Real.cos (Real.pi / m)) (hgx : g x = -2 * Real.cos (Real.pi / m)) :
    (Module.reflection hf * Module.reflection hg) ^ m = 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have hm2 : m = 2 := by omega
    subst hm2
    have hc : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by simp
    rw [hc] at hfy hgx
    ext z
    simp [pow_two, Module.reflection_apply, hf, hg, hfy, hgx]
    try module
  · have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 2 * (Real.pi / m) := ⟨_, rfl⟩
    have hφ0 : 0 < φ := by rw [hφ]; positivity
    have hφ1 : φ < Real.pi := by
      rw [hφ, ← mul_div_assoc, div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ1
    ext z
    rw [LinearEquiv.coe_one, id_eq]
    rw [Module.reflection_mul_reflection_pow_apply hf hg m z (2 * Real.cos φ)
      (by rw [hfy, hgx, hφ, Real.cos_two_mul]; ring)]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
    · have hk2 : 2 ≤ k := by omega
      have e1 : ((m : ℤ) - 2) / 2 = (k : ℤ) - 1 := by omega
      have e2 : ((m : ℤ) - 1) / 2 = (k : ℤ) - 1 := by omega
      rw [e1, e2]
      have hS : (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos φ) = 0 := by
        have h := S_eval φ ((k : ℤ) - 1)
        have hk' : (k : ℝ) * φ = Real.pi := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          rw [hφ, hk]; push_cast; field_simp
        have h5 : ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * φ = Real.pi := by push_cast; linarith [hk']
        rw [h5, Real.sin_pi] at h
        exact (mul_eq_zero.mp h).resolve_right hsin.ne'
      rw [hS]
      simp
    · have hk1 : 1 ≤ k := by omega
      have e1 : ((m : ℤ) - 2) / 2 = (k : ℤ) - 1 := by omega
      have e2 : ((m : ℤ) - 1) / 2 = (k : ℤ) := by omega
      have e3 : ((m : ℤ) - 3) / 2 = (k : ℤ) - 1 := by omega
      have e4 : (m : ℤ) / 2 = (k : ℤ) := by omega
      rw [e1, e2, e3, e4]
      have hS : (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (2 * Real.cos φ)
          + (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos φ) = 0 := by
        have h1 := S_eval φ (k : ℤ)
        have h2 := S_eval φ ((k : ℤ) - 1)
        have hkφ : ((k : ℝ) + 1) * φ = 2 * Real.pi - (k : ℝ) * φ := by
          rw [hφ, hk]; push_cast; field_simp; ring
        have hsum : ((Polynomial.Chebyshev.S ℝ (k : ℤ)).eval (2 * Real.cos φ)
            + (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos φ)) * Real.sin φ = 0 := by
          rw [add_mul, h1, h2]
          push_cast
          have h6 : ((k : ℝ) - 1 + 1) * φ = (k : ℝ) * φ := by ring
          rw [h6, hkφ, Real.sin_two_pi_sub]
          ring
        exact (mul_eq_zero.mp hsum).resolve_right hsin.ne'
      rw [hS]
      simp

section Rep

variable {B : Type} (M : CoxeterMatrix B)

noncomputable def gram (i j : B) : ℝ := -Real.cos (Real.pi / (M i j : ℝ))

lemma gram_symm (i j : B) : gram M i j = gram M j i := by
  simp only [gram, M.symmetric i j]

lemma gram_self (i : B) : gram M i i = 1 := by
  simp [gram]

noncomputable def fl (i : B) : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (gram M i)

noncomputable def bf : (B →₀ ℝ) →ₗ[ℝ] Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fl M)

noncomputable def eV (i : B) : B →₀ ℝ := Finsupp.single i 1

lemma bf_e (i : B) : bf M (eV i) = fl M i := by simp [bf, eV]

lemma fl_e (i j : B) : fl M i (eV j) = gram M i j := by simp [fl, eV]

lemma bf_e_e (i j : B) : bf M (eV i) (eV j) = gram M i j := by rw [bf_e, fl_e]

lemma bf_self (i : B) : bf M (eV i) (eV i) = 1 := by rw [bf_e_e, gram_self]

lemma single_eq (i : B) (c : ℝ) : (Finsupp.single i c : B →₀ ℝ) = c • eV i := by simp [eV]

lemma bf_symm (x y : B →₀ ℝ) : bf M x y = bf M y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb] at *
    | single j d =>
      rw [single_eq, single_eq]
      simp [bf_e_e, gram_symm M i j]
      ring

noncomputable def sig (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  Module.reflection (x := eV i) (f := (2 : ℝ) • bf M (eV i)) (by simp [bf_self])

lemma sig_apply (i : B) (x : B →₀ ℝ) : sig M i x = x - (2 * bf M (eV i) x) • eV i := by
  simp [sig, Module.reflection_apply]

lemma sig_pow (i j : B) : (sig M i * sig M j) ^ (M i j) = 1 := by
  by_cases h0 : M i j = 0
  · rw [h0, pow_zero]
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    refine LinearEquiv.ext fun x => ?_
    exact Module.involutive_reflection (R := ℝ) (x := eV i) (f := (2 : ℝ) • bf M (eV i))
      (by simp [bf_self]) x
  · have h2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
    refine refl_pow_eq_one (x := eV i) (y := eV j) (f := (2 : ℝ) • bf M (eV i))
      (g := (2 : ℝ) • bf M (eV j)) (by simp [bf_self]) (by simp [bf_self]) (M i j) h2 ?_ ?_
    · simp [bf_e_e, gram]
    · simp [bf_e_e, gram, M.symmetric j i]

end Rep

section Rep2

open CoxeterSystem

variable {B : Type} (M : CoxeterMatrix B) {W : Type} [Group W] (cs : CoxeterSystem M W)

noncomputable def rho : W →* ((B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) :=
  cs.lift ⟨sig M, fun i j => sig_pow M i j⟩

lemma rho_simple (i : B) : rho M cs (cs.simple i) = sig M i :=
  cs.lift_apply_simple (f := sig M) (fun i j => sig_pow M i j) i

lemma sig_inv (i : B) (x y : B →₀ ℝ) : bf M (sig M i x) (sig M i y) = bf M x y := by
  rw [sig_apply, sig_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, bf_self]
  rw [bf_symm M x (eV i)]
  ring

lemma rho_inv (w : W) (x y : B →₀ ℝ) : bf M (rho M cs w x) (rho M cs w y) = bf M x y := by
  refine cs.simple_induction (p := fun w => ∀ x y, bf M (rho M cs w x) (rho M cs w y) = bf M x y)
    w ?_ ?_ ?_ x y
  · intro i x y; rw [rho_simple]; exact sig_inv M i x y
  · intro x y; simp
  · intro a b ha hb x y
    simp only [map_mul, LinearEquiv.mul_apply]
    rw [ha, hb]

lemma rho_root_self (w : W) (i : B) : bf M (rho M cs w (eV i)) (rho M cs w (eV i)) = 1 := by
  rw [rho_inv, bf_self]

lemma rho_conj (h : W) (i : B) (x : B →₀ ℝ) :
    rho M cs (h * cs.simple i * h⁻¹) x
      = x - (2 * bf M (rho M cs h (eV i)) x) • rho M cs h (eV i) := by
  rw [map_mul, map_mul, rho_simple, LinearEquiv.mul_apply, LinearEquiv.mul_apply, map_inv,
    sig_apply, map_sub, map_smul]
  have h1 : rho M cs h ((rho M cs h)⁻¹ x) = x := by simp
  rw [h1]
  have h2 : bf M (eV i) ((rho M cs h)⁻¹ x) = bf M (rho M cs h (eV i)) x := by
    rw [← rho_inv M cs h (eV i) ((rho M cs h)⁻¹ x), h1]
  rw [h2]

noncomputable def uu (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * uu c (n + 1) - uu c n

lemma uu_sin (θ : ℝ) (n : ℕ) : uu (Real.cos θ) n * Real.sin θ = Real.sin (n * θ) := by
  have key : ∀ n : ℕ, uu (Real.cos θ) n * Real.sin θ = Real.sin (n * θ) ∧
      uu (Real.cos θ) (n + 1) * Real.sin θ = Real.sin (((n : ℝ) + 1) * θ) := by
    intro n
    induction n with
    | zero => simp [uu]
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have h : uu (Real.cos θ) (n + 2)
          = 2 * Real.cos θ * uu (Real.cos θ) (n + 1) - uu (Real.cos θ) n := rfl
      have ha := Real.sin_add (((n : ℝ) + 1) * θ) θ
      have hb := Real.sin_sub (((n : ℝ) + 1) * θ) θ
      have e1 : ((n : ℝ) + 1) * θ + θ = (((n + 1 : ℕ) : ℝ) + 1) * θ := by push_cast; ring
      have e2 : ((n : ℝ) + 1) * θ - θ = n * θ := by ring
      rw [e1] at ha
      rw [e2] at hb
      rw [h]
      have h3 := ih.1
      have h4 := ih.2
      linear_combination (2 * Real.cos θ) * h4 - h3 - ha - hb
  exact (key n).1

lemma uu_one (n : ℕ) : uu 1 n = n := by
  have key : ∀ n : ℕ, uu 1 n = n ∧ uu 1 (n + 1) = ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp [uu]
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have h : uu 1 (n + 2) = 2 * 1 * uu 1 (n + 1) - uu 1 n := rfl
      rw [h, ih.1, ih.2]
      push_cast
      ring
  exact (key n).1

lemma uu_nonneg (m n : ℕ) (hm : m = 0 ∨ 2 ≤ m) (hn : m = 0 ∨ n ≤ m) :
    0 ≤ uu (Real.cos (Real.pi / m)) n := by
  rcases hm with rfl | hm
  · simp [uu_one]
  · have hn' : n ≤ m := hn.resolve_left (by omega)
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by linarith
    have hθ0 : 0 < Real.pi / m := by positivity
    have hθ1 : Real.pi / m < Real.pi := by
      rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin (Real.pi / m) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have h := uu_sin (Real.pi / m) n
    have hnr : (n : ℝ) ≤ m := by exact_mod_cast hn'
    have hnn : 0 ≤ Real.sin (n * (Real.pi / m)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · rw [← mul_div_assoc, div_le_iff₀ hmpos]; nlinarith [Real.pi_pos]
    rw [← h] at hnn
    exact (mul_nonneg_iff_of_pos_right hsin).mp hnn

lemma uu_pos (m n : ℕ) (hm : m = 0 ∨ 2 ≤ m) (hn1 : 1 ≤ n) (hn : m = 0 ∨ n < m) :
    0 < uu (Real.cos (Real.pi / m)) n := by
  rcases hm with rfl | hm
  · simp [uu_one]; omega
  · have hn' : n < m := hn.resolve_left (by omega)
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by linarith
    have hθ0 : 0 < Real.pi / m := by positivity
    have hθ1 : Real.pi / m < Real.pi := by
      rw [div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin (Real.pi / m) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
    have h := uu_sin (Real.pi / m) n
    have hnr : (n : ℝ) < m := by exact_mod_cast hn'
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnn : 0 < Real.sin (n * (Real.pi / m)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [← mul_div_assoc, div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos]
    rw [← h] at hnn
    exact (mul_pos_iff_of_pos_right hsin).mp hnn

lemma dihedral_formula (i j : B) (k : ℕ) :
    rho M cs (cs.wordProd (alternatingWord i j k)) (eV i) =
      (if Even k then uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 1)
        else uu (Real.cos (Real.pi / (M i j : ℝ))) k) • eV i
      + (if Even k then uu (Real.cos (Real.pi / (M i j : ℝ))) k
        else uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 1)) • eV j := by
  induction k with
  | zero => simp [alternatingWord, uu]
  | succ k ih =>
    rw [alternatingWord_succ', cs.wordProd_cons, map_mul, LinearEquiv.mul_apply]
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk', if_true, if_false] at ih ⊢
      rw [rho_simple, ih, sig_apply]
      simp only [map_add, map_smul, smul_eq_mul, bf_e_e, gram_self, gram_symm M j i]
      have h : uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 2)
          = 2 * Real.cos (Real.pi / (M i j : ℝ)) * uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 1)
            - uu (Real.cos (Real.pi / (M i j : ℝ))) k := rfl
      rw [h]
      simp only [gram]
      module
    · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk', if_true, if_false] at ih ⊢
      rw [rho_simple, ih, sig_apply]
      simp only [map_add, map_smul, smul_eq_mul, bf_e_e, gram_self]
      have h : uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 2)
          = 2 * Real.cos (Real.pi / (M i j : ℝ)) * uu (Real.cos (Real.pi / (M i j : ℝ))) (k + 1)
            - uu (Real.cos (Real.pi / (M i j : ℝ))) k := rfl
      rw [h]
      simp only [gram]
      module

end Rep2

section Pos

open CoxeterSystem

variable {B : Type} (M : CoxeterMatrix B) {W : Type} [Group W] (cs : CoxeterSystem M W)

def Pos (x : B →₀ ℝ) : Prop := x ≠ 0 ∧ ∀ i, 0 ≤ x i

lemma pos_comb {x y : B →₀ ℝ} (hx : Pos x) (hy : Pos y) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hab : α ≠ 0 ∨ β ≠ 0) : Pos (α • x + β • y) := by
  refine ⟨?_, fun c => ?_⟩
  · rcases hab with h | h
    · obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hx.1
      intro h0
      have h1 := congrArg (fun f => f c) h0
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      have h2 := hx.2 c
      have h3 := hy.2 c
      have h4 : 0 < x c := lt_of_le_of_ne h2 (by simpa using hc.symm)
      have h5 : 0 < α := lt_of_le_of_ne ha h.symm
      nlinarith [mul_nonneg hb h3]
    · obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp hy.1
      intro h0
      have h1 := congrArg (fun f => f c) h0
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      have h2 := hx.2 c
      have h3 := hy.2 c
      have h4 : 0 < y c := lt_of_le_of_ne h3 (by simpa using hc.symm)
      have h5 : 0 < β := lt_of_le_of_ne hb h.symm
      nlinarith [mul_nonneg ha h2]
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2 c)) (mul_nonneg hb (hy.2 c))

lemma alt_of_reduced : ∀ (n : ℕ) (p q : B) (a : List B), a.length = n → cs.IsReduced a →
    (∀ x ∈ a, x = p ∨ x = q) → (a = [] ∨ a.getLast? = some q) → a = alternatingWord p q n := by
  intro n
  induction n with
  | zero =>
    intro p q a ha _ _ _
    rw [List.length_eq_zero_iff] at ha
    rw [ha]; rfl
  | succ n ih =>
    intro p q a ha hred hlet hlast
    rcases List.eq_nil_or_concat a with rfl | ⟨a', z, rfl⟩
    · simp at ha
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at ha
      simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton] at hlast
      have hxq : z = q := by
        rcases hlast with h | h
        · simp at h
        · simpa using h
      rw [hxq] at hred hlet
      have hred' : cs.IsReduced a' := by
        have h1 : cs.length (cs.wordProd (a' ++ [q])) = n + 1 := by
          have := hred.eq
          simpa [ha] using this
        rw [cs.wordProd_append, cs.wordProd_singleton] at h1
        have h2 := cs.length_mul_le (cs.wordProd a') (cs.simple q)
        rw [cs.length_simple] at h2
        have h3 := cs.length_wordProd_le a'
        have h4 : a'.length = n := by omega
        unfold CoxeterSystem.IsReduced
        omega
      have hlet' : ∀ y ∈ a', y = q ∨ y = p := by
        intro y hy
        rcases hlet y (by simp [hy]) with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hlast' : a' = [] ∨ a'.getLast? = some p := by
        rcases List.eq_nil_or_concat a' with h | ⟨a'', y, rfl⟩
        · exact Or.inl h
        · right
          simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton]
          have hy : y = p ∨ y = q := hlet y (by simp)
          rcases hy with hy | hy
          · simp [hy]
          · exfalso
            have h1 : cs.wordProd (a'' ++ [y] ++ [q]) = cs.wordProd a'' := by
              rw [← hy, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
                cs.simple_mul_simple_self, mul_one]
            have h2 := hred.eq
            simp only [List.concat_eq_append] at h2
            rw [h1] at h2
            have h3 := cs.length_wordProd_le a''
            simp only [List.length_append, List.length_singleton] at h2 ha
            omega
      have hlen' : a'.length = n := by omega
      have := ih q p a' hlen' hred' hlet' hlast'
      rw [alternatingWord_succ, ← this, hxq]


lemma pos_eV (i : B) : Pos (eV i) := by
  refine ⟨?_, fun c => ?_⟩
  · simp [eV]
  · by_cases h : i = c
    · subst h; simp [eV]
    · simp [eV, h]

lemma sig_self (i : B) : sig M i (eV i) = -eV i := by
  rw [sig_apply, bf_self]
  module

theorem posA : ∀ (n : ℕ) (w : W) (i : B), cs.length w = n →
    cs.length w < cs.length (w * cs.simple i) → Pos (rho M cs w (eV i)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w i hn hlt
    by_cases hw : w = 1
    · subst hw
      have h1 : rho M cs 1 (eV i) = eV i := by simp
      rw [h1]
      exact pos_eV i
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hj' : cs.length (w * cs.simple j) < cs.length w := hj
    have hij : i ≠ j := by
      rintro rfl; omega
    have hbase : w = (w * cs.simple j) * cs.wordProd [j] := by
      rw [cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hbase_len : cs.length w = cs.length (w * cs.simple j) + [j].length := by
      have := cs.length_mul_simple w j
      simp only [List.length_singleton]
      omega
    have hex : ∃ n0, ∃ (v : W) (a : List B), (∀ x ∈ a, x = i ∨ x = j) ∧
        w = v * cs.wordProd a ∧ cs.length w = cs.length v + a.length ∧ cs.length v = n0 :=
      ⟨_, w * cs.simple j, [j], by simp, hbase, hbase_len, rfl⟩
    obtain ⟨v, a, hlet, hwv, hlen, hv⟩ := Nat.find_spec hex
    have hmin : ∀ (v' : W) (a' : List B), (∀ x ∈ a', x = i ∨ x = j) → w = v' * cs.wordProd a' →
        cs.length w = cs.length v' + a'.length → Nat.find hex ≤ cs.length v' :=
      fun v' a' h1 h2 h3 => Nat.find_min' hex ⟨v', a', h1, h2, h3, rfl⟩
    have hvlt : cs.length v < n := by
      have := hmin (w * cs.simple j) [j] (by simp) hbase hbase_len
      omega
    have hdesc : ∀ x, (x = i ∨ x = j) → cs.length v < cs.length (v * cs.simple x) := by
      intro x hx
      by_contra hcon
      have hne := cs.length_mul_simple_ne v x
      have hlt' : cs.length (v * cs.simple x) < cs.length v := by omega
      have h1 : w = (v * cs.simple x) * cs.wordProd (x :: a) := by
        rw [cs.wordProd_cons, mul_assoc, cs.simple_mul_simple_cancel_left]; exact hwv
      have h2 := cs.length_mul_le (v * cs.simple x) (cs.wordProd (x :: a))
      rw [← h1] at h2
      have h3 := cs.length_wordProd_le (x :: a)
      simp only [List.length_cons] at h3
      have h4 : cs.length w = cs.length (v * cs.simple x) + (x :: a).length := by
        simp only [List.length_cons]; omega
      have h5 := hmin (v * cs.simple x) (x :: a)
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact hlet y hy) h1 h4
      omega
    have hpi : Pos (rho M cs v (eV i)) := ih (cs.length v) hvlt v i rfl (hdesc i (Or.inl rfl))
    have hpj : Pos (rho M cs v (eV j)) := ih (cs.length v) hvlt v j rfl (hdesc j (Or.inr rfl))
    have hred : cs.IsReduced a := by
      have h1 := cs.length_mul_le v (cs.wordProd a)
      rw [← hwv] at h1
      have h2 := cs.length_wordProd_le a
      unfold CoxeterSystem.IsReduced; omega
    rcases List.eq_nil_or_concat a with rfl | ⟨a', x, rfl⟩
    · have : w = v := by simpa using hwv
      rw [this]; exact hpi
    · simp only [List.concat_eq_append] at hwv hlen hred hlet
      have hx : x = i ∨ x = j := hlet x (by simp)
      have hwx : w * cs.simple x = v * cs.wordProd a' := by
        rw [hwv, cs.wordProd_append, cs.wordProd_singleton, mul_assoc, mul_assoc,
          cs.simple_mul_simple_self, mul_one]
      have hxj : x = j := by
        rcases hx with hx | hx
        · exfalso
          rw [hx] at hwx
          have h1 := cs.length_mul_le v (cs.wordProd a')
          have h2 := cs.length_wordProd_le a'
          simp only [List.length_append, List.length_singleton] at hlen
          rw [hwx] at hlt
          omega
        · exact hx
      rw [hxj] at hwv hlet hred
      have hlet2 : ∀ y ∈ a' ++ [j], y = i ∨ y = j := hlet
      have halt : a' ++ [j] = alternatingWord i j (a'.length + 1) :=
        alt_of_reduced M cs (a'.length + 1) i j (a' ++ [j]) (by simp) hred hlet2
          (Or.inr (by simp))
      have hm : M i j = 0 ∨ 2 ≤ M i j := by
        have := M.off_diagonal i j hij
        omega
      have hkm : M i j = 0 ∨ a'.length + 1 < M i j := by
        by_contra hcon
        push Not at hcon
        have hm0 : M i j ≠ 0 := hcon.1
        have hle : M i j ≤ a'.length + 1 := hcon.2
        rcases hle.lt_or_eq with hlt2 | heq
        · apply cs.not_isReduced_alternatingWord i j hm0 hlt2
          rw [← halt]; exact hred
        · obtain ⟨m', hm'⟩ : ∃ m', M i j = m' + 1 := ⟨M i j - 1, by omega⟩
          have hbr := cs.wordProd_braidWord_eq i j
          simp only [braidWord] at hbr
          rw [M.symmetric j i] at hbr
          have hk : a'.length + 1 = M i j := heq.symm
          rw [hk] at halt
          have hww : w = v * (cs.wordProd (alternatingWord i j m') * cs.simple i) := by
            rw [hwv, halt, hbr, hm', alternatingWord_succ, cs.wordProd_concat]
          have hw2 : w * cs.simple i = v * cs.wordProd (alternatingWord i j m') := by
            rw [hww, mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one]
          have h1 := cs.length_mul_le v (cs.wordProd (alternatingWord i j m'))
          have h2 := cs.length_wordProd_le (alternatingWord i j m')
          rw [length_alternatingWord] at h2
          rw [← hw2] at h1
          simp only [List.length_append, List.length_singleton] at hlen
          omega
      have hform := dihedral_formula M cs i j (a'.length + 1)
      have hkm1 : M i j = 0 ∨ a'.length + 1 + 1 ≤ M i j := by
        rcases hkm with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hkm0 : M i j = 0 ∨ a'.length + 1 ≤ M i j := by
        rcases hkm with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hpos := uu_pos (M i j) (a'.length + 1) hm (by omega) hkm
      rw [hwv, halt, map_mul, LinearEquiv.mul_apply, hform, map_add, map_smul, map_smul]
      by_cases hk : Even (a'.length + 1)
      · simp only [hk, if_true]
        exact pos_comb hpi hpj (uu_nonneg _ _ hm hkm1) (uu_nonneg _ _ hm hkm0) (Or.inr hpos.ne')
      · simp only [hk, if_false]
        exact pos_comb hpi hpj (uu_nonneg _ _ hm hkm0) (uu_nonneg _ _ hm hkm1) (Or.inl hpos.ne')

lemma not_pos_and_neg {x : B →₀ ℝ} (h1 : Pos x) (h2 : Pos (-x)) : False := by
  obtain ⟨c, hc⟩ := Finsupp.ne_iff.mp h1.1
  have a1 := h1.2 c
  have a2 := h2.2 c
  simp only [Finsupp.coe_neg, Pi.neg_apply] at a2
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hc
  apply hc
  linarith

lemma neg_of_descent (h : W) (i : B) (hd : cs.length (h * cs.simple i) < cs.length h) :
    Pos (-(rho M cs h (eV i))) := by
  have h1 : cs.length (h * cs.simple i) < cs.length (h * cs.simple i * cs.simple i) := by
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; exact hd
  have := posA M cs _ (h * cs.simple i) i rfl h1
  rw [map_mul, LinearEquiv.mul_apply, rho_simple, sig_self, map_neg] at this
  exact this

lemma root_pos_or_neg (h : W) (i : B) :
    Pos (rho M cs h (eV i)) ∨ Pos (-(rho M cs h (eV i))) := by
  have hne := cs.length_mul_simple_ne h i
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (neg_of_descent M cs h i hlt)
  · exact Or.inl (posA M cs _ h i rfl hgt)

lemma rho_injective : Function.Injective (rho M cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have := neg_of_descent M cs w i hi
  rw [hw] at this
  have h1 : (1 : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (eV i) = eV i := rfl
  rw [h1] at this
  exact not_pos_and_neg (pos_eV i) this

lemma root_simple {γ : B →₀ ℝ} (r : B) (h1 : bf M γ γ = 1) (hp : Pos γ)
    (hn : Pos (-(sig M r γ))) : γ = eV r := by
  have hc : ∀ c, c ≠ r → γ c = 0 := by
    intro c hc
    have h2 := hn.2 c
    have h3 := hp.2 c
    rw [sig_apply] at h2
    have h4 : (eV r) c = 0 := by simp [eV, Ne.symm hc]
    simp [h4] at h2
    linarith
  have hγ : γ = γ r • eV r := by
    ext c
    by_cases hcr : c = r
    · subst hcr; simp [eV]
    · simp [eV, hc c hcr, Ne.symm hcr]
  have h5 : γ r * γ r = 1 := by
    calc γ r * γ r = bf M (γ r • eV r) (γ r • eV r) := by simp [bf_self]
      _ = bf M γ γ := by rw [← hγ]
      _ = 1 := h1
  have h6 : (γ r - 1) * (γ r + 1) = 0 := by ring_nf; linarith
  have h7 := hp.2 r
  have h8 : γ r = 1 := by
    rcases mul_eq_zero.mp h6 with h | h
    · linarith
    · linarith
  rw [h8, one_smul] at hγ
  exact hγ

lemma deletion : ∀ (ω : List B) (g : W) (i : B), Pos (rho M cs g (eV i)) →
    Pos (-(rho M cs (cs.wordProd ω * g) (eV i))) →
    ∃ idx, idx < ω.length ∧
      cs.wordProd ω * (g * cs.simple i * g⁻¹) = cs.wordProd (ω.eraseIdx idx) := by
  intro ω
  induction ω with
  | nil =>
    intro g i hp hn
    exfalso
    rw [cs.wordProd_nil, one_mul] at hn
    exact not_pos_and_neg hp hn
  | cons r ω ih =>
    intro g i hp hn
    rw [cs.wordProd_cons, mul_assoc, map_mul, LinearEquiv.mul_apply, rho_simple] at hn
    by_cases hneg : Pos (-(rho M cs (cs.wordProd ω * g) (eV i)))
    · obtain ⟨idx, hidx, h⟩ := ih g i hp hneg
      refine ⟨idx + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.eraseIdx_cons_succ, cs.wordProd_cons, cs.wordProd_cons, mul_assoc, h]
    · have hpos : Pos (rho M cs (cs.wordProd ω * g) (eV i)) :=
        (root_pos_or_neg M cs _ i).resolve_right hneg
      have hγ := root_simple M r (rho_root_self M cs _ i) hpos hn
      refine ⟨0, by simp, ?_⟩
      rw [List.eraseIdx_cons_zero, cs.wordProd_cons]
      have hg : rho M cs g (eV i) = rho M cs (cs.wordProd ω)⁻¹ (eV r) := by
        have e1 : rho M cs (cs.wordProd ω)⁻¹ (rho M cs (cs.wordProd ω * g) (eV i))
            = rho M cs g (eV i) := by
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel_left]
        rw [← e1, hγ]
      have ht : g * cs.simple i * g⁻¹
          = (cs.wordProd ω)⁻¹ * cs.simple r * ((cs.wordProd ω)⁻¹)⁻¹ := by
        apply rho_injective M cs
        ext x : 1
        rw [rho_conj, rho_conj, hg]
      rw [ht, inv_inv]
      simp [mul_assoc, cs.simple_mul_simple_cancel_left]

lemma length_lt_of_neg (y g : W) (i : B) (hp : Pos (rho M cs g (eV i)))
    (hn : Pos (-(rho M cs (y * g) (eV i)))) :
    cs.length (y * (g * cs.simple i * g⁻¹)) < cs.length y := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced y
  obtain ⟨idx, hidx, h⟩ := deletion M cs ω g i hp hn
  rw [h]
  calc cs.length (cs.wordProd (ω.eraseIdx idx)) ≤ (ω.eraseIdx idx).length :=
        cs.length_wordProd_le _
    _ < ω.length := by rw [List.length_eraseIdx_of_lt hidx]; omega
    _ = cs.length (cs.wordProd ω) := hred.eq.symm

lemma length_gt_of_pos (y g : W) (i : B) (hp : Pos (rho M cs g (eV i)))
    (hy : Pos (rho M cs (y * g) (eV i))) :
    cs.length y < cs.length (y * (g * cs.simple i * g⁻¹)) := by
  set t := g * cs.simple i * g⁻¹ with ht
  have htt : t * t = 1 := by
    rw [ht]; simp [mul_assoc, cs.simple_mul_simple_cancel_left]
  have htg : t * g = g * cs.simple i := by
    rw [ht]; simp [mul_assoc]
  have h1 : y * t * g = y * g * cs.simple i := by
    rw [mul_assoc, htg, ← mul_assoc]
  have hn : Pos (-(rho M cs (y * t * g) (eV i))) := by
    rw [h1, map_mul, LinearEquiv.mul_apply, rho_simple, sig_self, map_neg, neg_neg]
    exact hy
  have := length_lt_of_neg M cs (y * t) g i hp hn
  rw [← ht, mul_assoc, htt, mul_one] at this
  exact this

end Pos

theorem subset_of_weak {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (u w : W) (h : WeakLE cs u w) : invSet cs u ⊆ invSet cs w := by
  intro t ht
  obtain ⟨hr, hlt⟩ := ht
  refine ⟨hr, ?_⟩
  have e : t * w = (t * u) * (u⁻¹ * w) := by group
  have h1 := cs.length_mul_le (t * u) (u⁻¹ * w)
  rw [← e] at h1
  unfold WeakLE at h
  omega

theorem weak_of_subset {B W : Type} [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (u w : W), cs.length u = n → invSet cs u ⊆ invSet cs w → WeakLE cs u w := by
  intro n
  induction n with
  | zero =>
    intro u w hu _
    have : u = 1 := cs.length_eq_zero_iff.mp hu
    subst this
    simp [WeakLE]
  | succ n ih =>
    intro u w hu hsub
    have hu1 : u ≠ 1 := fun h => by simp [h] at hu
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hu1
    have hi' : cs.length (u * cs.simple i) < cs.length u := hi
    obtain ⟨u', hu'⟩ : ∃ u', u' = u * cs.simple i := ⟨_, rfl⟩
    have hut : u = u' * cs.simple i := by
      rw [hu', mul_assoc, cs.simple_mul_simple_self, mul_one]
    rw [← hu'] at hi'
    have hlen' : cs.length u' = n := by
      have := cs.length_mul_simple u i
      rw [← hu'] at this
      omega
    have hsub' : invSet cs u' ⊆ invSet cs u := by
      intro t ht
      obtain ⟨hr, hlt⟩ := ht
      refine ⟨hr, ?_⟩
      have h1 := cs.length_mul_le (t * u') (cs.simple i)
      have e : t * u' * cs.simple i = t * u := by rw [hut, mul_assoc]
      rw [e, cs.length_simple] at h1
      omega
    have hw' := ih u' w hlen' (hsub'.trans hsub)
    unfold WeakLE at hw'
    obtain ⟨x, hx⟩ : ∃ x, x = u'⁻¹ * w := ⟨_, rfl⟩
    rw [← hx] at hw'
    have ht0r : cs.IsReflection (u' * cs.simple i * u'⁻¹) := ⟨u', i, rfl⟩
    have ht0u : u' * cs.simple i * u'⁻¹ ∈ invSet cs u := by
      refine ⟨ht0r, ?_⟩
      have e : u' * cs.simple i * u'⁻¹ * u = u' := by
        rw [hut]
        simp [mul_assoc, cs.simple_mul_simple_self]
      rw [e]
      omega
    have ht0w := hsub ht0u
    obtain ⟨_, ht0w⟩ := ht0w
    have hdesc : cs.length (cs.simple i * x) < cs.length x := by
      by_contra hcon
      have hne := cs.length_simple_mul_ne x i
      have hgt : cs.length x < cs.length (cs.simple i * x) := by omega
      have hgt' : cs.length x⁻¹ < cs.length (x⁻¹ * cs.simple i) := by
        have e : x⁻¹ * cs.simple i = (cs.simple i * x)⁻¹ := by
          rw [mul_inv_rev, cs.inv_simple]
        rw [e, cs.length_inv, cs.length_inv]; exact hgt
      have hposx : Pos (rho M cs x⁻¹ (eV i)) := posA M cs _ x⁻¹ i rfl hgt'
      have hposb : Pos (rho M cs u' (eV i)) := by
        refine posA M cs _ u' i rfl ?_
        rw [← hut]; omega
      have hxinv : w⁻¹ * u' = x⁻¹ := by rw [hx, mul_inv_rev, inv_inv]
      have hy : Pos (rho M cs (w⁻¹ * u') (eV i)) := by rw [hxinv]; exact hposx
      have h1 := length_gt_of_pos M cs w⁻¹ u' i hposb hy
      have h2 : cs.length (w⁻¹ * (u' * cs.simple i * u'⁻¹))
          = cs.length ((u' * cs.simple i * u'⁻¹) * w) := by
        rw [← cs.length_inv ((u' * cs.simple i * u'⁻¹) * w), mul_inv_rev, ht0r.inv]
      rw [h2, cs.length_inv] at h1
      omega
    have e2 : u⁻¹ * w = cs.simple i * x := by
      rw [hut, mul_inv_rev, cs.inv_simple, mul_assoc, hx]
    show cs.length w = cs.length u + cs.length (u⁻¹ * w)
    rw [e2]
    have := cs.length_simple_mul x i
    omega

end CoxGeo

theorem OMA.solution : type_of% @OMA.S_mo_404976.main := by
  intro B W _ M cs u w
  exact ⟨fun h => CoxGeo.subset_of_weak cs u w h,
    fun h => CoxGeo.weak_of_subset M cs _ u w rfl h⟩
