import OMAStatements.S_mo_264370

open OMA.S_mo_264370
open Matrix

namespace OMA.S_mo_264370.Aux

variable {A : Type} [Ring A] [Algebra ℂ A]

lemma tr_mul_left {X Y Z : Type} [Fintype Y] (R : Matrix X Y ℂ) (N : Matrix Y Z A) :
    (R.map (algebraMap ℂ A) * N)ᵀ = Nᵀ * (Rᵀ).map (algebraMap ℂ A) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact Algebra.commutes (R j k) (N k i)

lemma tr_mul_right {X Y Z : Type} [Fintype Y] (N : Matrix X Y A) (R : Matrix Y Z ℂ) :
    (N * R.map (algebraMap ℂ A))ᵀ = (Rᵀ).map (algebraMap ℂ A) * Nᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact (Algebra.commutes (R k i) (N j k)).symm

lemma mem_mul_left {X Y Z : Type} [Fintype Y] (V : Submodule ℂ A) (R : Matrix X Y ℂ)
    (N : Matrix Y Z A) (h : ∀ i j, N i j ∈ V) (i : X) (j : Z) :
    (R.map (algebraMap ℂ A) * N) i j ∈ V := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [← Algebra.smul_def]
  exact V.smul_mem _ (h k j)

lemma mem_mul_right {X Y Z : Type} [Fintype Y] (V : Submodule ℂ A) (N : Matrix X Y A)
    (R : Matrix Y Z ℂ) (h : ∀ i j, N i j ∈ V) (i : X) (j : Z) :
    (N * R.map (algebraMap ℂ A)) i j ∈ V := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact V.smul_mem _ (h i k)

/-- the block diagonal scalar matrix `diag(1, R)` -/
def Pm (E : Type) [Fintype E] [DecidableEq E] {O : Type} [Fintype O] [DecidableEq O]
    (R : Matrix O O ℂ) (A : Type) [Ring A] [Algebra ℂ A] : Matrix (E ⊕ O) (E ⊕ O) A :=
  Matrix.fromBlocks 1 0 0 (R.map (algebraMap ℂ A))

lemma Pm_mul {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (R S : Matrix O O ℂ) : Pm E R A * Pm E S A = Pm E (R * S) A := by
  simp [Pm, Matrix.fromBlocks_multiply, Matrix.map_mul]

lemma Pm_one {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O] :
    Pm E (1 : Matrix O O ℂ) A = 1 := by
  simp [Pm]

lemma conj_blocks {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (R R' : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    Pm E R' A * M * Pm E R A =
      Matrix.fromBlocks M.toBlocks₁₁ (M.toBlocks₁₂ * R.map (algebraMap ℂ A))
        (R'.map (algebraMap ℂ A) * M.toBlocks₂₁)
        (R'.map (algebraMap ℂ A) * M.toBlocks₂₂ * R.map (algebraMap ℂ A)) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [Pm, Matrix.fromBlocks_multiply]

lemma stT_conj {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (R R' : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A) :
    stT (Pm E R' A * M * Pm E R A) = Pm E Rᵀ A * stT M * Pm E R'ᵀ A := by
  rw [conj_blocks]
  conv_rhs => rw [stT, ← Matrix.fromBlocks_toBlocks M]
  simp only [stT, Pm, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_multiply,
    tr_mul_left, tr_mul_right]
  simp [Matrix.transpose_map, Matrix.mul_assoc]

lemma super_conj {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (𝒜 : ZMod 2 → Submodule ℂ A) (R R' : Matrix O O ℂ) (M : Matrix (E ⊕ O) (E ⊕ O) A)
    (h : IsSuperMat 𝒜 M) : IsSuperMat 𝒜 (Pm E R' A * M * Pm E R A) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [conj_blocks]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.fromBlocks_apply₁₁]
    exact h1 i j
  · intro i j
    simp only [Matrix.fromBlocks_apply₁₂]
    exact mem_mul_right (𝒜 1) _ R (fun i j => h2 i j) i j
  · intro i j
    simp only [Matrix.fromBlocks_apply₂₁]
    exact mem_mul_left (𝒜 1) R' _ (fun i j => h3 i j) i j
  · intro i j
    simp only [Matrix.fromBlocks_apply₂₂]
    exact mem_mul_right (𝒜 0) _ R (mem_mul_left (𝒜 0) R' _ (fun i j => h4 i j)) i j

lemma isUnit_Pm {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (R R' : Matrix O O ℂ) (h1 : R' * R = 1) (h2 : R * R' = 1) :
    IsUnit (R.map (algebraMap ℂ A)) := by
  refine ⟨⟨R.map (algebraMap ℂ A), R'.map (algebraMap ℂ A), ?_, ?_⟩, rfl⟩
  · rw [← Matrix.map_mul, h2]; simp
  · rw [← Matrix.map_mul, h1]; simp

lemma unit_conj {E O : Type} [Fintype E] [DecidableEq E] [Fintype O] [DecidableEq O]
    (R R' : Matrix O O ℂ) (h1 : R' * R = 1) (h2 : R * R' = 1)
    (d : Matrix O O A) :
    IsUnit (R'.map (algebraMap ℂ A) * d * R.map (algebraMap ℂ A)) ↔ IsUnit d := by
  have hu : IsUnit (R.map (algebraMap ℂ A)) := isUnit_Pm (E := E) R R' h1 h2
  have hu' : IsUnit (R'.map (algebraMap ℂ A)) := isUnit_Pm (E := E) R' R h2 h1
  constructor
  · intro h
    have m1 : R.map (algebraMap ℂ A) * R'.map (algebraMap ℂ A) = 1 := by
      rw [← Matrix.map_mul, h2]; simp
    have e : d = R.map (algebraMap ℂ A) *
        (R'.map (algebraMap ℂ A) * d * R.map (algebraMap ℂ A)) * R'.map (algebraMap ℂ A) := by
      calc d = (R.map (algebraMap ℂ A) * R'.map (algebraMap ℂ A)) * d *
            (R.map (algebraMap ℂ A) * R'.map (algebraMap ℂ A)) := by rw [m1]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e]
    exact (hu.mul h).mul hu'
  · intro h
    exact (hu'.mul h).mul hu

lemma main_equiv (p : ℕ) {O : Type} [Fintype O] [DecidableEq O] (S : Matrix O O ℂ)
    (R R' : Matrix O O ℂ) (h1 : R' * R = 1) (h2 : R * R' = 1) (hS : S = Rᵀ * R) :
    OSPEquiv p S := by
  refine ⟨R, R', h1, h2, ?_⟩
  intro A _ _ 𝒜 _ _ M
  have hP : Pm (Fin p ⊕ Fin p) R' A * Pm (Fin p ⊕ Fin p) R A = 1 := by
    rw [Pm_mul, h1, Pm_one]
  have hP2 : Pm (Fin p ⊕ Fin p) R A * Pm (Fin p ⊕ Fin p) R' A = 1 := by
    rw [Pm_mul, h2, Pm_one]
  have hT : Pm (Fin p ⊕ Fin p) Rᵀ A * Pm (Fin p ⊕ Fin p) R'ᵀ A = 1 := by
    rw [Pm_mul, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Pm_one]
  have hT2 : Pm (Fin p ⊕ Fin p) R'ᵀ A * Pm (Fin p ⊕ Fin p) Rᵀ A = 1 := by
    rw [Pm_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one, Pm_one]
  have hS' : R'ᵀ * S * R' = 1 := by
    have : R'ᵀ * S * R' = (R * R')ᵀ * (R * R') := by
      rw [hS, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this, h2]; simp
  have hH1 : Pm (Fin p ⊕ Fin p) R'ᵀ A * (Hform p S).map (algebraMap ℂ A) *
      Pm (Fin p ⊕ Fin p) R' A = (Hform p (1 : Matrix O O ℂ)).map (algebraMap ℂ A) := by
    simp only [Pm, Hform, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    simp [← Matrix.map_mul, hS']
  have hH2 : Pm (Fin p ⊕ Fin p) Rᵀ A * (Hform p (1 : Matrix O O ℂ)).map (algebraMap ℂ A) *
      Pm (Fin p ⊕ Fin p) R A = (Hform p S).map (algebraMap ℂ A) := by
    simp only [Pm, Hform, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    simp [← Matrix.map_mul, hS]
  have hEq : stT (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) *
        (Hform p S).map (algebraMap ℂ A) *
        (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) =
      Pm (Fin p ⊕ Fin p) Rᵀ A * (stT M * (Hform p (1 : Matrix O O ℂ)).map (algebraMap ℂ A) * M) *
        Pm (Fin p ⊕ Fin p) R A := by
    rw [stT_conj, ← hH1]
    simp only [Matrix.mul_assoc]
  have key : stT (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) *
        (Hform p S).map (algebraMap ℂ A) *
        (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) =
        (Hform p S).map (algebraMap ℂ A) ↔
      stT M * (Hform p (1 : Matrix O O ℂ)).map (algebraMap ℂ A) * M =
        (Hform p (1 : Matrix O O ℂ)).map (algebraMap ℂ A) := by
    rw [hEq]
    constructor
    · intro h
      rw [← hH2] at h
      have cancel : ∀ Y : Matrix ((Fin p ⊕ Fin p) ⊕ O) ((Fin p ⊕ Fin p) ⊕ O) A,
          Pm (Fin p ⊕ Fin p) R'ᵀ A * (Pm (Fin p ⊕ Fin p) Rᵀ A * Y * Pm (Fin p ⊕ Fin p) R A) *
            Pm (Fin p ⊕ Fin p) R' A = Y := by
        intro Y
        calc _ = (Pm (Fin p ⊕ Fin p) R'ᵀ A * Pm (Fin p ⊕ Fin p) Rᵀ A) * Y *
              (Pm (Fin p ⊕ Fin p) R A * Pm (Fin p ⊕ Fin p) R' A) := by
              simp only [Matrix.mul_assoc]
          _ = Y := by rw [hT2, hP2]; simp
      have h' := congrArg (fun X => Pm (Fin p ⊕ Fin p) R'ᵀ A * X * Pm (Fin p ⊕ Fin p) R' A) h
      simp only [cancel] at h'
      exact h'
    · intro h
      rw [h, hH2]
  show InOSP 𝒜 _ M ↔ InOSP 𝒜 _
    (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A)
  unfold InOSP
  rw [key]
  have hsup : IsSuperMat 𝒜 M ↔
      IsSuperMat 𝒜 (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) := by
    refine ⟨super_conj 𝒜 R R' M, fun h => ?_⟩
    have := super_conj 𝒜 R' R _ h
    have e : Pm (Fin p ⊕ Fin p) R A *
        (Pm (Fin p ⊕ Fin p) R' A * M * Pm (Fin p ⊕ Fin p) R A) * Pm (Fin p ⊕ Fin p) R' A = M := by
      calc _ = (Pm (Fin p ⊕ Fin p) R A * Pm (Fin p ⊕ Fin p) R' A) * M *
            (Pm (Fin p ⊕ Fin p) R A * Pm (Fin p ⊕ Fin p) R' A) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hP2]; simp
    rwa [e] at this
  rw [hsup, conj_blocks]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  rw [unit_conj (E := Fin p ⊕ Fin p) R R' h1 h2]

lemma even_data (m : ℕ) : ∃ R R' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
    R' * R = 1 ∧ R * R' = 1 ∧ Jeven m = Rᵀ * R := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (1 / 2 : ℂ)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h2 : (2 : ℂ) * (c * c) = 1 := by rw [← hc]; norm_num
  have e1 : c * c + c * Complex.I * -(c * Complex.I) = 1 := by
    linear_combination h2 - (c * c) * hI
  have e2 : c * c + -(c * Complex.I) * -(c * Complex.I) = 0 := by
    linear_combination (c * c) * hI
  have e3 : c * c + c * Complex.I * (c * Complex.I) = 0 := by
    linear_combination (c * c) * hI
  have e4 : c * c + -(c * Complex.I) * (c * Complex.I) = 1 := by
    linear_combination h2 - (c * c) * hI
  have f1 : c * c + c * c = 1 := by linear_combination h2
  have f2 : -(c * Complex.I) * c + c * Complex.I * c = 0 := by ring
  have f3 : c * (c * Complex.I) + c * -(c * Complex.I) = 0 := by ring
  have f4 : -(c * Complex.I) * (c * Complex.I) + c * Complex.I * -(c * Complex.I) = 1 := by
    linear_combination h2 - (2 * (c * c)) * hI
  refine ⟨Matrix.fromBlocks (c • 1) (c • 1) ((c * Complex.I) • 1) ((-(c * Complex.I)) • 1),
    Matrix.fromBlocks (c • 1) ((-(c * Complex.I)) • 1) (c • 1) ((c * Complex.I) • 1), ?_, ?_, ?_⟩
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_smul, smul_smul,
      Matrix.mul_one, ← add_smul, e1, e2, e3, e4, one_smul, zero_smul, Matrix.fromBlocks_one]
  · simp only [Matrix.fromBlocks_multiply, Matrix.mul_smul, smul_smul,
      Matrix.mul_one, ← add_smul, f1, f2, f3, f4, one_smul, zero_smul, Matrix.fromBlocks_one]
  · simp only [Jeven, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, ← add_smul, Matrix.transpose_smul, Matrix.transpose_one,
      e1, e2, e3, e4, one_smul, zero_smul]

lemma odd_data (m : ℕ) :
    ∃ R R' : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) ((Fin m ⊕ Fin m) ⊕ Unit) ℂ,
    R' * R = 1 ∧ R * R' = 1 ∧ Jodd m = Rᵀ * R := by
  obtain ⟨R, R', h1, h2, h3⟩ := even_data m
  refine ⟨Matrix.fromBlocks R 0 0 1, Matrix.fromBlocks R' 0 0 1, ?_, ?_, ?_⟩
  · simp [Matrix.fromBlocks_multiply, h1]
  · simp [Matrix.fromBlocks_multiply, h2]
  · simp [Jodd, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← h3]

end OMA.S_mo_264370.Aux

open OMA.S_mo_264370.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_264370.main := by
  intro p m
  obtain ⟨R, R', h1, h2, h3⟩ := even_data m
  obtain ⟨Q, Q', k1, k2, k3⟩ := odd_data m
  exact ⟨main_equiv p _ R R' h1 h2 h3, main_equiv p _ Q Q' k1 k2 k3⟩
