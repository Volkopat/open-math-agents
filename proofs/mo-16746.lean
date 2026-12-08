import OMAStatements.S_mo_16746

open OMA.S_mo_16746

namespace OMA.S_mo_16746

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma D_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin 3) : ContDiff ℝ 1 (D f j) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact h1.clm_apply contDiff_const

lemma D_diff {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin 3) (x : E3) :
    DifferentiableAt ℝ (D f j) x :=
  ((D_contDiff hf j).differentiable (by norm_num)) x

lemma D_D {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : E3) :
    D (D f j) k x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (h1.differentiable (by norm_num)) x
  unfold D
  have := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : E3 => EuclideanSpace.single j (1:ℝ))
    (x := x) hd (differentiableAt_const _)
  rw [this]
  simp

lemma D_symm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : E3) :
    D (D f j) k x = D (D f k) j x := by
  rw [D_D hf, D_D hf]
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hs _ _

lemma D_mul_coord {g : E3 → ℝ} (a k : Fin 3) (x : E3) (hg : DifferentiableAt ℝ g x) :
    D (fun y => y a * g y) k x = (if k = a then g x else 0) + x a * D g k x := by
  have hp : HasFDerivAt (fun y : E3 => y a) (EuclideanSpace.proj a : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt
  have : fderiv ℝ (fun y : E3 => y a * g y) x = x a • fderiv ℝ g x + g x • (EuclideanSpace.proj a : E3 →L[ℝ] ℝ) :=
    (hp.mul hg.hasFDerivAt).fderiv
  unfold D
  rw [this]
  by_cases h : k = a
  · subst h
    simp [add_comm]
  · simp [h, Ne.symm h, add_comm]

lemma D_sub {g h : E3 → ℝ} (k : Fin 3) (x : E3) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) : D (fun y => g y - h y) k x = D g k x - D h k x := by
  have : fderiv ℝ (fun y : E3 => g y - h y) x = fderiv ℝ g x - fderiv ℝ h x :=
    (hg.hasFDerivAt.sub hh.hasFDerivAt).fderiv
  unfold D
  rw [this]
  rfl

lemma D_add {g h : E3 → ℝ} (k : Fin 3) (x : E3) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) : D (fun y => g y + h y) k x = D g k x + D h k x := by
  have : fderiv ℝ (fun y : E3 => g y + h y) x = fderiv ℝ g x + fderiv ℝ h x :=
    (hg.hasFDerivAt.add hh.hasFDerivAt).fderiv
  unfold D
  rw [this]
  rfl

lemma D_L {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (a b k : Fin 3) (x : E3) :
    D (L a b f) k x = (if k = a then D f b x else 0) + x a * D (D f b) k x
      - ((if k = b then D f a x else 0) + x b * D (D f a) k x) := by
  unfold L
  have hc : ∀ c : Fin 3, DifferentiableAt ℝ (fun y : E3 => y c) x := fun c =>
    (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).differentiableAt
  rw [D_sub (g := fun y => y a * D f b y) (h := fun y => y b * D f a y) k x ((hc a).mul (D_diff hf b x)) ((hc b).mul (D_diff hf a x))]
  rw [D_mul_coord a k x (D_diff hf b x), D_mul_coord b k x (D_diff hf a x)]

lemma Eul_eq (g : E3 → ℝ) (x : E3) : Eul g x = x 0 * D g 0 x + x 1 * D g 1 x + x 2 * D g 2 x := by
  simp [Eul, Fin.sum_univ_three]

lemma D_Eul {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (k : Fin 3) (x : E3) :
    D (Eul f) k x = D f k x + (x 0 * D (D f 0) k x + x 1 * D (D f 1) k x + x 2 * D (D f 2) k x) := by
  have hc : ∀ c : Fin 3, DifferentiableAt ℝ (fun y : E3 => y c) x := fun c =>
    (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).differentiableAt
  have e : Eul f = fun y => (y 0 * D f 0 y + y 1 * D f 1 y) + y 2 * D f 2 y := by
    funext y
    rw [Eul_eq]
  rw [e]
  have h0 := (hc 0).mul (D_diff hf 0 x)
  have h1 := (hc 1).mul (D_diff hf 1 x)
  have h2 := (hc 2).mul (D_diff hf 2 x)
  rw [D_add (g := fun y => y 0 * D f 0 y + y 1 * D f 1 y) (h := fun y => y 2 * D f 2 y) k x
    (h0.add h1) h2,
    D_add (g := fun y => y 0 * D f 0 y) (h := fun y => y 1 * D f 1 y) k x h0 h1,
    D_mul_coord 0 k x (D_diff hf 0 x), D_mul_coord 1 k x (D_diff hf 1 x),
    D_mul_coord 2 k x (D_diff hf 2 x)]
  fin_cases k <;> simp <;> ring

lemma lap_eq {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    Laplacian.laplacian f x = D (D f 0) 0 x + D (D f 1) 1 x + D (D f 2) 2 x := by
  have := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [this]
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, D_D hf]
  simp

end OMA.S_mo_16746

theorem OMA.solution : type_of% @OMA.S_mo_16746.main := by
  intro f hf x
  have hLL : ∀ a b : Fin 3, L a b (L a b f) x = x a * D (L a b f) b x - x b * D (L a b f) a x :=
    fun _ _ => rfl
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have s01 : D (D f 1) 0 x = D (D f 0) 1 x := D_symm hf 1 0 x
  have s02 : D (D f 2) 0 x = D (D f 0) 2 x := D_symm hf 2 0 x
  have s12 : D (D f 2) 1 x = D (D f 1) 2 x := D_symm hf 2 1 x
  rw [hLL, hLL, hLL, lap_eq hf, hn, Eul_eq (Eul f), Eul_eq f]
  simp only [D_L hf, D_Eul hf]
  simp [s01, s02, s12]
  ring
