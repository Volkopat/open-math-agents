import OMAStatements.S_mo_346489

open OMA.S_mo_346489

namespace MO346489

def SG : Finset (Fin 6 × Fin 6) := {(0,1),(0,2),(0,3),(0,4),(1,2),(3,5),(4,5)}
def SH : Finset (Fin 6 × Fin 6) := {(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,5)}

def G6 : SimpleGraph (Fin 6) where
  Adj i j := (i, j) ∈ SG ∨ (j, i) ∈ SG
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

def H6 : SimpleGraph (Fin 6) where
  Adj i j := (i, j) ∈ SH ∨ (j, i) ∈ SH
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G6.Adj := fun i j => inferInstanceAs (Decidable ((i, j) ∈ SG ∨ (j, i) ∈ SG))
instance : DecidableRel H6.Adj := fun i j => inferInstanceAs (Decidable ((i, j) ∈ SH ∨ (j, i) ∈ SH))

def LG : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4, -1, -1, -1, -1, 0; -1, 2, -1, 0, 0, 0; -1, -1, 2, 0, 0, 0; -1, 0, 0, 2, 0, -1;
     -1, 0, 0, 0, 2, -1; 0, 0, 0, -1, -1, 2]
def LH : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3, -1, -1, -1, 0, 0; -1, 3, 0, 0, -1, -1; -1, 0, 3, 0, -1, -1; -1, 0, 0, 1, 0, 0;
     0, -1, -1, 0, 2, 0; 0, -1, -1, 0, 0, 2]

lemma degG : ∀ v, G6.degree v = ![4, 2, 2, 2, 2, 2] v := by decide
lemma degH : ∀ v, H6.degree v = ![3, 3, 3, 1, 2, 2] v := by decide

lemma lapG : G6.lapMatrix ℝ = LG := by
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, degG]
  fin_cases i <;> fin_cases j <;> simp [LG, G6, SG]

lemma lapH : H6.lapMatrix ℝ = LH := by
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, degH]
  fin_cases i <;> fin_cases j <;> simp [LH, H6, SH]

def Qm : Matrix (Fin 6) (Fin 6) ℝ :=
  !![2, -2, -2, 0, 0, -2; -3, 1, 0, -1, -1, 0; -1, -1, 0, 1, 1, -4; -2, -2, -2, 0, 0, 2;
     0, 0, 0, -4, 0, 0; 0, 0, 0, 0, -4, 0]
noncomputable def Qi : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 8 : ℝ) • !![1, -1, -1, -1, 0, 0; 3, 5, -3, -3, -2, -2; -5, -5, 3, 1, 2, 2;
     0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, -2; -1, -1, -1, 1, 0, 0]

lemma Qm_Qi : Qm * Qi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qm, Qi, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma Qi_Qm : Qi * Qm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qm, Qi, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma Qm_LG : Qm * LG = LH * Qm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Qm, LG, LH, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

lemma LH_conj : LH = Qm * LG * Qi := by
  rw [Qm_LG, Matrix.mul_assoc, Qm_Qi, Matrix.mul_one]

noncomputable def Uq : (Matrix (Fin 6) (Fin 6) ℝ)ˣ := ⟨Qm, Qi, Qm_Qi, Qi_Qm⟩

lemma Uq_val : (Uq : Matrix (Fin 6) (Fin 6) ℝ) = Qm := rfl

lemma base_charpoly : (G6.lapMatrix ℝ).charpoly = (H6.lapMatrix ℝ).charpoly := by
  have h := Matrix.charpoly_units_conj Uq LG
  rw [Uq_val, Matrix.inv_eq_right_inv Qm_Qi, ← LH_conj] at h
  rw [lapG, lapH, h]

lemma base_noniso : ¬ Nonempty (G6 ≃g H6) := by
  rintro ⟨e⟩
  have h1 := e.degree_eq 0
  have h2 : G6.degree 0 = 4 := by decide
  have h3 : ∀ v, H6.degree v ≤ 3 := by decide
  have := h3 (e 0)
  omega

lemma G6_conn : G6.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : G6.Adj 0 3)).trans
      (SimpleGraph.Adj.reachable (by decide : G6.Adj 3 5))

lemma H6_conn : H6.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : H6.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : H6.Adj 1 4))
  · exact (SimpleGraph.Adj.reachable (by decide : H6.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : H6.Adj 1 5))

section ext
open Classical

variable {n : ℕ}

def X1 (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) := G.map Fin.castSuccEmb

variable (G : SimpleGraph (Fin n))

lemma adj_cs (a b : Fin n) : (X1 G).Adj a.castSucc b.castSucc ↔ G.Adj a b :=
  SimpleGraph.map_adj_apply (f := Fin.castSuccEmb)

lemma adj_last (x : Fin (n + 1)) : ¬ (X1 G).Adj (Fin.last n) x := by
  unfold X1
  rw [SimpleGraph.map_adj]
  rintro ⟨u, v, _, hu, _⟩
  exact (Fin.castSucc_lt_last u).ne (absurd hu (by simp))

lemma adj_last' (x : Fin (n + 1)) : ¬ (X1 G).Adj x (Fin.last n) := fun h =>
  adj_last G x h.symm

lemma deg_cs (i : Fin n) : (X1 G).degree i.castSucc = G.degree i := by
  have h1 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (G := X1 G) i.castSucc
  have h2 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (G := G) i
  rw [Nat.cast_id] at h1 h2
  rw [h1, h2, Fin.sum_univ_castSucc]
  simp [adj_cs, adj_last']

lemma deg_last : (X1 G).degree (Fin.last n) = 0 := by
  have h1 := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (G := X1 G) (Fin.last n)
  rw [Nat.cast_id] at h1
  rw [h1]
  simp [adj_last]

lemma lap_cs (i j : Fin n) :
    ((X1 G).lapMatrix ℝ) i.castSucc j.castSucc = G.lapMatrix ℝ i j := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, deg_cs, adj_cs, Fin.castSucc_inj]

lemma lap_cl (i : Fin n) :
    ((X1 G).lapMatrix ℝ) i.castSucc (Fin.last n) = 0 := by
  have h1 : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  have h2 := adj_last' G i.castSucc
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, h1, h2, if_false, sub_zero]

lemma lap_lc (i : Fin n) :
    ((X1 G).lapMatrix ℝ) (Fin.last n) i.castSucc = 0 := by
  have h1 : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  have h2 := adj_last G i.castSucc
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, h1, h2, if_false, sub_zero]

lemma lap_ll : ((X1 G).lapMatrix ℝ) (Fin.last n) (Fin.last n) = 0 := by
  have h2 := adj_last G (Fin.last n)
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, h2, deg_last, if_true, if_false, Nat.cast_zero, sub_zero]

lemma natAdd_last (y : Fin 1) : Fin.natAdd n y = Fin.last n := by
  ext
  have := y.isLt
  simp

lemma castAdd_eq (x : Fin n) : Fin.castAdd 1 x = x.castSucc := rfl

lemma lap_blocks :
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm ((X1 G).lapMatrix ℝ)
      = Matrix.fromBlocks (G.lapMatrix ℝ) 0 0 0 := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · have := lap_cs G x y
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, castAdd_eq] using this
  · have := lap_cl G x
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, castAdd_eq, natAdd_last] using this
  · have := lap_lc G y
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, castAdd_eq, natAdd_last] using this
  · have := lap_ll G
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, castAdd_eq, natAdd_last] using this

lemma charpoly_ext :
    ((X1 G).lapMatrix ℝ).charpoly = Polynomial.X * (G.lapMatrix ℝ).charpoly := by
  have h := congrArg Matrix.charpoly (lap_blocks G)
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂] at h
  rw [h]
  simp [mul_comm]

end ext

section final
open Classical

lemma noniso_of_deg {n : ℕ} (G H : SimpleGraph (Fin n)) (hG : ∃ v, G.degree v = 4)
    (hH : ∀ v, H.degree v ≤ 3) : ¬ Nonempty (G ≃g H) := by
  rintro ⟨e⟩
  obtain ⟨v, hv⟩ := hG
  have h1 := e.degree_eq v
  have := hH (e v)
  omega

lemma base_cl : ∃ G H : SimpleGraph (Fin 6), (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly ∧
    (∃ v, G.degree v = 4) ∧ ∀ v, H.degree v ≤ 3 := by
  refine ⟨G6, H6, ?_, ⟨0, ?_⟩, fun v => ?_⟩
  · convert base_charpoly
  · convert (show G6.degree 0 = 4 by decide)
  · convert (show H6.degree v ≤ 3 from (by decide : ∀ v, H6.degree v ≤ 3) v)

lemma step {n : ℕ} (G H : SimpleGraph (Fin n))
    (h : (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly)
    (hG : ∃ v, G.degree v = 4) (hH : ∀ v, H.degree v ≤ 3) :
    ((X1 G).lapMatrix ℝ).charpoly = ((X1 H).lapMatrix ℝ).charpoly ∧
    (∃ v, (X1 G).degree v = 4) ∧ ∀ v, (X1 H).degree v ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_ext, charpoly_ext, h]
  · obtain ⟨v, hv⟩ := hG
    exact ⟨v.castSucc, by rw [deg_cs, hv]⟩
  · intro w
    refine Fin.lastCases ?_ (fun i => ?_) w
    · rw [deg_last]; omega
    · rw [deg_cs]; exact hH i

lemma general (n : ℕ) (hn : 6 ≤ n) : ∃ G H : SimpleGraph (Fin n),
    (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly ∧
    (∃ v, G.degree v = 4) ∧ ∀ v, H.degree v ≤ 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_cl
  | succ n _ ih =>
    obtain ⟨G, H, h1, h2, h3⟩ := ih
    obtain ⟨a, b, c⟩ := step G H h1 h2 h3
    exact ⟨X1 G, X1 H, a, b, c⟩

end final

end MO346489

theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  refine ⟨⟨MO346489.G6, MO346489.H6, MO346489.G6_conn, MO346489.H6_conn,
    MO346489.base_noniso, ?_⟩, ?_⟩
  · convert MO346489.base_charpoly
  · intro n hn
    obtain ⟨G, H, h1, h2, h3⟩ := MO346489.general n hn
    exact ⟨G, H, MO346489.noniso_of_deg G H h2 h3, h1⟩
