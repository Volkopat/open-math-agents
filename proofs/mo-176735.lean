import OMAStatements.S_mo_176735

open OMA.S_mo_176735
open Finset

namespace MO176735

theorem deg_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : (G.degree u : ℝ) = ∑ v, (if G.Adj u v then (1 : ℝ) else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp

theorem rayleigh_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    ((1 / 2) * ∑ u, ∑ v, (if G.Adj u v then (f u - f v) ^ 2 else 0)) ≤
      2 * ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
  have h1 : ∑ u, ∑ v, (if G.Adj u v then (f u - f v) ^ 2 else 0) ≤
      ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    split_ifs
    · nlinarith [sq_nonneg (f u + f v)]
    · exact le_rfl
  have h2 : ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) =
      4 * ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
    have e1 : ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) =
        ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 else 0) +
        ∑ u, ∑ v, (if G.Adj u v then 2 * f v ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp
    have e2 : ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 else 0) =
        2 * ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [deg_eq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp
    have e3 : ∑ u, ∑ v, (if G.Adj u v then 2 * f v ^ 2 else 0) =
        ∑ u, ∑ v, (if G.Adj u v then 2 * f u ^ 2 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      simp only [G.adj_comm]
    rw [e1, e3, e2]; ring
  linarith

theorem rayleigh_le_lambdaMax {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) (hf : 0 < ∑ v, (G.degree v : ℝ) * f v ^ 2) :
    ((1 / 2) * ∑ u, ∑ v, (if G.Adj u v then (f u - f v) ^ 2 else 0)) /
      ∑ v, (G.degree v : ℝ) * f v ^ 2 ≤ lambdaMax G := by
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    rw [div_le_iff₀ hg]
    exact rayleigh_le G g
  · exact ⟨f, hf, rfl⟩


abbrev VV (m k : ℕ) := Option (Fin k × Bool) ⊕ (Fin (m + 1) × Bool)

def adjB (m k : ℕ) : VV m k → VV m k → Bool
  | .inl none, .inl (some _) => true
  | .inl (some _), .inl none => true
  | .inl (some (i, b)), .inl (some (j, c)) => decide (i = j ∧ b ≠ c)
  | .inl none, .inr (j, b) => decide (j = 0 ∧ b = false)
  | .inr (j, b), .inl none => decide (j = 0 ∧ b = false)
  | .inr (_, b), .inr (_, c) => decide (b ≠ c)
  | _, _ => false

def GG (m k : ℕ) : SimpleGraph (VV m k) where
  Adj u v := adjB m k u v = true
  symm := ⟨by
    intro u v h
    rcases u with (_ | ⟨i, b⟩) | ⟨i, b⟩ <;> rcases v with (_ | ⟨j, c⟩) | ⟨j, c⟩ <;>
      simp_all [adjB] <;> tauto⟩
  loopless := ⟨by
    intro u h
    rcases u with (_ | ⟨i, b⟩) | ⟨i, b⟩ <;> simp_all [adjB]⟩

instance (m k : ℕ) : DecidableRel (GG m k).Adj :=
  fun u v => inferInstanceAs (Decidable (adjB m k u v = true))


def fT (m k : ℕ) : VV m k → ℝ
  | .inl _ => 0
  | .inr (_, b) => if b then -1 else 1

theorem denom_eq (m k : ℕ) :
    ∑ v, ((GG m k).degree v : ℝ) * fT m k v ^ 2 = 2 * ((m : ℝ) + 1) ^ 2 + 1 := by
  simp only [deg_eq]
  simp [-Finset.sum_boole, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type,
    GG, adjB, fT, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

theorem numer_eq (m k : ℕ) :
    ((1 / 2) * ∑ u, ∑ v, (if (GG m k).Adj u v then (fT m k u - fT m k v) ^ 2 else 0)) =
      4 * ((m : ℝ) + 1) ^ 2 + 1 := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, GG, adjB, fT,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h1 : (univ.filter fun x : Fin (m + 1) => x = 0).card = 1 :=
    Finset.card_eq_one.mpr ⟨0, by ext x; simp⟩
  have h2 : (univ.filter fun x : Fin (m + 1) × Bool => x.1 = 0 ∧ x.2 = false).card = 1 := by
    have : (univ.filter fun x : Fin (m + 1) × Bool => x.1 = 0 ∧ x.2 = false) = {(0, false)} := by
      ext x; simp [Prod.ext_iff]
    rw [this]; simp
  rw [h1, h2]
  push_cast
  ring


theorem cutR {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : (cutSize G S : ℝ) =
      ∑ u, ∑ v, (if (u ∈ S ∧ v ∉ S ∧ G.Adj u v) then (1 : ℝ) else 0) := by
  unfold cutSize
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  rfl

theorem vol_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : vol G = 2 * (cutSize G S : ℝ) +
      ∑ u, ∑ v, (if (G.Adj u v ∧ (u ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) := by
  have e1 : vol G = ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) := by
    unfold vol; exact Finset.sum_congr rfl (fun u _ => deg_eq G u)
  have e2 : ∑ u, ∑ v, (if (v ∈ S ∧ u ∉ S ∧ G.Adj v u) then (1 : ℝ) else 0) =
      ∑ u, ∑ v, (if (u ∈ S ∧ v ∉ S ∧ G.Adj u v) then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
  have e3 : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) =
      ∑ u, ∑ v, (if (u ∈ S ∧ v ∉ S ∧ G.Adj u v) then (1 : ℝ) else 0) +
      ∑ u, ∑ v, (if (v ∈ S ∧ u ∉ S ∧ G.Adj v u) then (1 : ℝ) else 0) +
      ∑ u, ∑ v, (if (G.Adj u v ∧ (u ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := h.symm
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [h, h', hu, hv]
    · have h' : ¬ G.Adj v u := fun x => h x.symm
      simp [h, h']
  rw [e1, e3, e2, cutR]; ring

theorem conn (m k : ℕ) : (GG m k).Connected := by
  have h0 : (GG m k).Adj (Sum.inl none) (Sum.inr (0, false)) := by simp [GG, adjB]
  have h1 : (GG m k).Adj (Sum.inr (0, true)) (Sum.inr (0, false)) := by simp [GG, adjB]
  have r : ∀ v : VV m k, (GG m k).Reachable v (Sum.inr (0, false)) := by
    intro v
    rcases v with (_ | ⟨i, b⟩) | ⟨j, b⟩
    · exact h0.reachable
    · exact (show (GG m k).Adj (Sum.inl (some (i, b))) (Sum.inl none) by simp [GG, adjB]).reachable.trans
        h0.reachable
    · cases b
      · exact (show (GG m k).Adj (Sum.inr (j, false)) (Sum.inr (0, true)) by simp [GG, adjB]).reachable.trans
          h1.reachable
      · exact (show (GG m k).Adj (Sum.inr (j, true)) (Sum.inr (0, false)) by simp [GG, adjB]).reachable
  exact ⟨fun u v => (r u).trans (r v).symm⟩

theorem vol_eq (m k : ℕ) : vol (GG m k) = 2 * ((m : ℝ) + 1) ^ 2 + 2 + 6 * k := by
  unfold vol
  simp only [deg_eq]
  simp [-Finset.sum_boole, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type,
    GG, adjB, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

theorem six (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (2 : ℝ) ≤ (if (c ↔ a) then 1 else 0) + (if (b ↔ a) then 1 else 0) + (if (a ↔ c) then 1 else 0) +
      (if (a ↔ b) then 1 else 0) + (if (b ↔ c) then 1 else 0) + (if (c ↔ b) then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc] <;> norm_num

theorem nc_ge (m k : ℕ) (S : Finset (VV m k)) :
    2 * (k : ℝ) ≤ ∑ u, ∑ v, (if ((GG m k).Adj u v ∧ (u ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) := by
  have hnn : ∀ u v : VV m k,
      0 ≤ (if ((GG m k).Adj u v ∧ (u ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) := by
    intro u v; split_ifs <;> norm_num
  have hA : ∀ x : Option (Fin k × Bool),
      ∑ y : Option (Fin k × Bool), (if ((GG m k).Adj (Sum.inl x) (Sum.inl y) ∧
        (Sum.inl x ∈ S ↔ Sum.inl y ∈ S)) then (1 : ℝ) else 0) ≤
      ∑ v : VV m k, (if ((GG m k).Adj (Sum.inl x) v ∧ (Sum.inl x ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) := by
    intro x
    rw [Fintype.sum_sum_type]
    have : 0 ≤ ∑ a : Fin (m + 1) × Bool, (if ((GG m k).Adj (Sum.inl x) (Sum.inr a) ∧
        (Sum.inl x ∈ S ↔ Sum.inr a ∈ S)) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun a _ => hnn _ _)
    linarith
  have hB : 2 * (k : ℝ) ≤ ∑ x : Option (Fin k × Bool), ∑ y : Option (Fin k × Bool),
      (if ((GG m k).Adj (Sum.inl x) (Sum.inl y) ∧
        (Sum.inl x ∈ S ↔ Sum.inl y ∈ S)) then (1 : ℝ) else 0) := by
    simp [-Finset.sum_boole, Fintype.sum_option, Fintype.sum_prod_type, GG, adjB, Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq]
    have h := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin k))) =>
      six (Sum.inl none ∈ S) (Sum.inl (some (x, false)) ∈ S) (Sum.inl (some (x, true)) ∈ S))
    simp only [Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  rw [Fintype.sum_sum_type]
  have h1 := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset (Option (Fin k × Bool)))) => hA x)
  have h2 : 0 ≤ ∑ x : Fin (m + 1) × Bool, ∑ v : VV m k,
      (if ((GG m k).Adj (Sum.inr x) v ∧ (Sum.inr x ∈ S ↔ v ∈ S)) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun v _ => hnn _ _))
  linarith


theorem psi_le (m : ℕ) : Psi (GG m ((m + 1) ^ 2)) ≤ 4 / 5 := by
  have hv := vol_eq m ((m + 1) ^ 2)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos : 0 < vol (GG m ((m + 1) ^ 2)) := by
    rw [hv]; push_cast; positivity
  unfold Psi
  apply ciSup_le
  intro S
  rw [div_le_iff₀ hpos]
  have h1 := vol_split (GG m ((m + 1) ^ 2)) S
  have h2 := nc_ge m ((m + 1) ^ 2) S
  push_cast at h2 hv
  nlinarith

end MO176735

open MO176735

theorem OMA.solution : type_of% @OMA.S_mo_176735.main := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨VV m ((m + 1) ^ 2), inferInstance, inferInstance, GG m ((m + 1) ^ 2), inferInstance,
    conn m _, psi_le m, ?_⟩
  have hD : 0 < ∑ v, ((GG m ((m + 1) ^ 2)).degree v : ℝ) * fT m ((m + 1) ^ 2) v ^ 2 := by
    rw [denom_eq]; positivity
  have h := rayleigh_le_lambdaMax (GG m ((m + 1) ^ 2)) (fT m ((m + 1) ^ 2)) hD
  rw [numer_eq, denom_eq] at h
  refine le_trans ?_ h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm; linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hε.le (sq_nonneg ((m : ℝ) + 1)), mul_nonneg hε.le hm0,
    mul_nonneg hε.le (mul_nonneg hm0 hm0)]
