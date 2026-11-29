import OMAStatements.S_oeis_a324018
import Mathlib

namespace OMA.P_oeis_a324018

open OMA.S_oeis_a324018
open scoped Classical

/-- Vertex of the `n`-cube with first three coordinates `(a, b, z)` and all remaining coordinates `false`. -/
private def mkV (n : ℕ) (a b z : Bool) : Fin n → Bool :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then z else false

private lemma mkV_val0 {n : ℕ} (h0 : 0 < n) (a b z : Bool) :
    mkV n a b z ⟨0, h0⟩ = a := by
  simp [mkV]

private lemma mkV_val1 {n : ℕ} (h1 : 1 < n) (a b z : Bool) :
    mkV n a b z ⟨1, h1⟩ = b := by
  simp [mkV]

private lemma mkV_val2 {n : ℕ} (h2 : 2 < n) (a b z : Bool) :
    mkV n a b z ⟨2, h2⟩ = z := by
  simp [mkV]

private lemma mkV_inj {n : ℕ} (hn : 3 ≤ n) {a1 b1 z1 a2 b2 z2 : Bool}
    (h : mkV n a1 b1 z1 = mkV n a2 b2 z2) : a1 = a2 ∧ b1 = b2 ∧ z1 = z2 := by
  have h0 := congr_fun h ⟨0, by omega⟩
  have h1 := congr_fun h ⟨1, by omega⟩
  have h2 := congr_fun h ⟨2, by omega⟩
  simp only [mkV_val0 (n := n) (by omega), mkV_val1 (n := n) (by omega), mkV_val2 (n := n) (by omega)] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Standard basis vector `e_k` in `Fin n → ℝ`. -/
private def stdBasis (n k : ℕ) : Fin n → ℝ :=
  fun i => if i.val = k then 1 else 0

private lemma cubeEmbed_mkV {n : ℕ} (a b z : Bool) :
    cubeEmbed (mkV n a b z) =
      (if a then (1 : ℝ) else 0) • stdBasis n 0 +
      (if b then (1 : ℝ) else 0) • stdBasis n 1 +
      (if z then (1 : ℝ) else 0) • stdBasis n 2 := by
  ext i
  simp only [cubeEmbed, mkV, stdBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val = 1
    · simp [h1]
    · by_cases h2 : i.val = 2
      · simp [h2]
      · simp [h0, h1, h2]

private lemma card_edge_eq (n : ℕ) : Fintype.card (Edge n) = (2 ^ n).choose 2 := by
  have h : Fintype.card (Edge n) =
      ((Finset.univ : Finset (Fin n → Bool)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun e : Edge n =>
      (⟨e.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.property⟩⟩ :
        { s // s ∈ (Finset.univ : Finset (Fin n → Bool)).powersetCard 2 })) ?_
    constructor
    · intro e1 e2 heq
      exact Subtype.ext (congr_arg (fun x : { s // s ∈ (Finset.univ : Finset (Fin n → Bool)).powersetCard 2 } => x.val) heq)
    · rintro ⟨s, hs⟩
      exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, rfl⟩
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma card_edges_in_K4 {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.card = 4) :
    (Finset.univ.filter (fun e : Edge n => e.val ⊆ S)).card = 6 := by
  have hbij : (Finset.univ.filter (fun e : Edge n => e.val ⊆ S)).card =
      (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_powersetCard.mpr ⟨he, e.property⟩
    · intro e1 _ e2 _ heq
      exact Subtype.ext heq
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, hS]
  decide

private lemma card_nonconst_bool {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α) :
    ((Finset.univ : Finset (α → Bool)).filter (fun f => ¬ ∃ b : Bool, ∀ x : α, f x = b)).card =
      2 ^ Fintype.card α - 2 := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (α → Bool)))
    (p := fun f => ∃ b : Bool, ∀ x : α, f x = b)
  have hconst : ((Finset.univ : Finset (α → Bool)).filter
      (fun f => ∃ b : Bool, ∀ x : α, f x = b)).card = 2 := by
    have hset : (Finset.univ : Finset (α → Bool)).filter
        (fun f => ∃ b : Bool, ∀ x : α, f x = b) = {fun _ => false, fun _ => true} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨b, hb⟩
        cases b
        · exact Or.inl (funext hb)
        · exact Or.inr (funext hb)
      · rintro (rfl | rfl)
        · exact ⟨false, fun _ => rfl⟩
        · exact ⟨true, fun _ => rfl⟩
    rw [hset, Finset.card_pair]
    intro heq
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
    have := congr_fun heq x
    simp at this
  have htot : (Finset.univ : Finset (α → Bool)).card = 2 ^ Fintype.card α := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  omega

private lemma card_good_eq {n : ℕ} (E1 E2 : Finset (Edge n))
    (hE1_card : E1.card = 6) (hE2_card : E2.card = 6) (hE12_disj : Disjoint E1 E2) :
    (Finset.univ.filter (fun c : Edge n → Bool =>
      (¬ ∃ b : Bool, ∀ e ∈ E1, c e = b) ∧ (¬ ∃ b : Bool, ∀ e ∈ E2, c e = b))).card =
      62 * 62 * 2 ^ ((2 ^ n).choose 2 - 12) := by
  let R : Finset (Edge n) := Finset.univ \ (E1 ∪ E2)
  let NC1 : Finset (E1 → Bool) :=
    Finset.univ.filter (fun f => ¬ ∃ b : Bool, ∀ x : E1, f x = b)
  let NC2 : Finset (E2 → Bool) :=
    Finset.univ.filter (fun f => ¬ ∃ b : Bool, ∀ x : E2, f x = b)
  have hGood_card : (Finset.univ.filter (fun c : Edge n → Bool =>
      (¬ ∃ b : Bool, ∀ e ∈ E1, c e = b) ∧ (¬ ∃ b : Bool, ∀ e ∈ E2, c e = b))).card =
      NC1.card * NC2.card * (Finset.univ : Finset (R → Bool)).card := by
    rw [← Finset.card_product, ← Finset.card_product]
    refine Finset.card_bij
      (fun c _ => ((fun x : E1 => c x.val, fun x : E2 => c x.val), fun x : R => c x.val))
      ?_ ?_ ?_
    · intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨b, hb⟩
        exact h1 ⟨b, fun e he => hb ⟨e, he⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨b, hb⟩
        exact h2 ⟨b, fun e he => hb ⟨e, he⟩⟩
    · intro c1 _ c2 _ heq
      have hf1 : (fun x : E1 => c1 x.val) = (fun x : E1 => c2 x.val) :=
        congr_arg (fun p => p.1.1) heq
      have hf2 : (fun x : E2 => c1 x.val) = (fun x : E2 => c2 x.val) :=
        congr_arg (fun p => p.1.2) heq
      have hfR : (fun x : R => c1 x.val) = (fun x : R => c2 x.val) :=
        congr_arg (fun p => p.2) heq
      ext e
      by_cases h1 : e ∈ E1
      · exact congr_fun hf1 ⟨e, h1⟩
      · by_cases h2 : e ∈ E2
        · exact congr_fun hf2 ⟨e, h2⟩
        · have hR : e ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩
          exact congr_fun hfR ⟨e, hR⟩
    · rintro ⟨⟨f1, f2⟩, fR⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨h12, _⟩
      rcases Finset.mem_product.mp h12 with ⟨hf1, hf2⟩
      let c : Edge n → Bool := fun e =>
        if h1 : e ∈ E1 then f1 ⟨e, h1⟩
        else if h2 : e ∈ E2 then f2 ⟨e, h2⟩
        else fR ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩⟩
      refine ⟨c, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rintro ⟨b, hb⟩
          refine (Finset.mem_filter.mp hf1).2 ⟨b, fun x => ?_⟩
          have := hb x.val x.property
          simpa [c, x.property] using this
        · rintro ⟨b, hb⟩
          refine (Finset.mem_filter.mp hf2).2 ⟨b, fun x => ?_⟩
          have hnot1 : x.val ∉ E1 := Finset.disjoint_right.mp hE12_disj x.property
          have := hb x.val x.property
          simpa [c, hnot1, x.property] using this
      · refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext x; simp [c, x.property]
        · ext x
          have hnot1 : x.val ∉ E1 := Finset.disjoint_right.mp hE12_disj x.property
          simp [c, hnot1, x.property]
        · ext x
          have hnot12 := (Finset.mem_sdiff.mp x.property).2
          simp only [Finset.mem_union, not_or] at hnot12
          simp [c, hnot12.1, hnot12.2]
  have hNC1 : NC1.card = 62 := by
    have hc1 : Fintype.card E1 = 6 := by rw [Fintype.card_coe, hE1_card]
    have h := card_nonconst_bool (α := E1) (by omega)
    have h62 : 2 ^ 6 - 2 = 62 := rfl
    rw [hc1, h62] at h
    convert h
  have hNC2 : NC2.card = 62 := by
    have hc2 : Fintype.card E2 = 6 := by rw [Fintype.card_coe, hE2_card]
    have h := card_nonconst_bool (α := E2) (by omega)
    have h62 : 2 ^ 6 - 2 = 62 := rfl
    rw [hc2, h62] at h
    convert h
  have hR_card : R.card = (2 ^ n).choose 2 - 12 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_edge_eq,
      Finset.card_union_of_disjoint hE12_disj, hE1_card, hE2_card]
  have hfR_card : (Finset.univ : Finset (R → Bool)).card = 2 ^ ((2 ^ n).choose 2 - 12) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hR_card]
  rw [hGood_card, hNC1, hNC2, hfR_card]

lemma solve_a324018 :
    ∀ n : ℕ, 3 ≤ n →
      a324018 n < 31 * (2 ^ ((2 ^ n).choose 2 - 5) - 2 ^ ((2 ^ n).choose 2 - 10)) := by
  intro n hn
  -- Three planar 2D faces of the n-cube:
  -- F1 = {(a,b,0,0,...)}, F2 = {(a,b,1,0,...)}, F3 = {(a,0,z,0,...)}.
  let F1 : Finset (Fin n → Bool) :=
    {mkV n false false false, mkV n true false false,
     mkV n false true false, mkV n true true false}
  let F2 : Finset (Fin n → Bool) :=
    {mkV n false false true, mkV n true false true,
     mkV n false true true, mkV n true true true}
  let F3 : Finset (Fin n → Bool) :=
    {mkV n false false false, mkV n true false false,
     mkV n false false true, mkV n true false true}
  have hF1_card : F1.card = 4 := by
    have hne : ∀ a1 b1 a2 b2 : Bool, (a1, b1) ≠ (a2, b2) →
        mkV n a1 b1 false ≠ mkV n a2 b2 false := by
      intro a1 b1 a2 b2 hne heq
      have ⟨ha, hb, _⟩ := mkV_inj hn heq
      exact hne (Prod.ext ha hb)
    simp only [F1]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne false true true true (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne true false false true (by decide), hne true false true true (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne false false true false (by decide),
        hne false false false true (by decide),
        hne false false true true (by decide)⟩
  have hF2_card : F2.card = 4 := by
    have hne : ∀ a1 b1 a2 b2 : Bool, (a1, b1) ≠ (a2, b2) →
        mkV n a1 b1 true ≠ mkV n a2 b2 true := by
      intro a1 b1 a2 b2 hne heq
      have ⟨ha, hb, _⟩ := mkV_inj hn heq
      exact hne (Prod.ext ha hb)
    simp only [F2]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne false true true true (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne true false false true (by decide), hne true false true true (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne false false true false (by decide),
        hne false false false true (by decide),
        hne false false true true (by decide)⟩
  have hF3_card : F3.card = 4 := by
    have hne : ∀ a1 z1 a2 z2 : Bool, (a1, z1) ≠ (a2, z2) →
        mkV n a1 false z1 ≠ mkV n a2 false z2 := by
      intro a1 z1 a2 z2 hne heq
      have ⟨ha, _, hz⟩ := mkV_inj hn heq
      exact hne (Prod.ext ha hz)
    simp only [F3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne false true true true (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne true false false true (by decide), hne true false true true (by decide)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne false false true false (by decide),
        hne false false false true (by decide),
        hne false false true true (by decide)⟩
  have hF1_cop : IsCoplanar n F1 := by
    refine ⟨0, stdBasis n 0, stdBasis n 1, fun x hx => ?_⟩
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp [cubeEmbed_mkV]⟩
    · exact ⟨1, 0, by simp [cubeEmbed_mkV]⟩
    · exact ⟨0, 1, by simp [cubeEmbed_mkV]⟩
    · exact ⟨1, 1, by simp [cubeEmbed_mkV]⟩
  have hF2_cop : IsCoplanar n F2 := by
    refine ⟨stdBasis n 2, stdBasis n 0, stdBasis n 1, fun x hx => ?_⟩
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp [cubeEmbed_mkV]⟩
    · exact ⟨1, 0, by simp [cubeEmbed_mkV]; abel⟩
    · exact ⟨0, 1, by simp [cubeEmbed_mkV]; abel⟩
    · exact ⟨1, 1, by simp [cubeEmbed_mkV]; abel⟩
  have hF3_cop : IsCoplanar n F3 := by
    refine ⟨0, stdBasis n 0, stdBasis n 2, fun x hx => ?_⟩
    simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp [cubeEmbed_mkV]⟩
    · exact ⟨1, 0, by simp [cubeEmbed_mkV]⟩
    · exact ⟨0, 1, by simp [cubeEmbed_mkV]⟩
    · exact ⟨1, 1, by simp [cubeEmbed_mkV]⟩
  -- Edge sets of F1, F2, F3
  let E1 : Finset (Edge n) := Finset.univ.filter (fun e => e.val ⊆ F1)
  let E2 : Finset (Edge n) := Finset.univ.filter (fun e => e.val ⊆ F2)
  let E3 : Finset (Edge n) := Finset.univ.filter (fun e => e.val ⊆ F3)
  have hE1_card : E1.card = 6 := card_edges_in_K4 F1 hF1_card
  have hE2_card : E2.card = 6 := card_edges_in_K4 F2 hF2_card
  have hE12_disj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub1 : e.val ⊆ F1 := (Finset.mem_filter.mp he1).2
    have hsub2 : e.val ⊆ F2 := (Finset.mem_filter.mp he2).2
    have hne : e.val.Nonempty := Finset.card_pos.mp (by rw [e.property]; omega)
    rcases hne with ⟨x, hx⟩
    have hx1 := hsub1 hx
    have hx2 := hsub2 hx
    have hz1 : x ⟨2, by omega⟩ = false := by
      simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl <;> exact mkV_val2 (by omega) _ _ _
    have hz2 : x ⟨2, by omega⟩ = true := by
      simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl <;> exact mkV_val2 (by omega) _ _ _
    rw [hz1] at hz2
    exact Bool.false_ne_true hz2
  -- Define Valid (a324018) and Good (non-mono on F1 and F2)
  let Valid : Finset (Edge n → Bool) :=
    Finset.univ.filter (fun c => ∀ S : Finset (Fin n → Bool), ¬ IsMonoPlanarK4 n c S)
  let Good : Finset (Edge n → Bool) :=
    Finset.univ.filter (fun c =>
      (¬ ∃ b : Bool, ∀ e ∈ E1, c e = b) ∧ (¬ ∃ b : Bool, ∀ e ∈ E2, c e = b))
  have hsub : Valid ⊆ Good := by
    intro c hc
    have hvalid := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      exact hvalid F1 ⟨hF1_card, hF1_cop, b, fun e he => hb e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
    · rintro ⟨b, hb⟩
      exact hvalid F2 ⟨hF2_card, hF2_cop, b, fun e he => hb e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
  -- Witness c0 ∈ Good \ Valid: color edges in E3 true and all others false!
  let c0 : Edge n → Bool := fun e => decide (e ∈ E3)
  have hc0_not_valid : c0 ∉ Valid := by
    intro hmem
    have hvalid := (Finset.mem_filter.mp hmem).2
    refine hvalid F3 ⟨hF3_card, hF3_cop, true, fun e he => ?_⟩
    have he3 : e ∈ E3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    simp [c0, he3]
  have hc0_good : c0 ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- On F1: {v000, v100} ∈ E1 ∩ E3 has c0 = true, {v000, v010} ∈ E1 \ E3 has c0 = false
      let e1_in : Edge n := ⟨{mkV n false false false, mkV n true false false}, by
        rw [Finset.card_pair]
        intro h; have := (mkV_inj hn h).1; simp at this⟩
      let e1_out : Edge n := ⟨{mkV n false false false, mkV n false true false}, by
        rw [Finset.card_pair]
        intro h; have := (mkV_inj hn h).2.1; simp at this⟩
      have he1_in_E1 : e1_in ∈ E1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e1_in, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F1]
      have he1_in_E3 : e1_in ∈ E3 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e1_in, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F3]
      have he1_out_E1 : e1_out ∈ E1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e1_out, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F1]
      have he1_out_not_E3 : e1_out ∉ E3 := by
        intro hmem
        have hsub3 : e1_out.val ⊆ F3 := (Finset.mem_filter.mp hmem).2
        have hmem3 : mkV n false true false ∈ F3 := hsub3 (by simp [e1_out])
        have hb : (mkV n false true false) ⟨1, by omega⟩ = false := by
          simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hmem3
          rcases hmem3 with h | h | h | h <;> rw [h] <;> exact mkV_val1 (by omega) _ _ _
        rw [mkV_val1 (by omega)] at hb
        exact Bool.false_ne_true hb.symm
      rintro ⟨b, hb⟩
      have h1 := hb e1_in he1_in_E1
      have h2 := hb e1_out he1_out_E1
      simp only [c0, he1_in_E3, he1_out_not_E3, decide_true, decide_false] at h1 h2
      rw [← h1] at h2
      exact Bool.false_ne_true h2
    · -- On F2: {v001, v101} ∈ E2 ∩ E3 has c0 = true, {v001, v011} ∈ E2 \ E3 has c0 = false
      let e2_in : Edge n := ⟨{mkV n false false true, mkV n true false true}, by
        rw [Finset.card_pair]
        intro h; have := (mkV_inj hn h).1; simp at this⟩
      let e2_out : Edge n := ⟨{mkV n false false true, mkV n false true true}, by
        rw [Finset.card_pair]
        intro h; have := (mkV_inj hn h).2.1; simp at this⟩
      have he2_in_E2 : e2_in ∈ E2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e2_in, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F2]
      have he2_in_E3 : e2_in ∈ E3 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e2_in, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F3]
      have he2_out_E2 : e2_out ∈ E2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro x hx
        simp only [e2_out, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [F2]
      have he2_out_not_E3 : e2_out ∉ E3 := by
        intro hmem
        have hsub3 : e2_out.val ⊆ F3 := (Finset.mem_filter.mp hmem).2
        have hmem3 : mkV n false true true ∈ F3 := hsub3 (by simp [e2_out])
        have hb : (mkV n false true true) ⟨1, by omega⟩ = false := by
          simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hmem3
          rcases hmem3 with h | h | h | h <;> rw [h] <;> exact mkV_val1 (by omega) _ _ _
        rw [mkV_val1 (by omega)] at hb
        exact Bool.false_ne_true hb.symm
      rintro ⟨b, hb⟩
      have h1 := hb e2_in he2_in_E2
      have h2 := hb e2_out he2_out_E2
      simp only [c0, he2_in_E3, he2_out_not_E3, decide_true, decide_false] at h1 h2
      rw [← h1] at h2
      exact Bool.false_ne_true h2
  have hlt : Valid.card < Good.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hc0_not_valid (heq ▸ hc0_good)⟩)
  have hGood_card : Good.card = 62 * 62 * 2 ^ ((2 ^ n).choose 2 - 12) :=
    card_good_eq E1 E2 hE1_card hE2_card hE12_disj
  have hE_ge : 12 ≤ (2 ^ n).choose 2 := by
    have h2n : 8 ≤ 2 ^ n := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hch : (8 : ℕ).choose 2 ≤ (2 ^ n).choose 2 := Nat.choose_le_choose 2 h2n
    have : (8 : ℕ).choose 2 = 28 := by decide
    omega
  have hGood_eq : Good.card = 31 * (2 ^ ((2 ^ n).choose 2 - 5) - 2 ^ ((2 ^ n).choose 2 - 10)) := by
    rw [hGood_card]
    set m := (2 ^ n).choose 2 - 12
    have h5 : (2 ^ n).choose 2 - 5 = m + 7 := by omega
    have h10 : (2 ^ n).choose 2 - 10 = m + 2 := by omega
    rw [h5, h10, pow_add, pow_add]
    have hsub_nat : 2 ^ m * 2 ^ 7 - 2 ^ m * 2 ^ 2 = 2 ^ m * (2 ^ 7 - 2 ^ 2) := by
      rw [Nat.mul_sub_left_distrib]
    rw [hsub_nat]
    norm_num
    ring
  simpa [a324018, Valid, hGood_eq] using hlt

end OMA.P_oeis_a324018

theorem OMA.solution : type_of% @OMA.S_oeis_a324018.main :=
  OMA.P_oeis_a324018.solve_a324018
