import OMAStatements.S_mo_300150
import Mathlib

open OMA.S_mo_300150

theorem OMA.solution : type_of% @OMA.S_mo_300150.main := by
  classical
  intro E _ _ ι _ _ p i x hsep hx hne
  let f : ι → ℝ := fun j =>
    (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖)
  change Metric.infDist x (frontier (voronoiCell p i)) =
    Finset.inf' (Finset.univ.erase i) hne f
  have hsq_id (j : ι) (y : E) :
      ‖y - p j‖ ^ 2 - ‖y - p i‖ ^ 2 =
        ‖p j‖ ^ 2 - ‖p i‖ ^ 2 - 2 * inner ℝ y (p j - p i) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  have hcell_inner (y : E) (hy : y ∈ voronoiCell p i) (j : ι) (hji : j ≠ i) :
      2 * inner ℝ y (p j - p i) ≤ ‖p j‖ ^ 2 - ‖p i‖ ^ 2 := by
    have hle : ‖y - p i‖ ≤ ‖y - p j‖ := by
      simpa only [dist_eq_norm] using hy j
    have hnorm : ‖y - p i‖ ^ 2 ≤ ‖y - p j‖ ^ 2 := by
      nlinarith [norm_nonneg (y - p i), norm_nonneg (y - p j)]
    have hid := hsq_id j y
    nlinarith
  have hbisector (y : E) (j : ι) :
      dist y (p i) = dist y (p j) ↔
        2 * inner ℝ y (p j - p i) = ‖p j‖ ^ 2 - ‖p i‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have hid := hsq_id j y
    constructor
    · intro h
      have hnorm : ‖y - p i‖ ^ 2 = ‖y - p j‖ ^ 2 := by rw [h]
      nlinarith
    · intro h
      have hnorm : ‖y - p i‖ ^ 2 = ‖y - p j‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (y - p i), norm_nonneg (y - p j)]
  have hdist_add_smul (v a : E) (c : ℝ) (hc : 0 ≤ c) :
      dist v (v + c • a) = c * ‖a‖ := by
    rw [dist_eq_norm]
    have hsub : v - (v + c • a) = -(c • a) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hinner_add_smul (v a : E) (c : ℝ) :
      inner ℝ (v + c • a) a = inner ℝ v a + c * ‖a‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hclosed : IsClosed (voronoiCell p i) := by
    have hV : voronoiCell p i = ⋂ j, {y : E | dist y (p i) ≤ dist y (p j)} := by
      ext y
      simp only [voronoiCell, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hV]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  let U : Set E := {y | ∀ j, j ≠ i → dist y (p i) < dist y (p j)}
  have hUopen : IsOpen U := by
    have hU : U = ⋂ j : {j // j ≠ i}, {y : E | dist y (p i) < dist y (p j)} := by
      ext y
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hUsub : U ⊆ voronoiCell p i := by
    intro y hy j
    by_cases hji : j = i
    · subst j
      exact le_rfl
    · exact (hy j hji).le
  have hfrontier_mem_bisector (y : E) (hy : y ∈ frontier (voronoiCell p i)) :
      y ∈ voronoiCell p i ∧
        ∃ j, j ≠ i ∧ dist y (p i) = dist y (p j) := by
    have hy' : y ∈ closure (voronoiCell p i) ∧ y ∉ interior (voronoiCell p i) := hy
    have hyV : y ∈ voronoiCell p i := by
      have hycl : y ∈ closure (voronoiCell p i) := hy'.1
      rwa [hclosed.closure_eq] at hycl
    refine ⟨hyV, ?_⟩
    by_contra h
    have hyU : y ∈ U := by
      intro j hji
      have hle : dist y (p i) ≤ dist y (p j) := hyV j
      have hneq : dist y (p i) ≠ dist y (p j) := by
        intro heq
        exact h ⟨j, hji, heq⟩
      exact lt_of_le_of_ne hle hneq
    exact hy'.2 (interior_maximal hUsub hUopen hyU)
  have hf_nonneg (j : ι) (hji : j ≠ i) : 0 ≤ f j := by
    have hle : ‖x - p i‖ ≤ ‖x - p j‖ := by
      simpa only [dist_eq_norm] using hx j
    have hnum : 0 ≤ ‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2 := by
      nlinarith [norm_nonneg (x - p i), norm_nonneg (x - p j)]
    exact div_nonneg hnum (mul_nonneg (by norm_num) (norm_nonneg _))
  have hf_le_dist (j : ι) (hji : j ≠ i) (y : E)
      (hybis : dist y (p i) = dist y (p j)) : f j ≤ dist x y := by
    have hna : 0 < ‖p j - p i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsep j hji))
    have hbis : 2 * inner ℝ y (p j - p i) = ‖p j‖ ^ 2 - ‖p i‖ ^ 2 :=
      (hbisector y j).1 hybis
    have hid := hsq_id j x
    have hinner : inner ℝ (y - x) (p j - p i) =
        (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / 2 := by
      rw [inner_sub_left]
      nlinarith
    have hbound : (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / 2 ≤
        ‖y - x‖ * ‖p j - p i‖ := by
      rw [← hinner]
      exact real_inner_le_norm _ _
    have hdiv : (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖) ≤
        ‖y - x‖ := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hna)]
      nlinarith
    have hnorm : ‖y - x‖ = dist x y := by
      rw [dist_eq_norm]
      exact norm_sub_rev y x
    change (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖) ≤ dist x y
    rw [← hnorm]
    exact hdiv
  have hupper (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ∃ y ∈ frontier (voronoiCell p i), dist x y ≤ f j := by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hna : 0 < ‖p j - p i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsep j hji))
    have hD : 0 ≤ f j := hf_nonneg j hji
    let z : E := x + (f j / ‖p j - p i‖) • (p j - p i)
    have hz_inner : inner ℝ z (p j - p i) =
        inner ℝ x (p j - p i) + f j * ‖p j - p i‖ := by
      have hc : f j / ‖p j - p i‖ * ‖p j - p i‖ ^ 2 =
          f j * ‖p j - p i‖ := by
        field_simp [hna.ne']
        <;> ring
      dsimp [z]
      rw [hinner_add_smul, hc]
    have hf_mul : f j * ‖p j - p i‖ =
        (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / 2 := by
      change (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖) *
        ‖p j - p i‖ = (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / 2
      field_simp [hna.ne']
      <;> ring
    have hz_bis : dist z (p i) = dist z (p j) := by
      apply (hbisector z j).2
      rw [hz_inner]
      have hid := hsq_id j x
      nlinarith
    have hcoef_nonneg : 0 ≤ f j / ‖p j - p i‖ := div_nonneg hD hna.le
    have hz_dist : dist x z = f j := by
      dsimp [z]
      rw [hdist_add_smul _ _ _ hcoef_nonneg]
      exact div_mul_cancel₀ (f j) hna.ne'
    by_cases hzV : z ∈ voronoiCell p i
    · have hz_closure : z ∈ closure (voronoiCell p i) := by
        simpa only [hclosed.closure_eq] using hzV
      have hz_compl : z ∈ closure (voronoiCell p i)ᶜ := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let c : ℝ := ε / (2 * ‖p j - p i‖)
        have hc : 0 < c := div_pos hε (mul_pos (by norm_num) hna)
        refine ⟨z + c • (p j - p i), ?_, ?_⟩
        · simp only [Set.mem_compl_iff]
          intro hw
          have hw_le := hcell_inner (z + c • (p j - p i)) hw j hji
          have hz_eq := (hbisector z j).1 hz_bis
          rw [hinner_add_smul] at hw_le
          have hpos : 0 < c * ‖p j - p i‖ ^ 2 :=
            mul_pos hc (sq_pos_of_pos hna)
          nlinarith
        · rw [hdist_add_smul _ _ _ hc.le]
          have hprod : c * ‖p j - p i‖ = ε / 2 := by
            dsimp [c]
            field_simp [hna.ne']
            <;> ring
          rw [hprod]
          linarith
      have hz_front : z ∈ frontier (voronoiCell p i) := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hz_closure, hz_compl⟩
      exact ⟨z, hz_front, hz_dist.le⟩
    · have hcross : (segment ℝ x z ∩ frontier (voronoiCell p i)).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hsub : segment ℝ x z ⊆
            interior (voronoiCell p i) ∪ interior ((voronoiCell p i)ᶜ) := by
          intro w hwseg
          by_cases hwV : w ∈ voronoiCell p i
          · left
            by_contra hwint
            have hwfront : w ∈ frontier (voronoiCell p i) := by
              change w ∈ closure (voronoiCell p i) \ interior (voronoiCell p i)
              rw [hclosed.closure_eq]
              exact ⟨hwV, hwint⟩
            have hmem : w ∈ segment ℝ x z ∩ frontier (voronoiCell p i) :=
              ⟨hwseg, hwfront⟩
            simpa [h] using hmem
          · right
            rw [hclosed.isOpen_compl.interior_eq]
            exact hwV
        have hxint : x ∈ interior (voronoiCell p i) := by
          rcases hsub (left_mem_segment ℝ x z) with hx' | hx'
          · exact hx'
          · exact False.elim ((interior_subset hx') hx)
        have hzint : z ∈ interior ((voronoiCell p i)ᶜ) := by
          rcases hsub (right_mem_segment ℝ x z) with hz' | hz'
          · exact False.elim (hzV (interior_subset hz'))
          · exact hz'
        obtain ⟨w, _hwseg, hwV, hwC⟩ :=
          (convex_segment x z).isPreconnected
            (interior (voronoiCell p i)) (interior ((voronoiCell p i)ᶜ))
            isOpen_interior isOpen_interior hsub
            ⟨x, left_mem_segment ℝ x z, hxint⟩
            ⟨z, right_mem_segment ℝ x z, hzint⟩
        exact (interior_subset hwC) (interior_subset hwV)
      obtain ⟨y, hy_seg, hy_front⟩ := hcross
      have hxb : x ∈ Metric.closedBall x (dist x z) :=
        Metric.mem_closedBall_self dist_nonneg
      have hzb : z ∈ Metric.closedBall x (dist x z) :=
        Metric.mem_closedBall.mpr (le_of_eq (dist_comm z x))
      have hy_ball : dist y x ≤ dist x z :=
        Metric.mem_closedBall.mp
          ((convex_closedBall x (dist x z)).segment_subset hxb hzb hy_seg)
      have hxy : dist x y ≤ dist x z := by
        rwa [dist_comm x y]
      exact ⟨y, hy_front, hxy.trans_eq hz_dist⟩
  have hfrontier_nonempty : (frontier (voronoiCell p i)).Nonempty := by
    obtain ⟨y, hy, _⟩ := hupper hne.choose hne.choose_spec
    exact ⟨y, hy⟩
  have h_inf_le : Metric.infDist x (frontier (voronoiCell p i)) ≤
      Finset.inf' (Finset.univ.erase i) hne f := by
    apply Finset.le_inf'
    intro j hj
    obtain ⟨y, hy, hy_le⟩ := hupper j hj
    calc
      Metric.infDist x (frontier (voronoiCell p i)) ≤ dist x y :=
        Metric.infDist_le_dist_of_mem hy
      _ ≤ f j := hy_le
  have h_min_le : Finset.inf' (Finset.univ.erase i) hne f ≤
      Metric.infDist x (frontier (voronoiCell p i)) := by
    rw [Metric.le_infDist hfrontier_nonempty]
    intro y hy
    obtain ⟨_, j, hji, hybis⟩ := hfrontier_mem_bisector y hy
    calc
      Finset.inf' (Finset.univ.erase i) hne f ≤ f j := by
        apply Finset.inf'_le
        exact Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      _ ≤ dist x y := hf_le_dist j hji y hybis
  exact le_antisymm h_inf_le h_min_le
