import OMAStatements.S_mo_321868

open OMA.S_mo_321868
open TensorProduct Module

namespace OMA.Aux321868

theorem key {k M N ι : Type*} [CommRing k] [IsDomain k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (s : Finset ι) (φ : ι → Dual k M) (ψ : ι → Dual k N)
    (h : TensorProduct.dualDistrib k M N (∑ i ∈ s, φ i ⊗ₜ[k] ψ i) = 0) :
    ∃ d : k, d ≠ 0 ∧ d • ∑ i ∈ s, φ i ⊗ₜ[k] ψ i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing φ with
  | H s ih =>
    by_cases hli : LinearIndependent k (fun i : s => ψ i)
    · have hphi : ∀ i ∈ s, φ i = 0 := by
        intro i hi
        apply LinearMap.ext
        intro u
        have h1 : ∑ j : s, (φ j u) • ψ j = 0 := by
          apply LinearMap.ext
          intro v
          have h3 : ∀ w : M ⊗[k] N, (TensorProduct.dualDistrib k M N
              (∑ i ∈ s, φ i ⊗ₜ[k] ψ i)) w = 0 := fun w => by rw [h]; rfl
          have h4 := h3 (u ⊗ₜ[k] v)
          rw [map_sum, LinearMap.sum_apply] at h4
          simp only [dualDistrib_apply] at h4
          rw [← Finset.sum_coe_sort s] at h4
          simpa [mul_comm] using h4
        have := Fintype.linearIndependent_iff.mp hli (fun j => φ j u) h1 ⟨i, hi⟩
        simpa using this
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      exact Finset.sum_eq_zero (fun i hi => by rw [hphi i hi, zero_tmul])
    · obtain ⟨g, hg, i0', hi0'⟩ := Fintype.not_linearIndependent_iff.mp hli
      let G : ι → k := fun i => if hi : i ∈ s then g ⟨i, hi⟩ else 0
      have hG : ∑ i ∈ s, G i • ψ i = 0 := by
        rw [← Finset.sum_coe_sort s]
        simpa [G] using hg
      have hi0 : G i0' ≠ 0 := by
        simpa [G, i0'.2] using hi0'
      set i0 : ι := i0'.1 with hi0def
      have hmem : i0 ∈ s := i0'.2
      set c : k := G i0 with hc
      have hsplit : ∑ i ∈ s, φ i ⊗ₜ[k] ψ i =
          φ i0 ⊗ₜ[k] ψ i0 + ∑ i ∈ s.erase i0, φ i ⊗ₜ[k] ψ i :=
        (Finset.add_sum_erase s _ hmem).symm
      have hGs : c • ψ i0 = - ∑ i ∈ s.erase i0, G i • ψ i := by
        have := Finset.add_sum_erase s (fun i => G i • ψ i) hmem
        rw [hG] at this
        exact eq_neg_of_add_eq_zero_left this
      have heq : c • ∑ i ∈ s, φ i ⊗ₜ[k] ψ i =
          ∑ i ∈ s.erase i0, (c • φ i - G i • φ i0) ⊗ₜ[k] ψ i := by
        have e1 : (c • φ i0) ⊗ₜ[k] ψ i0 =
            - ∑ i ∈ s.erase i0, (G i • φ i0) ⊗ₜ[k] ψ i := by
          rw [smul_tmul, hGs, tmul_neg, tmul_sum]
          refine congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => ?_))
          rw [smul_tmul]
        have e2 : ∑ i ∈ s.erase i0, (c • φ i - G i • φ i0) ⊗ₜ[k] ψ i =
            ∑ i ∈ s.erase i0, (c • φ i) ⊗ₜ[k] ψ i -
              ∑ i ∈ s.erase i0, (G i • φ i0) ⊗ₜ[k] ψ i := by
          simp only [sub_tmul]
          exact Finset.sum_sub_distrib (fun i => (c • φ i) ⊗ₜ[k] ψ i)
            (fun i => (G i • φ i0) ⊗ₜ[k] ψ i)
        rw [e2, hsplit, smul_add, Finset.smul_sum]
        simp only [smul_tmul']
        rw [e1]
        abel
      have hzero : TensorProduct.dualDistrib k M N
          (∑ i ∈ s.erase i0, (c • φ i - G i • φ i0) ⊗ₜ[k] ψ i) = 0 := by
        rw [← heq, map_smul, h, smul_zero]
      obtain ⟨d', hd', hd'0⟩ := ih (s.erase i0) (Finset.erase_ssubset hmem)
        (fun i => c • φ i - G i • φ i0) hzero
      refine ⟨d' * c, mul_ne_zero hd' hi0, ?_⟩
      rw [mul_smul, heq]
      exact hd'0

theorem inj {k M N : Type*} [CommRing k] [IsDomain k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (hT : Module.IsTorsionFree k (Dual k M ⊗[k] Dual k N)) :
    Function.Injective (TensorProduct.dualDistrib k M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  subst hs
  obtain ⟨d, hd, hd0⟩ := key s (fun p => p.1) (fun p => p.2) hx
  exact (smul_eq_zero.mp hd0).resolve_left hd

end OMA.Aux321868

theorem OMA.solution : type_of% @OMA.S_mo_321868.main := by
  refine ⟨fun k _ _ M N _ _ _ _ hT => OMA.Aux321868.inj hT, ?_⟩
  intro k _ _ _ M N _ _ _ _
  exact OMA.Aux321868.inj inferInstance
