import OMAStatements.S_mo_38605
import Mathlib



open OMA.S_mo_38605

theorem OMA.solution : type_of% @OMA.S_mo_38605.main := by
  intro k _ G _ A _ _ ρ J C hJ hC hsup hinf
  let π : Invariants ρ →ₗ[k] A ⧸ J :=
    (Submodule.mkQ J).comp (Submodule.subtype (Invariants ρ))
  let f : Invariants ρ →ₗ[k] InvariantsQuotient ρ J hJ :=
    π.codRestrict (InvariantsQuotient ρ J hJ) (by
      intro x g
      change Submodule.mapQ J J (ρ g) (fun a ha => hJ g a ha)
          (Submodule.mkQ J x.val) = Submodule.mkQ J x.val
      simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, x.property g])
  have hker : LinearMap.ker f = JInvariants ρ J := by
    ext x
    rw [LinearMap.mem_ker]
    change f x = 0 ↔ x.val ∈ J
    constructor
    · intro h
      have hval : (f x).val = 0 := by rw [h]; rfl
      change Submodule.mkQ J x.val = 0 at hval
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hval
    · intro hx
      apply Subtype.ext
      change Submodule.mkQ J x.val = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective J y.val
    have ha_mem : a ∈ J ⊔ C := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨j, hj, c, hc, hjc⟩ := Submodule.mem_sup.mp ha_mem
    have ha_eq : a = j + c := by rw [hjc]
    have hmemJ : a - c ∈ J := by
      rw [ha_eq]
      simpa using hj
    have hq : Submodule.mkQ J a = Submodule.mkQ J c := by
      have h0 : Submodule.mkQ J (a - c) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmemJ
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hc_inv : ∀ g : G, ρ g c = c := by
      intro g
      have hy_inv : Submodule.mkQ J (ρ g a) = Submodule.mkQ J a := by
        have h := y.property g
        rw [← ha] at h
        simp only [Submodule.mkQ_apply, Submodule.mapQ_apply] at h
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
        exact h
      have hdiff_g : ρ g a - ρ g c ∈ J := by
        have := hJ g (a - c) hmemJ
        simpa [map_sub] using this
      have hq_g : Submodule.mkQ J (ρ g a) = Submodule.mkQ J (ρ g c) := by
        have h0 : Submodule.mkQ J (ρ g a - ρ g c) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hdiff_g
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
      have hq_c : Submodule.mkQ J (ρ g c) = Submodule.mkQ J c := by
        rw [← hq_g, hy_inv, hq]
      have hinj : ∀ u v : A, u ∈ C → v ∈ C →
          Submodule.mkQ J u = Submodule.mkQ J v → u = v := by
        intro u v hu hv huv
        have hmem : u - v ∈ J := by
          have h0 : Submodule.mkQ J (u - v) = 0 := by
            rw [map_sub, huv, sub_self]
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        have hCsub : u - v ∈ C := C.sub_mem hu hv
        have hbot : u - v ∈ (⊥ : Submodule k A) := by
          rw [← hinf]
          exact ⟨hmem, hCsub⟩
        have hzero : u - v = 0 := by simpa using hbot
        exact sub_eq_zero.mp hzero
      exact hinj (ρ g c) c (hC g c hc) hc hq_c
    let x : Invariants ρ := ⟨c, hc_inv⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change Submodule.mkQ J c = y.val
    rw [← hq, ha]
  let e1 : (Invariants ρ ⧸ JInvariants ρ J) ≃ₗ[k]
      (Invariants ρ ⧸ LinearMap.ker f) :=
    Submodule.quotEquivOfEq (JInvariants ρ J) (LinearMap.ker f) hker.symm
  let e2 : (Invariants ρ ⧸ LinearMap.ker f) ≃ₗ[k]
      InvariantsQuotient ρ J hJ :=
    LinearMap.quotKerEquivOfSurjective f hsur
  exact ⟨e1.trans e2⟩
