import OMAStatements.S_mo_257936

open OMA.S_mo_257936

namespace Aux257936

def S : Set V := {v | v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)}

def H : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | ∀ v ∈ S, g v ∈ S ∧ g.symm v ∈ S}
  mul_mem' := by
    intro g h hg hh v hv
    exact ⟨(hg _ (hh v hv).1).1, (hh _ (hg v hv).2).2⟩
  one_mem' := by
    intro v hv
    exact ⟨hv, hv⟩
  inv_mem' := by
    intro g hg v hv
    exact ⟨(hg v hv).2, (hg v hv).1⟩

lemma lin (g : V ≃ₗ[ℂ] V) (x : V) : g x = x.1 • g (1,0) + x.2 • g (0,1) := by
  have hx : x = x.1 • ((1:ℂ),(0:ℂ)) + x.2 • ((0:ℂ),(1:ℂ)) := by ext <;> simp
  calc g x = g (x.1 • ((1:ℂ),(0:ℂ)) + x.2 • ((0:ℂ),(1:ℂ))) := by rw [← hx]
    _ = x.1 • g (1,0) + x.2 • g (0,1) := by rw [map_add, map_smul, map_smul]

lemma one_mem_S : ((1:ℂ),(0:ℂ)) ∈ S := by simp [S]
lemma two_mem_S : ((0:ℂ),(1:ℂ)) ∈ S := by simp [S]

lemma finite_H : Finite H := by
  have hS : S.Finite := by
    have : S = {((1:ℂ),(0:ℂ)), (-1,0), (0,1), (0,-1)} := by
      ext v; simp [S]
    rw [this]; exact Set.toFinite _
  haveI : Finite S := hS.to_subtype
  refine Finite.of_injective (fun g : H => ((⟨g.1 (1,0), (g.2 _ one_mem_S).1⟩, ⟨g.1 (0,1), (g.2 _ two_mem_S).1⟩) : S × S)) ?_
  intro g g' h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [lin g.1 x, lin g'.1 x, h.1, h.2]

def s0 : V ≃ₗ[ℂ] V where
  toFun := fun v => (v.1, -v.2)
  invFun := fun v => (v.1, -v.2)
  map_add' := by intro a b; ext <;> simp; ring
  map_smul' := by intro a b; ext <;> simp
  left_inv := by intro v; simp
  right_inv := by intro v; simp

lemma s0_apply (v : V) : s0 v = (v.1, -v.2) := rfl
lemma s0_symm_apply (v : V) : s0.symm v = (v.1, -v.2) := rfl

def rot : V ≃ₗ[ℂ] V where
  toFun := fun v => (-v.2, v.1)
  invFun := fun v => (v.2, -v.1)
  map_add' := by intro a b; ext <;> simp; ring
  map_smul' := by intro a b; ext <;> simp
  left_inv := by intro v; simp
  right_inv := by intro v; simp

lemma rot_apply (v : V) : rot v = (-v.2, v.1) := rfl
lemma rot_symm_apply (v : V) : rot.symm v = (v.2, -v.1) := rfl

lemma s0_mem : s0 ∈ H := by
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [S, s0_apply, s0_symm_apply]

lemma rot_mem : rot ∈ H := by
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [S, rot_apply, rot_symm_apply]

def R : Subgroup H where
  carrier := {r | r.1 ((1:ℂ),(0:ℂ)) = (1,0)}
  mul_mem' := by
    intro a b ha hb
    show a.1 (b.1 ((1:ℂ),(0:ℂ))) = (1,0)
    rw [show b.1 ((1:ℂ),(0:ℂ)) = (1,0) from hb]
    exact ha
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    show a.1.symm ((1:ℂ),(0:ℂ)) = (1,0)
    rw [LinearEquiv.symm_apply_eq]
    exact ha.symm

lemma fixes (a : ℂ) (r : H) (hr : r ∈ R) : r.1 (a, 0) = (a, 0) := by
  have hr' : r.1 ((1:ℂ),(0:ℂ)) = (1,0) := hr
  rw [lin r.1 (a,0), hr']
  simp

lemma sat_sub (p : V) (hp : p ∈ sat H.subtype R) : p.1 * p.2 = 0 := by
  obtain ⟨g, x, hx, rfl⟩ := hp
  have hs : (⟨s0, s0_mem⟩ : H) ∈ R := by
    show s0 ((1:ℂ),(0:ℂ)) = (1,0)
    simp [s0_apply]
  have h0 := hx _ hs
  have h0' : s0 x = x := h0
  rw [s0_apply] at h0'
  have h2 : x.2 = 0 := by
    have := congrArg Prod.snd h0'
    simp only at this
    linear_combination (-1/2:ℂ) * this
  show (g.1 x).1 * (g.1 x).2 = 0
  rw [lin g.1 x, h2]
  rcases (g.2 _ one_mem_S).1 with h | h | h | h <;> rw [h] <;> simp

lemma gen : ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧ ∀ x : V, MvPolynomial.eval (![x.1,x.2]) f ≠ 0 → ∀ g : H, H.subtype g x = x → g = 1 := by
  refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1), ?_, ?_⟩
  · intro hf0
    have := congrArg (MvPolynomial.eval ![(2:ℂ),3]) hf0
    norm_num at this
  · intro x hx g hgx
    have hx1 : x.1 ≠ 0 := fun h => hx (by simp [h])
    have hx2 : x.2 ≠ 0 := fun h => hx (by simp [h])
    have hd : x.1 - x.2 ≠ 0 := fun h => hx (by simp [h])
    have hs : x.1 + x.2 ≠ 0 := fun h => hx (by simp [h])
    have hgx' : g.1 x = x := hgx
    rw [lin g.1 x] at hgx'
    have h1 := congrArg Prod.fst hgx'
    have h2 := congrArg Prod.snd hgx'
    have hp := (g.2 _ one_mem_S).1
    have hq := (g.2 _ two_mem_S).1
    rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq <;>
      rw [hp, hq] at h1 h2 <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 <;>
      first
      | (refine Subtype.ext (LinearEquiv.ext fun y => ?_); rw [lin g.1 y, hp, hq]; ext <;> simp; done)
      | (exfalso; apply hx1; linear_combination h1)
      | (exfalso; apply hx1; linear_combination -h1)
      | (exfalso; apply hx1; linear_combination (1/2:ℂ) * h1)
      | (exfalso; apply hx1; linear_combination (-1/2:ℂ) * h1)
      | (exfalso; apply hx1; linear_combination h2)
      | (exfalso; apply hx1; linear_combination -h2)
      | (exfalso; apply hx1; linear_combination (1/2:ℂ) * h2)
      | (exfalso; apply hx1; linear_combination (-1/2:ℂ) * h2)
      | (exfalso; apply hx2; linear_combination h1)
      | (exfalso; apply hx2; linear_combination -h1)
      | (exfalso; apply hx2; linear_combination (1/2:ℂ) * h1)
      | (exfalso; apply hx2; linear_combination (-1/2:ℂ) * h1)
      | (exfalso; apply hx2; linear_combination h2)
      | (exfalso; apply hx2; linear_combination -h2)
      | (exfalso; apply hx2; linear_combination (1/2:ℂ) * h2)
      | (exfalso; apply hx2; linear_combination (-1/2:ℂ) * h2)
      | (exfalso; apply hd; linear_combination h1)
      | (exfalso; apply hd; linear_combination -h1)
      | (exfalso; apply hd; linear_combination (1/2:ℂ) * h1)
      | (exfalso; apply hd; linear_combination (-1/2:ℂ) * h1)
      | (exfalso; apply hd; linear_combination h2)
      | (exfalso; apply hd; linear_combination -h2)
      | (exfalso; apply hd; linear_combination (1/2:ℂ) * h2)
      | (exfalso; apply hd; linear_combination (-1/2:ℂ) * h2)
      | (exfalso; apply hs; linear_combination h1)
      | (exfalso; apply hs; linear_combination -h1)

end Aux257936

open Aux257936 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257936.main) := by
  intro h
  have := finite_H
  have hmem : ∀ a : ℂ, ((a, 0) : V) ∈ sat H.subtype R := fun a =>
    ⟨1, (a, 0), fun r hr => fixes a r hr, rfl⟩
  have hmem2 : ∀ a : ℂ, ((0, a) : V) ∈ sat H.subtype R := fun a =>
    ⟨⟨rot, rot_mem⟩, (a, 0), fun r hr => fixes a r hr, by show rot (a, 0) = (0, a); simp [rot_apply]⟩
  have key := h H H.subtype gen R 0 (hmem 0) (1,0) (0,1)
    ⟨fun t => ((t:ℂ), (0:ℂ)), by simp, by
      have := (hasDerivAt_id (0:ℝ)).ofReal_comp
      exact this.prodMk (hasDerivAt_const _ _), Filter.Eventually.of_forall fun t => hmem _⟩
    ⟨fun t => ((0:ℂ), (t:ℂ)), by simp, by
      have := (hasDerivAt_id (0:ℝ)).ofReal_comp
      exact (hasDerivAt_const _ _).prodMk this, Filter.Eventually.of_forall fun t => hmem2 _⟩
  obtain ⟨c, hc0, hcd, hcs⟩ := key
  have d1 : HasDerivAt (fun t => (c t).1) 1 0 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hcd).congr_deriv (by simp)
  have d2 : HasDerivAt (fun t => (c t).2) 1 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hcd).congr_deriv (by simp)
  have t1 := hasDerivAt_iff_tendsto_slope.1 d1
  have t2 := hasDerivAt_iff_tendsto_slope.1 d2
  have t12 := t1.mul t2
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ, slope (fun t => (c t).1) 0 t * slope (fun t => (c t).2) 0 t = 0 := by
    filter_upwards [nhdsWithin_le_nhds hcs] with t ht
    have hp := sat_sub _ ht
    simp only [slope, vsub_eq_sub, sub_zero, hc0, Prod.fst_zero, Prod.snd_zero]
    rw [smul_mul_smul_comm, hp, smul_zero]
  have h01 : Filter.Tendsto (fun t => slope (fun t => (c t).1) 0 t * slope (fun t => (c t).2) 0 t) (nhdsWithin (0:ℝ) {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  have := tendsto_nhds_unique t12 h01
  norm_num at this
