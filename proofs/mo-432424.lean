import OMAStatements.S_mo_432424

open OMA.S_mo_432424
open scoped LinearAlgebra.Projectivization

section aux

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma exists_form {ι : Type*} (s : ι → V) (hs : LinearIndependent D s) (c : ι → D) :
    ∃ f : V →ₗ[D] D, ∀ i, f (s i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.linearCombination D c).comp hs.repr)
  refine ⟨g, fun i => ?_⟩
  have h1 : g (s i) = ((Finsupp.linearCombination D c).comp hs.repr)
      ⟨s i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
    rw [← hg]; rfl
  rw [h1, LinearMap.comp_apply, hs.repr_eq_single i _ rfl]
  simp

/-- the linear map `x ↦ x + f x • v` -/
def tvMap (f : V →ₗ[D] D) (v : V) : V →ₗ[D] V := LinearMap.id + f.smulRight v

lemma tvMap_apply (f : V →ₗ[D] D) (v x : V) : tvMap f v x = x + f x • v := rfl

/-- the transvection as a unit -/
def tv (f : V →ₗ[D] D) (v : V) (h : f v = 0) : LinearMap.GeneralLinearGroup D V :=
  ⟨tvMap f v, tvMap (-f) v,
    LinearMap.ext fun x => by simp [tvMap_apply, h],
    LinearMap.ext fun x => by simp [tvMap_apply, h]⟩

lemma tv_apply (f : V →ₗ[D] D) (v : V) (h : f v = 0) (x : V) :
    (tv f v h : V →ₗ[D] V) x = x + f x • v := rfl

lemma tv_mul (f f' : V →ₗ[D] D) (v : V) (h : f v = 0) (h' : f' v = 0) :
    tv f v h * tv f' v h' = tv (f + f') v (by simp [h, h']) := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  simp [tv_apply, h, add_smul]
  abel

lemma tv_zero (v : V) : tv (0 : V →ₗ[D] D) v (by simp) = 1 := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  simp [tv_apply]

lemma tv_inv (f : V →ₗ[D] D) (v : V) (h : f v = 0) :
    (tv f v h)⁻¹ = tv (-f) v (by simp [h]) := by
  rw [inv_eq_iff_mul_eq_one, tv_mul]
  simp only [add_neg_cancel]
  exact tv_zero v

lemma tv_mem (f : V →ₗ[D] D) (v : V) (h : f v = 0) (hv : v ≠ 0) : tv f v h ∈ SL D V :=
  Subgroup.subset_closure ⟨f, v, hv, h, fun _ => rfl⟩

/-- the linear map of an element of `SL` -/
def ev (g : SL D V) : V →ₗ[D] V := ((g : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V)

lemma ev_mul (a b : SL D V) (x : V) : ev (a * b) x = ev a (ev b x) := rfl

lemma ev_one (x : V) : ev (1 : SL D V) x = x := rfl

lemma ev_inv_apply (a : SL D V) (x : V) : ev a⁻¹ (ev a x) = x := by
  have h : ev a⁻¹ (ev a x) = ev (a⁻¹ * a) x := rfl
  rw [h, inv_mul_cancel, ev_one]

lemma ev_apply_inv (a : SL D V) (x : V) : ev a (ev a⁻¹ x) = x := by
  have h : ev a (ev a⁻¹ x) = ev (a * a⁻¹) x := rfl
  rw [h, mul_inv_cancel, ev_one]

lemma ev_smul (g : SL D V) (x : V) : g • x = ev g x := rfl

/-- the commutator of two transvections with a common centre -/
lemma tv_comm (g f : V →ₗ[D] D) (v z : V) (hgv : g v = 0) (hfz : f z = 0) (hfv : f v = 0)
    (hgz : g z = 1) :
    tv g v hgv * tv f z hfz * (tv g v hgv)⁻¹ * (tv f z hfz)⁻¹ = tv f v hfv := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  simp [tv_inv, tv_apply, hgv, hfz, hfv, hgz, add_smul]
  abel


/-- the Iwasawa subgroups: elements of `SL` fixing the line `p` pointwise and acting trivially
modulo `p` -/
def Tsub (p : ℙ D V) : Subgroup (SL D V) where
  carrier := {g | (∀ x, ev g x - x ∈ p.submodule) ∧ ∀ w ∈ p.submodule, ev g w = w}
  one_mem' := ⟨fun x => by rw [ev_one, sub_self]; exact zero_mem _, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun x => ?_, fun w hw => ?_⟩
    · have : ev (a * b) x - x = (ev a (ev b x) - ev b x) + (ev b x - x) := by
        rw [ev_mul]; abel
      rw [this]
      exact add_mem (ha1 _) (hb1 x)
    · rw [ev_mul, hb2 w hw, ha2 w hw]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨fun x => ?_, fun w hw => ?_⟩
    · have h1 := ha1 (ev a⁻¹ x)
      rw [ev_apply_inv] at h1
      have h2 : ev a⁻¹ x - x = -(x - ev a⁻¹ x) := by abel
      rw [h2]
      exact neg_mem h1
    · calc ev a⁻¹ w = ev a⁻¹ (ev a w) := by rw [ha2 w hw]
        _ = w := ev_inv_apply a w

lemma Tsub_comm (p : ℙ D V) (a b : SL D V) (ha : a ∈ Tsub p) (hb : b ∈ Tsub p) :
    a * b = b * a := by
  refine Subtype.ext (Units.ext (LinearMap.ext fun x => ?_))
  show ev (a * b) x = ev (b * a) x
  rw [ev_mul, ev_mul]
  have h1 : ev a (ev b x) = ev a x + (ev b x - x) := by
    have h := ha.2 _ (hb.1 x)
    rw [map_sub] at h
    exact (sub_eq_iff_eq_add'.1 h)
  have h2 : ev b (ev a x) = ev b x + (ev a x - x) := by
    have h := hb.2 _ (ha.1 x)
    rw [map_sub] at h
    exact (sub_eq_iff_eq_add'.1 h)
  rw [h1, h2]
  abel

lemma ev_ne_zero (g : SL D V) {v : V} (hv : v ≠ 0) : ev g v ≠ 0 := by
  intro h
  apply hv
  have := ev_inv_apply g v
  rw [h, map_zero] at this
  exact this.symm

lemma smul_mk_eq (g : SL D V) {v : V} (hv : v ≠ 0) :
    g • Projectivization.mk D v hv = Projectivization.mk D (ev g v) (ev_ne_zero g hv) := rfl

lemma mem_submodule_smul (g : SL D V) (p : ℙ D V) (w : V) :
    w ∈ (g • p).submodule ↔ ev g⁻¹ w ∈ p.submodule := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [smul_mk_eq, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      rw [map_smul, ev_inv_apply]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have := congrArg (ev g) ha
      rw [ev_apply_inv, map_smul] at this
      exact this

lemma Tsub_conj_le (g : SL D V) (p : ℙ D V) (h : SL D V) (hh : h ∈ Tsub (g • p)) :
    g⁻¹ * h * g ∈ Tsub p := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun x => ?_, fun w hw => ?_⟩
  · have h3 := (mem_submodule_smul g p _).1 (h1 (ev g x))
    rw [map_sub, ev_inv_apply] at h3
    have : ev (g⁻¹ * h * g) x = ev g⁻¹ (ev h (ev g x)) := rfl
    rw [this]
    exact h3
  · have hw' : ev g w ∈ (g • p).submodule := by
      rw [mem_submodule_smul, ev_inv_apply]
      exact hw
    have : ev (g⁻¹ * h * g) w = ev g⁻¹ (ev h (ev g w)) := rfl
    rw [this, h2 _ hw', ev_inv_apply]

lemma iSup_Tsub : iSup (Tsub : ℙ D V → Subgroup (SL D V)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine Subgroup.closure_induction (p := fun x hx => (⟨x, hx⟩ : SL D V) ∈ iSup Tsub)
    ?_ ?_ ?_ ?_ hx
  · rintro g ⟨f, v, hv, hfv, hg⟩
    refine Subgroup.mem_iSup_of_mem (Projectivization.mk D v hv) ⟨fun x => ?_, fun w hw => ?_⟩
    · rw [Projectivization.submodule_mk]
      have : ev ⟨g, Subgroup.subset_closure ⟨f, v, hv, hfv, hg⟩⟩ x - x = f x • v := by
        show (g : V →ₗ[D] V) x - x = f x • v
        rw [hg x]
        abel
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
      obtain ⟨a, rfl⟩ := hw
      show (g : V →ₗ[D] V) (a • v) = a • v
      rw [hg, map_smul, hfv]
      simp
  · exact one_mem _
  · intro x y hx hy ihx ihy
    exact mul_mem ihx ihy
  · intro x hx ih
    exact inv_mem ih

noncomputable def iw : MulAction.IwasawaStructure (SL D V) (ℙ D V) where
  T := Tsub
  is_comm p := ⟨⟨fun ⟨A, hA⟩ ⟨B, hB⟩ => by simpa using Tsub_comm p A B hA hB⟩⟩
  is_conj g p := by
    ext h
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [MulAut.smul_def, MulAut.inv_apply, MulAut.conj_symm_apply]
    constructor
    · exact Tsub_conj_le g p h
    · intro hk
      have hk' : g⁻¹ * h * g ∈ Tsub (g⁻¹ • g • p) := by
        rw [inv_smul_smul]
        exact hk
      have := Tsub_conj_le g⁻¹ (g • p) (g⁻¹ * h * g) hk'
      simpa [mul_assoc] using this
  is_generator := iSup_Tsub

lemma li2 {x y : V} (h : ∀ s t : D, s • x + t • y = 0 → s = 0 ∧ t = 0) :
    LinearIndependent D ![x, y] := LinearIndependent.pair_iff.2 h

lemma li2_rel {x y : V} (h : LinearIndependent D ![x, y]) :
    ∀ s t : D, s • x + t • y = 0 → s = 0 ∧ t = 0 := LinearIndependent.pair_iff.1 h

lemma li3 {x y z : V} (h : ∀ a b c : D, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent D ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp [Fin.sum_univ_three] at hg
  have := h (g 0) (g 1) (g 2) hg
  fin_cases i <;> simp [this]

lemma li3_rel {x y z : V} (h : LinearIndependent D ![x, y, z]) :
    ∀ a b c : D, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c habc
  have := Fintype.linearIndependent_iff.1 h ![a, b, c] (by simpa [Fin.sum_univ_three] using habc)
  exact ⟨this 0, this 1, this 2⟩

lemma exists_pair (h3 : 3 ≤ Module.rank D V) {v : V} (hv : v ≠ 0) :
    ∃ y : V, ∀ s t : D, s • v + t • y = 0 → s = 0 ∧ t = 0 := by
  have h1 : 1 < Module.rank D V := lt_of_lt_of_le (by norm_num) h3
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank h1 hv
  exact ⟨y, li2_rel hy⟩

lemma exists_triple (h3 : 3 ≤ Module.rank D V) {v : V} (hv : v ≠ 0) :
    ∃ y w : V, ∀ a b c : D, a • v + b • y + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : ((2 : ℕ) : Cardinal) < Module.rank D V := lt_of_lt_of_le (by norm_num) h3
  have h1 : ((1 : ℕ) : Cardinal) < Module.rank D V := lt_of_lt_of_le (by norm_num) h3
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_rank
    (LinearIndependent.of_subsingleton (v := ![v]) 0 hv) h1
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_rank hy h2
  refine ⟨y, w, fun a b c habc => ?_⟩
  have := Fintype.linearIndependent_iff.1 hw ![c, b, a]
    (by simp [Fin.sum_univ_succ]; rw [← habc]; abel)
  exact ⟨this 2, this 1, this 0⟩

lemma exists_ker_vec (h3 : 3 ≤ Module.rank D V) (f : V →ₗ[D] D) {v : V} (hv : v ≠ 0) :
    ∃ z, f z = 0 ∧ ∀ s t : D, s • v + t • z = 0 → s = 0 ∧ t = 0 := by
  obtain ⟨y, w, h⟩ := exists_triple h3 hv
  by_cases hy : f y = 0
  · refine ⟨y, hy, fun s t hst => ?_⟩
    have := h s t 0 (by simpa using hst)
    exact ⟨this.1, this.2.1⟩
  · refine ⟨w - (f w * (f y)⁻¹) • y, ?_, fun s t hst => ?_⟩
    · simp [map_sub, hy]
    · have := h s (-(t * (f w * (f y)⁻¹))) t (by rw [← hst]; simp [smul_sub, smul_smul]; abel)
      exact ⟨this.1, this.2.2⟩

lemma commutator_eq_top (h3 : 3 ≤ Module.rank D V) : commutator (SL D V) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine Subgroup.closure_induction
    (p := fun x hx => (⟨x, hx⟩ : SL D V) ∈ commutator (SL D V)) ?_ ?_ ?_ ?_ hx
  · rintro g ⟨f, v, hv, hfv, hg⟩
    obtain ⟨z, hfz, hz⟩ := exists_ker_vec h3 f hv
    have hz0 : z ≠ 0 := fun h => by
      have := (hz 0 1 (by simp [h])).2
      exact one_ne_zero this
    obtain ⟨gg, hgg⟩ := exists_form ![v, z] (li2 hz) ![0, 1]
    have hgv : gg v = 0 := by simpa using hgg 0
    have hgz : gg z = 1 := by simpa using hgg 1
    have hA := tv_mem gg v hgv hv
    have hB := tv_mem f z hfz hz0
    have key := tv_comm gg f v z hgv hfz hfv hgz
    have hgtv : g = tv f v hfv := Units.ext (LinearMap.ext hg)
    have hgS : g ∈ SL D V := Subgroup.subset_closure ⟨f, v, hv, hfv, hg⟩
    let A : SL D V := ⟨tv gg v hgv, hA⟩
    let B : SL D V := ⟨tv f z hfz, hB⟩
    have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top A) (Subgroup.mem_top B)
    have heq : (⟨g, hgS⟩ : SL D V) = A * B * A⁻¹ * B⁻¹ := by
      apply Subtype.ext
      exact hgtv.trans (key.symm.trans rfl)
    rw [heq]
    exact hmem
  · exact one_mem _
  · intro x y hx hy ihx ihy
    exact mul_mem ihx ihy
  · intro x hx ih
    exact inv_mem ih

lemma ev_eq_zero (g : SL D V) {x : V} (h : ev g x = 0) : x = 0 := by
  have := ev_inv_apply g x
  rw [h, map_zero] at this
  exact this.symm

lemma exists_smul_of_not_pair {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ¬ ∀ s t : D, s • v + t • w = 0 → s = 0 ∧ t = 0) :
    ∃ a : D, a ≠ 0 ∧ w = a • v := by
  obtain ⟨s, t, hst, hnz⟩ : ∃ s t : D, s • v + t • w = 0 ∧ ¬(s = 0 ∧ t = 0) := by
    by_contra hcon
    apply h
    intro s t hst
    by_contra h'
    exact hcon ⟨s, t, hst, h'⟩
  have ht : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul, add_zero] at hst
    exact hnz ⟨(smul_eq_zero.1 hst).resolve_right hv, ht0⟩
  have hs : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_smul, zero_add] at hst
    exact ht ((smul_eq_zero.1 hst).resolve_right hw)
  refine ⟨-(t⁻¹ * s), neg_ne_zero.2 (mul_ne_zero (inv_ne_zero ht) hs), ?_⟩
  have h1 : t • w = -(s • v) := eq_neg_of_add_eq_zero_right hst
  calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = -(t⁻¹ * s) • v := by rw [h1, smul_neg, smul_smul, neg_smul]

lemma step_triple (u a b : V)
    (h : ∀ x y z : D, x • u + y • a + z • b = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    ∃ g : SL D V, ev g u = u ∧ ev g a = b := by
  obtain ⟨f, hf⟩ := exists_form ![u, a, b] (li3 h) ![0, 1, 1]
  have hfu : f u = 0 := by simpa using hf 0
  have hfa : f a = 1 := by simpa using hf 1
  have hfb : f b = 1 := by simpa using hf 2
  have hne : b - a ≠ 0 := by
    intro h0
    have hba : b = a := sub_eq_zero.1 h0
    have := h 0 1 (-1) (by rw [hba]; simp)
    exact one_ne_zero this.2.1
  have hfv : f (b - a) = 0 := by simp [hfb, hfa]
  refine ⟨⟨tv f (b - a) hfv, tv_mem f (b - a) hfv hne⟩, ?_, ?_⟩
  · exact (tv_apply f (b - a) hfv u).trans (by rw [hfu, zero_smul, add_zero])
  · exact (tv_apply f (b - a) hfv a).trans (by rw [hfa, one_smul]; abel)

lemma move_indep {a b : V} (hab : ∀ s t : D, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ g : SL D V, ev g a = b := by
  obtain ⟨f, hf⟩ := exists_form ![a, b] (li2 hab) ![1, 1]
  have hfa : f a = 1 := by simpa using hf 0
  have hfb : f b = 1 := by simpa using hf 1
  have hne : b - a ≠ 0 := by
    intro h0
    have hba : b = a := sub_eq_zero.1 h0
    have := hab 1 (-1) (by rw [hba]; simp)
    exact one_ne_zero this.1
  have hfv : f (b - a) = 0 := by simp [hfb, hfa]
  refine ⟨⟨tv f (b - a) hfv, tv_mem f (b - a) hfv hne⟩, ?_⟩
  exact (tv_apply f (b - a) hfv a).trans (by rw [hfa, one_smul]; abel)

lemma exists_move (h3 : 3 ≤ Module.rank D V) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : SL D V, ev g a = b := by
  by_cases hab : ∀ s t : D, s • a + t • b = 0 → s = 0 ∧ t = 0
  · exact move_indep hab
  · obtain ⟨c, hc, hbc⟩ := exists_smul_of_not_pair ha hb hab
    obtain ⟨z, hz⟩ := exists_pair h3 ha
    obtain ⟨g1, hg1⟩ := move_indep (a := a) (b := z) hz
    have hzb : ∀ s t : D, s • z + t • b = 0 → s = 0 ∧ t = 0 := by
      intro s t hst
      rw [hbc, smul_smul] at hst
      have := hz (t * c) s (by rw [← hst, add_comm])
      exact ⟨this.2, (mul_eq_zero.1 this.1).resolve_right hc⟩
    obtain ⟨g2, hg2⟩ := move_indep hzb
    exact ⟨g2 * g1, by rw [ev_mul, hg1, hg2]⟩

lemma exists_fix (h3 : 3 ≤ Module.rank D V) {u a : V}
    (hua : ∀ s t : D, s • u + t • a = 0 → s = 0 ∧ t = 0) :
    ∃ w : V, ∀ x y z : D, x • u + y • a + z • w = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  have h2 : ((2 : ℕ) : Cardinal) < Module.rank D V := lt_of_lt_of_le (by norm_num) h3
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_rank (li2 hua) h2
  refine ⟨w, fun x y z hxyz => ?_⟩
  have := Fintype.linearIndependent_iff.1 hw ![z, x, y]
    (by simp [Fin.sum_univ_succ]; rw [← hxyz]; abel)
  exact ⟨this 1, this 2, this 0⟩

lemma exists_fix_move (h3 : 3 ≤ Module.rank D V) {u a b : V}
    (hua : ∀ s t : D, s • u + t • a = 0 → s = 0 ∧ t = 0)
    (hub : ∀ s t : D, s • u + t • b = 0 → s = 0 ∧ t = 0) :
    ∃ g : SL D V, ev g u = u ∧ ev g a = b := by
  by_cases htri : ∀ x y z : D, x • u + y • a + z • b = 0 → x = 0 ∧ y = 0 ∧ z = 0
  · exact step_triple u a b htri
  · obtain ⟨x, y, z, hrel, hnz⟩ : ∃ x y z : D, x • u + y • a + z • b = 0 ∧
        ¬(x = 0 ∧ y = 0 ∧ z = 0) := by
      by_contra hcon
      apply htri
      intro x y z hxyz
      by_contra h'
      exact hcon ⟨x, y, z, hxyz, h'⟩
    have hz : z ≠ 0 := by
      intro hz0
      apply hnz
      rw [hz0, zero_smul, add_zero] at hrel
      have := hua x y hrel
      exact ⟨this.1, this.2, hz0⟩
    have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, zero_smul, add_zero] at hrel
      exact hz (hub x z hrel).2
    obtain ⟨w, hw⟩ := exists_fix h3 hua
    obtain ⟨g1, hg1u, hg1a⟩ := step_triple u a w hw
    have hzb : z • b = -(x • u + y • a) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hrel
    have hwb : ∀ s t r : D, s • u + t • w + r • b = 0 → s = 0 ∧ t = 0 ∧ r = 0 := by
      intro s t r hstr
      have hrb : r • b = -((r * z⁻¹ * x) • u) - (r * z⁻¹ * y) • a := by
        calc r • b = (r * z⁻¹) • (z • b) := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
          _ = -((r * z⁻¹ * x) • u) - (r * z⁻¹ * y) • a := by
              rw [hzb, smul_neg, smul_add, smul_smul, smul_smul]
              abel
      rw [hrb] at hstr
      have := hw (s - r * z⁻¹ * x) (-(r * z⁻¹ * y)) t (by
        rw [← hstr, sub_smul, neg_smul]
        abel)
      have hr : r = 0 := by
        have h0 : r * z⁻¹ * y = 0 := neg_eq_zero.1 this.2.1
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact (mul_eq_zero.1 h1).resolve_right (inv_ne_zero hz)
        · exact absurd h1 hy
      refine ⟨?_, this.2.2, hr⟩
      have := this.1
      rw [hr] at this
      simpa using this
    obtain ⟨g2, hg2u, hg2w⟩ := step_triple u w b hwb
    exact ⟨g2 * g1, by rw [ev_mul, hg1u, hg2u], by rw [ev_mul, hg1a, hg2w]⟩

lemma exists_pair_move (h3 : 3 ≤ Module.rank D V) {u w u' w' : V}
    (h1 : ∀ s t : D, s • u + t • w = 0 → s = 0 ∧ t = 0)
    (h2 : ∀ s t : D, s • u' + t • w' = 0 → s = 0 ∧ t = 0) :
    ∃ g : SL D V, ev g u = u' ∧ ev g w = w' := by
  have hu : u ≠ 0 := by
    intro h0
    exact one_ne_zero (h1 1 0 (by simp [h0])).1
  have hu' : u' ≠ 0 := by
    intro h0
    exact one_ne_zero (h2 1 0 (by simp [h0])).1
  obtain ⟨g1, hg1⟩ := exists_move h3 hu hu'
  have h3' : ∀ s t : D, s • u' + t • ev g1 w = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    apply h1 s t
    apply ev_eq_zero g1
    rw [map_add, map_smul, map_smul, hg1]
    exact hst
  obtain ⟨g2, hg2u, hg2w⟩ := exists_fix_move h3 h3' h2
  exact ⟨g2 * g1, by rw [ev_mul, hg1, hg2u], by rw [ev_mul, hg2w]⟩

lemma smul_eq_of_ev (g : SL D V) (p p' : ℙ D V) (h : ev g p.rep = p'.rep) : g • p = p' := by
  conv_lhs => rw [← Projectivization.mk_rep p]
  rw [smul_mk_eq]
  conv_rhs => rw [← Projectivization.mk_rep p']
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, h]⟩

lemma two_trans (h3 : 3 ≤ Module.rank D V) :
    ∀ {a b c d : ℙ D V}, a ≠ b → c ≠ d → ∃ g : SL D V, g • a = c ∧ g • b = d := by
  intro a b c d hab hcd
  have h1 := Projectivization.linearIndependent_pair_iff_ne.2 hab
  have h2 := Projectivization.linearIndependent_pair_iff_ne.2 hcd
  obtain ⟨g, hg1, hg2⟩ := exists_pair_move h3 (li2_rel h1) (li2_rel h2)
  exact ⟨g, smul_eq_of_ev g a c hg1, smul_eq_of_ev g b d hg2⟩

end aux

section aux2

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma nontrivial_of_rank (h3 : 3 ≤ Module.rank D V) : Nontrivial V :=
  rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) h3)

lemma central_fixes (h3 : 3 ≤ Module.rank D V) {z : SL D V}
    (hz : z ∈ Subgroup.center (SL D V)) (p : ℙ D V) : z • p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨u, hu⟩ := exists_pair h3 hv
    obtain ⟨f, hf⟩ := exists_form ![v, u] (li2 hu) ![0, 1]
    have hfv : f v = 0 := by simpa using hf 0
    have hfu : f u = 1 := by simpa using hf 1
    let τ : SL D V := ⟨tv f v hfv, tv_mem f v hfv hv⟩
    have hcomm := Subgroup.mem_center_iff.1 hz τ
    have h1 : ev (τ * z) u = ev (z * τ) u := by rw [hcomm]
    have hτ : ∀ x, ev τ x = x + f x • v := fun x => rfl
    rw [ev_mul, ev_mul, hτ, hτ u, hfu, one_smul, map_add] at h1
    have h2 : ev z v = f (ev z u) • v := (add_left_cancel h1).symm
    rw [smul_mk_eq, Projectivization.mk_eq_mk_iff']
    exact ⟨f (ev z u), h2.symm⟩

lemma eig_eq {z : SL D V} (hz : ∀ v : V, v ≠ 0 → ∃ c : D, ev z v = c • v)
    {v w : V} {c d : D} (hvw : ∀ s t : D, s • v + t • w = 0 → s = 0 ∧ t = 0)
    (hc : ev z v = c • v) (hd : ev z w = d • w) : c = d := by
  have hne : v + w ≠ 0 := by
    intro h0
    have := hvw 1 1 (by simpa using h0)
    exact one_ne_zero this.1
  obtain ⟨e, he⟩ := hz (v + w) hne
  rw [map_add, hc, hd, smul_add] at he
  have h0 : (c - e) • v + (d - e) • w = 0 := by
    rw [sub_smul, sub_smul]
    have := sub_eq_zero.2 he
    rw [← this]
    abel
  have := hvw _ _ h0
  exact (sub_eq_zero.1 this.1).trans (sub_eq_zero.1 this.2).symm

lemma central_of_fix (h3 : 3 ≤ Module.rank D V) {z : SL D V} (hz : ∀ p : ℙ D V, z • p = p) :
    z ∈ Subgroup.center (SL D V) := by
  have hz' : ∀ v : V, v ≠ 0 → ∃ c : D, ev z v = c • v := fun v hv => by
    have := hz (Projectivization.mk D v hv)
    rw [smul_mk_eq, Projectivization.mk_eq_mk_iff'] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩
  have := nontrivial_of_rank h3
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  obtain ⟨c0, hc0⟩ := hz' v0 hv0
  have hall : ∀ x, ev z x = c0 • x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨d, hd⟩ := hz' x hx
      have : c0 = d := by
        by_cases hind : ∀ s t : D, s • v0 + t • x = 0 → s = 0 ∧ t = 0
        · exact eig_eq hz' hind hc0 hd
        · obtain ⟨a, ha, hxa⟩ := exists_smul_of_not_pair hv0 hx hind
          obtain ⟨u, hu⟩ := exists_pair h3 hv0
          have hu0 : u ≠ 0 := by
            intro h0
            exact one_ne_zero (hu 0 1 (by simp [h0])).2
          obtain ⟨e, he⟩ := hz' u hu0
          have h1 : c0 = e := eig_eq hz' hu hc0 he
          have hxu : ∀ s t : D, s • x + t • u = 0 → s = 0 ∧ t = 0 := by
            intro s t hst
            rw [hxa, smul_smul] at hst
            have := hu (s * a) t hst
            exact ⟨(mul_eq_zero.1 this.1).resolve_right ha, this.2⟩
          have h2 : d = e := eig_eq hz' hxu hd he
          rw [h1, h2]
      rw [hd, this]
  rw [Subgroup.mem_center_iff]
  intro h
  refine Subtype.ext (Units.ext (LinearMap.ext fun x => ?_))
  show ev (h * z) x = ev (z * h) x
  rw [ev_mul, ev_mul, hall x, hall (ev h x), map_smul]

lemma not_central (h3 : 3 ≤ Module.rank D V) : ∃ g : SL D V, g ∉ Subgroup.center (SL D V) := by
  have := nontrivial_of_rank h3
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨u, hu⟩ := exists_pair h3 hv
  have hu0 : u ≠ 0 := by
    intro h0
    exact one_ne_zero (hu 0 1 (by simp [h0])).2
  obtain ⟨f, hf⟩ := exists_form ![v, u] (li2 hu) ![0, 1]
  have hfv : f v = 0 := by simpa using hf 0
  have hfu : f u = 1 := by simpa using hf 1
  refine ⟨⟨tv f v hfv, tv_mem f v hfv hv⟩, fun hc => ?_⟩
  have := central_fixes h3 hc (Projectivization.mk D u hu0)
  rw [smul_mk_eq, Projectivization.mk_eq_mk_iff'] at this
  obtain ⟨a, ha⟩ := this
  have h1 : ev ⟨tv f v hfv, tv_mem f v hfv hv⟩ u = u + v := by
    show u + f u • v = u + v
    rw [hfu, one_smul]
  rw [h1] at ha
  have := hu (-1) (a - 1) (by rw [sub_smul, neg_smul, one_smul, one_smul, ha]; abel)
  exact neg_ne_zero.2 one_ne_zero this.1

theorem final (h3 : 3 ≤ Module.rank D V) :
    IsSimpleGroup (SL D V ⧸ Subgroup.center (SL D V)) := by
  have : MulAction.IsMultiplyPretransitive (SL D V) (ℙ D V) 2 :=
    MulAction.is_two_pretransitive_iff.2 (two_trans h3)
  have : MulAction.IsPreprimitive (SL D V) (ℙ D V) :=
    MulAction.isPreprimitive_of_is_two_pretransitive inferInstance
  have : Nontrivial (SL D V ⧸ Subgroup.center (SL D V)) := by
    obtain ⟨g, hg⟩ := not_central h3
    exact ⟨⟨(g : SL D V ⧸ Subgroup.center (SL D V)), 1,
      fun h => hg ((QuotientGroup.eq_one_iff g).1 h)⟩⟩
  refine IsSimpleGroup.mk ?_
  intro N nN
  let N' : Subgroup (SL D V) := N.comap (QuotientGroup.mk' (Subgroup.center (SL D V)))
  have : N'.Normal := nN.comap _
  by_cases hfix : MulAction.fixedPoints N' (ℙ D V) = Set.univ
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro n hn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
    have hgN : g ∈ N' := hn
    have hfg : ∀ p : ℙ D V, g • p = p := fun p =>
      (Set.eq_univ_iff_forall.mp hfix p) ⟨g, hgN⟩
    exact (QuotientGroup.eq_one_iff g).2 (central_of_fix h3 hfg)
  · right
    have hcomm := (iw (D := D) (V := V)).commutator_le N' hfix
    rw [commutator_eq_top h3, top_le_iff] at hcomm
    rw [eq_top_iff]
    intro n _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
    have : g ∈ N' := by rw [hcomm]; exact Subgroup.mem_top g
    exact this

end aux2

theorem OMA.solution : type_of% @OMA.S_mo_432424.main := by
  intro D V _ _ _ h3
  exact final h3
