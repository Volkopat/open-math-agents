import OMAStatements.S_mo_352704

open OMA.S_mo_352704 Filter Topology

namespace OMA.Aux352704

variable {X : Type*} [TopologicalSpace X]

lemma joint_cont : Continuous fun p : X × ZeroAtInftyContinuousMap X ℝ => p.2 p.1 := by
  refine continuous_prod_of_continuous_lipschitzWith' (fun p : X × ZeroAtInftyContinuousMap X ℝ => p.2 p.1) 1 ?_ ?_
  · intro x
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    simp only [NNReal.coe_one, one_mul]
    rw [Real.dist_eq]
    have := (ZeroAtInftyContinuousMap.isometry_toBCF).dist_eq g h
    rw [← this]
    have h2 := BoundedContinuousFunction.dist_coe_le_dist (f := g.toBCF) (g := h.toBCF) x
    simpa [Real.dist_eq] using h2
  · intro g
    exact g.continuous

lemma dom (S : Set (ZeroAtInftyContinuousMap X ℝ)) (hS : IsCompact S) (R : ℝ) (hR : 0 ≤ R)
    (hSR : ∀ f ∈ S, ‖f‖ ≤ R) :
    ∃ s : ZeroAtInftyContinuousMap X ℝ, (∀ f ∈ S, ∀ x, |f x| ≤ s x) ∧ ∀ x, 0 ≤ s x ∧ s x ≤ R := by
  have hc : Continuous fun x : X => sSup ((fun g : ZeroAtInftyContinuousMap X ℝ => |g x|) '' S) := by
    have := IsCompact.continuous_sSup (f := fun (x : X) (g : ZeroAtInftyContinuousMap X ℝ) => |g x|)
      hS (by
        have := joint_cont (X := X)
        exact (continuous_abs.comp this))
    simpa [Set.image] using this
  have hbd : ∀ x, ∀ f ∈ S, |f x| ≤ R := fun x f hf => by
    have := hSR f hf
    have h2 : ‖f x‖ ≤ ‖f‖ := by
      have := BoundedContinuousFunction.norm_coe_le_norm f.toBCF x
      simpa using this
    simpa using h2.trans this
  have hle : ∀ x, ∀ f ∈ S, |f x| ≤ sSup ((fun g : ZeroAtInftyContinuousMap X ℝ => |g x|) '' S) := by
    intro x f hf
    exact le_csSup ⟨R, by rintro _ ⟨g, hg, rfl⟩; exact hbd x g hg⟩ ⟨f, hf, rfl⟩
  have hnn : ∀ x, 0 ≤ sSup ((fun g : ZeroAtInftyContinuousMap X ℝ => |g x|) '' S) := by
    intro x
    exact Real.sSup_nonneg (by rintro _ ⟨g, _, rfl⟩; exact abs_nonneg _)
  have hlR : ∀ x, sSup ((fun g : ZeroAtInftyContinuousMap X ℝ => |g x|) '' S) ≤ R := by
    intro x
    exact Real.sSup_le (by rintro _ ⟨g, hg, rfl⟩; exact hbd x g hg) hR
  have hz : Tendsto (fun x : X => sSup ((fun g : ZeroAtInftyContinuousMap X ℝ => |g x|) '' S))
      (cocompact X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, htS, htf, hcov⟩ := hS.finite_cover_balls (e := ε / 3) (by positivity)
    have hev : ∀ᶠ x in cocompact X, ∀ g ∈ t, |g x| < ε / 3 := by
      rw [htf.eventually_all]
      intro g _
      have := (zero_at_infty g).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0:ℝ) < ε / 3))
      filter_upwards [this] with x hx
      simpa using hx
    filter_upwards [hev] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn x)]
    refine lt_of_le_of_lt (Real.sSup_le (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, hj, hgj⟩ := Set.mem_iUnion₂.mp (hcov hg)
      have h1 : |g x - j x| ≤ ‖g - j‖ := by
        have := BoundedContinuousFunction.norm_coe_le_norm (g - j).toBCF x
        simpa using this
      have h2 : ‖g - j‖ < ε / 3 := by simpa [dist_eq_norm] using hgj
      have h3 := hx j hj
      calc |g x| ≤ |g x - j x| + |j x| := by
            have := abs_sub_abs_le_abs_sub (g x) (j x); linarith
        _ ≤ ε / 3 + ε / 3 := by linarith) (by positivity)) (by linarith)
  refine ⟨⟨⟨_, hc⟩, hz⟩, ?_, fun x => ⟨hnn x, hlR x⟩⟩
  intro f hf x
  exact hle x f hf

lemma norm_le_of_forall (s : ZeroAtInftyContinuousMap X ℝ) (R : ℝ) (hR : 0 ≤ R) (h : ∀ x, |s x| ≤ R) :
    ‖s‖ ≤ R := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hR).2 (fun x => by simpa using h x)

lemma pos_abs (ν : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ))
    (hν : ∀ f : ZeroAtInftyContinuousMap X ℝ, (∀ x, 0 ≤ f x) → 0 ≤ ν f)
    (g s : ZeroAtInftyContinuousMap X ℝ) (h : ∀ x, |g x| ≤ s x) : |ν g| ≤ ν s := by
  have h1 := hν (s - g) (fun x => by have := (abs_le.mp (h x)).2; simp only [ZeroAtInftyContinuousMap.sub_apply]; linarith)
  have h2 := hν (s + g) (fun x => by have := (abs_le.mp (h x)).1; simp only [ZeroAtInftyContinuousMap.add_apply]; linarith)
  rw [map_sub] at h1
  rw [map_add] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma core {ι : Type*} (l : Filter ι) (ν : ι → StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ))
    (μ : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ))
    (hν : ∀ i, ∀ f : ZeroAtInftyContinuousMap X ℝ, (∀ x, 0 ≤ f x) → 0 ≤ ν i f)
    (hμ : ∀ f : ZeroAtInftyContinuousMap X ℝ, (∀ x, 0 ≤ f x) → 0 ≤ μ f)
    (hw : ∀ f, Tendsto (fun i => ν i f) l (𝓝 (μ f)))
    (K : Set (ZeroAtInftyContinuousMap X ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ f ∈ K, |ν i f - μ f| < ε := by
  set M := ‖μ‖ with hM
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg μ
  set δ := ε / (8 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hMδ : M * δ ≤ ε / 8 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (e := δ) hδ0
  let S : Set (ZeroAtInftyContinuousMap X ℝ) :=
    ⋃ g ∈ t, (fun f => f - g) '' (K ∩ Metric.closedBall g δ)
  have hS : IsCompact S := by
    refine htf.isCompact_biUnion (fun g _ => ?_)
    exact (hK.inter_right Metric.isClosed_closedBall).image (continuous_id.sub continuous_const)
  have hSR : ∀ f ∈ S, ‖f‖ ≤ δ := by
    intro f hf
    obtain ⟨g, _, hf⟩ := Set.mem_iUnion₂.mp hf
    obtain ⟨f', ⟨_, hf'⟩, rfl⟩ := hf
    simpa [dist_eq_norm] using hf'
  obtain ⟨s, hs1, hs2⟩ := dom S hS δ hδ0.le hSR
  have hsn : ‖s‖ ≤ δ := norm_le_of_forall s δ hδ0.le (fun x => by
    rw [abs_of_nonneg (hs2 x).1]; exact (hs2 x).2)
  have hμs : μ s ≤ ε / 8 := by
    calc μ s ≤ ‖μ s‖ := le_abs_self _
      _ ≤ M * ‖s‖ := μ.le_opNorm s
      _ ≤ M * δ := by gcongr
      _ ≤ ε / 8 := hMδ
  have e1 : ∀ᶠ i in l, ν i s < μ s + ε / 4 :=
    (hw s).eventually (Iio_mem_nhds (by linarith))
  have e2 : ∀ᶠ i in l, ∀ g ∈ t, |ν i g - μ g| < ε / 4 := by
    rw [htf.eventually_all]
    intro g _
    have := (hw g).eventually (Metric.ball_mem_nhds (μ g) (by positivity : (0:ℝ) < ε / 4))
    filter_upwards [this] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [e1, e2] with i h1 h2 f hf
  obtain ⟨g, hg, hfg⟩ := Set.mem_iUnion₂.mp (hcov hf)
  have hmem : f - g ∈ S :=
    Set.mem_iUnion₂.mpr ⟨g, hg, f, ⟨hf, Metric.mem_closedBall'.mpr (Metric.mem_ball'.mp hfg).le⟩, rfl⟩
  have hb := hs1 _ hmem
  have a1 := pos_abs (ν i) (hν i) _ s hb
  have a2 := pos_abs μ hμ _ s hb
  have a3 := h2 g hg
  rw [map_sub] at a1 a2
  rw [abs_le] at a1 a2
  rw [abs_lt]
  obtain ⟨a1l, a1r⟩ := a1
  obtain ⟨a2l, a2r⟩ := a2
  obtain ⟨a3l, a3r⟩ := abs_lt.mp a3
  constructor <;> linarith


lemma hard_dir (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    Continuous[TopologicalSpace.induced
      (fun μ : PosMeas X => (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ)))
      inferInstance, inferInstance]
      (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1) := by
  let T1 : TopologicalSpace (PosMeas X) := TopologicalSpace.induced
      (fun μ : PosMeas X => (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ)))
      inferInstance
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn]
  intro K hK
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hT : Continuous (fun μ : PosMeas X =>
      (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ))) :=
    continuous_induced_dom
  have hw : ∀ f : ZeroAtInftyContinuousMap X ℝ, Tendsto (fun i : PosMeas X => i.1 f)
      (𝓝 μ) (𝓝 (μ.1 f)) := fun f =>
    ((WeakDual.eval_continuous f).comp hT).tendsto μ
  have := core (𝓝 μ) (fun i : PosMeas X => i.1) μ.1 (fun i => i.2) μ.2 hw K hK ε hε
  filter_upwards [this] with i hi f hf
  rw [Real.dist_eq, abs_sub_comm]
  exact hi f hf

lemma easy_dir (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    Continuous[TopologicalSpace.induced
      (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1) inferInstance, inferInstance]
      (fun μ : PosMeas X => (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ))) := by
  let T2 : TopologicalSpace (PosMeas X) := TopologicalSpace.induced
      (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1) inferInstance
  have hc : Continuous (fun A : UniformConvergenceCLM (RingHom.id ℝ) ℝ
      {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} =>
      (StrongDual.toWeakDual (A : StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ)) :
        WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ))) := by
    refine WeakDual.continuous_of_continuous_eval (fun f => ?_)
    exact (continuous_eval_const (F := UniformConvergenceCLM (RingHom.id ℝ) ℝ
      {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S}) (x := f) :
      Continuous fun A : UniformConvergenceCLM (RingHom.id ℝ) ℝ
      {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} => A f)
  have hT : Continuous (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM
      (RingHom.id ℝ) ℝ {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1) :=
    continuous_induced_dom
  exact hc.comp hT

end OMA.Aux352704

theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  intro X _ _ _
  apply le_antisymm
  · rw [← continuous_id_iff_le, continuous_induced_rng]
    exact OMA.Aux352704.hard_dir X
  · rw [← continuous_id_iff_le, continuous_induced_rng]
    exact OMA.Aux352704.easy_dir X
