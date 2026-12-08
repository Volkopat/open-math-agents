import OMAStatements.S_mo_347353

open OMA.S_mo_347353

noncomputable def wCore {X I : Type} [TopologicalSpace X] (A : CanonicalCharts X I) (k : ℕ) :
    VectorBundleCore ℂ X ℂ I where
  baseSet i := (A.chart i).source
  isOpen_baseSet i := (A.chart i).open_source
  indexAt := A.chartAt
  mem_baseSet_at := A.mem_chartAt
  coordChange i j x := (A.jacobian i j x ^ k) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x hx v := by simp [A.jacobian_self i x hx]
  continuousOn_coordChange i j :=
    ((A.continuousOn_jacobian i j).pow k).smul continuousOn_const
  coordChange_comp i j l x hx v := by
    have h := A.jacobian_comp i j l x hx
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_pow, h]

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I _ A g jets hcont hana htrans
  set k := g * (g + 1) / 2 with hk
  let L := wCore A k
  have hL : ∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ k * v := by
    intro i j x v
    simp [L, wCore]
  let s : ∀ x, L.Fiber x := fun x => wronskian jets (A.chartAt x) x
  have hloc : ∀ i x, x ∈ A.domain i → (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x := by
    intro i x hx
    rw [VectorBundleCore.localTriv_apply]
    show L.coordChange (A.chartAt x) i x (wronskian jets (A.chartAt x) x) = _
    rw [hL]
    exact (htrans (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  refine ⟨L, s, rfl, hL, ?_, hloc, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x0
    let T := L.localTriv (A.chartAt x0)
    have hx0 : x0 ∈ A.domain (A.chartAt x0) := A.mem_chartAt x0
    have hopen : IsOpen (A.domain (A.chartAt x0)) := (A.chart _).open_source
    refine T.continuousAt_of_comp_left (f := fun x => Bundle.TotalSpace.mk' ℂ x (s x))
      continuousAt_id (by show x0 ∈ T.baseSet; rw [← L.baseSet_at]; exact hx0) ?_
    have h2 : ContinuousAt (fun x => wronskian jets (A.chartAt x0) x) x0 :=
      (hcont (A.chartAt x0)).continuousAt (hopen.mem_nhds hx0)
    have h3 : ContinuousAt (fun x => (T (Bundle.TotalSpace.mk' ℂ x (s x))).2) x0 := by
      refine h2.congr ?_
      filter_upwards [hopen.mem_nhds hx0] with x hx
      exact (hloc _ x hx).symm
    exact continuousAt_id.prodMk h3
  · intro i
    have h1 := hana i
    refine AnalyticOnNhd.congr (A.chart i).open_target h1 ?_
    intro z hz
    exact (hloc i _ ((A.chart i).map_target hz)).symm
  · intro i j
    have h := (A.analytic_jacobian i j).pow k
    have hopen : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
      (A.chart i).continuousOn_symm.isOpen_inter_preimage (A.chart i).open_target
        (A.chart j).open_source
    refine h.congr hopen ?_
    intro z _
    simp only [hL, mul_one, Pi.pow_apply]
  · intro C i x hC
    have e : wronskian (fun j y => C * jets j y) i x = C.det * wronskian jets i x := by
      simp [wronskian, Matrix.det_mul]
    refine ⟨e, ?_⟩
    rw [e]
    simp [hC]
