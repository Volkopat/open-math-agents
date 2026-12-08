import OMAStatements.S_mo_95260

open OMA.S_mo_95260
open Set Topology

namespace Mo95260

lemma clamp_mem (x : ℝ) :
    max (-1) (min x 0) ∈ Icc (-1 : ℝ) 0 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma quadrature_step (A a : ℝ) (h : ℝ → ℝ) :
    ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) →
      quadrature A a h (n + 1) x = quadrature A a h n x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      change h (max (-1) (min x 0)) +
          A * (∫ t in (0 : ℝ)..max x 0,
            (quadrature A a h 0 (t - 1)) ^ a) =
        h (max (-1) (min x 0))
      have hx0 : x ≤ (0 : ℝ) := by simpa using hx
      rw [max_eq_right hx0]
      simp
  | succ n ih =>
      intro x hx
      have hxmax : max x 0 ≤ ((n + 1 : ℕ) : ℝ) :=
        max_le hx (by positivity)
      have hint :
          (∫ t in (0 : ℝ)..max x 0,
              (quadrature A a h (n + 1) (t - 1)) ^ a) =
            ∫ t in (0 : ℝ)..max x 0,
              (quadrature A a h n (t - 1)) ^ a := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_max_right x 0)] at ht
        have htln : t - 1 ≤ (n : ℝ) := by
          have hle : t ≤ ((n + 1 : ℕ) : ℝ) := ht.2.trans hxmax
          push_cast at hle
          linarith
        change (quadrature A a h (n + 1) (t - 1)) ^ a =
          (quadrature A a h n (t - 1)) ^ a
        rw [ih (t - 1) htln]
      change h (max (-1) (min x 0)) +
          A * (∫ t in (0 : ℝ)..max x 0,
            (quadrature A a h (n + 1) (t - 1)) ^ a) =
        h (max (-1) (min x 0)) +
          A * (∫ t in (0 : ℝ)..max x 0,
            (quadrature A a h n (t - 1)) ^ a)
      rw [hint]

lemma quadrature_stable (A a : ℝ) (h : ℝ → ℝ) {n m : ℕ} (hnm : n ≤ m)
    {x : ℝ} (hx : x ≤ (n : ℝ)) :
    quadrature A a h m x = quadrature A a h n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => rfl
  | succ k ih =>
      have hnk : n ≤ n + k := by omega
      have hxk : x ≤ ((n + k : ℕ) : ℝ) := by
        apply hx.trans
        exact_mod_cast hnk
      rw [Nat.add_succ, quadrature_step A a h (n + k) x hxk, ih hnk]

lemma quadrature_continuous (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a)
    (hh : ContinuousOn h (Icc (-1) 0)) :
    ∀ n, Continuous (quadrature A a h n) := by
  have hclamp : Continuous (fun x : ℝ => max (-1) (min x 0)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hpow : Continuous (fun z : ℝ => z ^ a) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact Real.continuousAt_rpow_const z a (Or.inr ha.le)
  have hzero : Continuous (quadrature A a h 0) := by
    change Continuous (fun x : ℝ => h (max (-1) (min x 0)))
    simpa only [Function.comp_def] using
      hh.comp_continuous hclamp clamp_mem
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
      have hcomp : Continuous (fun t : ℝ => quadrature A a h n (t - 1)) :=
        ih.comp (continuous_id.sub continuous_const)
      have hf : Continuous (fun t : ℝ => (quadrature A a h n (t - 1)) ^ a) :=
        hpow.comp hcomp
      have hF : Continuous (fun z : ℝ =>
          ∫ t in (0 : ℝ)..z, (quadrature A a h n (t - 1)) ^ a) := by
        rw [continuous_iff_continuousAt]
        intro z
        exact (intervalIntegral.integral_hasDerivAt_right
          (hf.intervalIntegrable 0 z)
          hf.stronglyMeasurable.stronglyMeasurableAtFilter
          hf.continuousAt).continuousAt
      have hI : Continuous (fun x : ℝ =>
          ∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a) :=
        hF.comp (continuous_id.max continuous_const)
      change Continuous
        (quadrature A a h 0 + (fun x : ℝ =>
          A * (∫ t in (0 : ℝ)..max x 0,
            (quadrature A a h n (t - 1)) ^ a)))
      exact hzero.add (continuous_const.mul hI)

lemma quadrature_pos (A a : ℝ) (h : ℝ → ℝ) (hA : 0 < A)
    (hp : ∀ x ∈ Icc (-1 : ℝ) 0, 0 < h x) :
    ∀ (n : ℕ) (x : ℝ), -1 ≤ x → 0 < quadrature A a h n x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      exact hp _ (clamp_mem x)
  | succ n ih =>
      intro x hx
      have hint :
          0 ≤ ∫ t in (0 : ℝ)..max x 0,
            (quadrature A a h n (t - 1)) ^ a := by
        apply intervalIntegral.integral_nonneg (le_max_right x 0)
        intro t ht
        have ht' : -1 ≤ t - 1 := by
          linarith [ht.1]
        exact (Real.rpow_pos_of_pos (ih (t - 1) ht') a).le
      simp only [quadrature]
      exact add_pos_of_pos_of_nonneg (hp _ (clamp_mem x))
        (mul_nonneg hA.le hint)

lemma quadrature_hasDerivAt (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a)
    (hh : ContinuousOn h (Icc (-1) 0)) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (quadrature A a h (n + 1))
      (A * (quadrature A a h n (x - 1)) ^ a) x := by
  let f : ℝ → ℝ := fun t => (quadrature A a h n (t - 1)) ^ a
  have hf : Continuous f := by
    have hpow : Continuous (fun z : ℝ => z ^ a) := by
      rw [continuous_iff_continuousAt]
      intro z
      exact Real.continuousAt_rpow_const z a (Or.inr ha.le)
    exact hpow.comp ((quadrature_continuous A a h ha hh n).comp
      (continuous_id.sub continuous_const))
  have hderivInt : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..z, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt
  have heq :
      (fun z : ℝ => ∫ t in (0 : ℝ)..max z 0, f t) =ᶠ[𝓝 x]
        (fun z : ℝ => ∫ t in (0 : ℝ)..z, f t) := by
    filter_upwards [eventually_gt_nhds hx] with z hz
    rw [max_eq_left hz.le]
  have hcomp : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..max z 0, f t) (f x) x :=
    heq.hasDerivAt_iff.mpr hderivInt
  have heqbase :
      quadrature A a h 0 =ᶠ[𝓝 x] (fun _ : ℝ => h 0) := by
    filter_upwards [eventually_gt_nhds hx] with z hz
    change h (max (-1) (min z 0)) = h 0
    rw [min_eq_right hz.le]
    norm_num
  have hbase : HasDerivAt (quadrature A a h 0) 0 x :=
    heqbase.hasDerivAt_iff.mpr (hasDerivAt_const x (h 0))
  change HasDerivAt
    (quadrature A a h 0 + (fun z : ℝ =>
      A * (∫ t in (0 : ℝ)..max z 0, f t)))
    (A * f x) x
  simpa only [zero_add] using hbase.add (hcomp.const_mul A)

noncomputable def delayedSolution (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  quadrature A a h ⌈x⌉₊ x

lemma delayedSolution_eq (A a : ℝ) (h : ℝ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ≤ (n : ℝ)) :
    delayedSolution A a h x = quadrature A a h n x := by
  change quadrature A a h ⌈x⌉₊ x = quadrature A a h n x
  exact (quadrature_stable A a h (Nat.ceil_le.mpr hx) (Nat.le_ceil x)).symm

lemma delayedSolution_eventuallyEq (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    delayedSolution A a h =ᶠ[𝓝 x] quadrature A a h (⌈x⌉₊ + 1) := by
  have hxle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hxlt : (⌈x⌉₊ : ℝ) < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self ⌈x⌉₊
  have hx : x < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := hxle.trans_lt hxlt
  filter_upwards [eventually_lt_nhds hx] with z hz
  exact delayedSolution_eq A a h (le_of_lt hz)

lemma delayedSolution_continuous (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a)
    (hh : ContinuousOn h (Icc (-1) 0)) :
    Continuous (delayedSolution A a h) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hq : ContinuousAt (quadrature A a h (⌈x⌉₊ + 1)) x :=
    (quadrature_continuous A a h ha hh (⌈x⌉₊ + 1)).continuousAt
  exact (continuousAt_congr (delayedSolution_eventuallyEq A a h x)).mpr hq

lemma delayedSolution_hasDerivAt (A a : ℝ) (h : ℝ → ℝ) (ha : 0 < a)
    (hh : ContinuousOn h (Icc (-1) 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (delayedSolution A a h)
      (A * (delayedSolution A a h (x - 1)) ^ a) x := by
  have hd : HasDerivAt (quadrature A a h (⌈x⌉₊ + 1))
      (A * (quadrature A a h ⌈x⌉₊ (x - 1)) ^ a) x :=
    quadrature_hasDerivAt A a h ha hh ⌈x⌉₊ hx
  have hy : HasDerivAt (delayedSolution A a h)
      (A * (quadrature A a h ⌈x⌉₊ (x - 1)) ^ a) x :=
    (delayedSolution_eventuallyEq A a h x).hasDerivAt_iff.mpr hd
  have hxle : x - 1 ≤ (⌈x⌉₊ : ℝ) := by
    have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    linarith
  rw [delayedSolution_eq A a h hxle]
  exact hy

end Mo95260

theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  intro A a h hA ha _ha1 hh hp
  refine ⟨Mo95260.delayedSolution A a h,
    (Mo95260.delayedSolution_continuous A a h ha hh).continuousOn,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≤ ((0 : ℕ) : ℝ) := by
      simpa using hx.2
    rw [Mo95260.delayedSolution_eq A a h hx0]
    change h (max (-1) (min x 0)) = h x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  · intro x hx
    exact Mo95260.quadrature_pos A a h hA hp ⌈x⌉₊ x hx
  · intro x hx
    exact Mo95260.delayedSolution_hasDerivAt A a h ha hh hx
  · intro n x hx
    exact Mo95260.delayedSolution_eq A a h hx
