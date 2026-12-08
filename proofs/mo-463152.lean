import OMAStatements.S_mo_463152
import Mathlib

open OMA.S_mo_463152

/-- partial derivative in the first coordinate -/
noncomputable def D1 (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => f t b c) a
noncomputable def D2 (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => f a t c) b
noncomputable def D3 (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => f a b t) c

noncomputable def lap (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  D1 (D1 f) a b c + D2 (D2 f) a b c + D3 (D3 f) a b c

noncomputable def energy (u v w : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  D1 u a b c ^ 2 + D2 u a b c ^ 2 + D3 u a b c ^ 2 +
  D1 v a b c ^ 2 + D2 v a b c ^ 2 + D3 v a b c ^ 2 +
  D1 w a b c ^ 2 + D2 w a b c ^ 2 + D3 w a b c ^ 2

lemma k1j0i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => t / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_id' a)).div (HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => t / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) = (fun t => t / Real.sqrt (((t)^2 + (b)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j0i0_hd a b c h).deriv

lemma k1j0i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) ((((3:ℝ) * (a)^3) + ((-3:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2).fun_add ((hasDerivAt_const a (-1:ℝ)).fun_mul ((hasDerivAt_id' a).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((3:ℝ) * (a)^3) + ((-3:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => (((Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j0i0_d1 t b c ht
  exact ((k1j0i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j0i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => a / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) (((-1:ℝ) * a * b) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const b a)).div (HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => a / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) = (fun t => a / Real.sqrt (((a)^2 + (t)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * a * b) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j0i1_hd a b c h).deriv

lemma k1j0i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * a * t) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) ((((-1:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * a * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const b (-1:ℝ)).fun_mul (hasDerivAt_const b a)).fun_mul (hasDerivAt_id' b))).div ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * a * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => (((-1:ℝ) * a * t) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j0i1_d1 a t c ht
  exact ((k1j0i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j0i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => a / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) (((-1:ℝ) * a * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const c a)).div (HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => a / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) = (fun t => a / Real.sqrt (((a)^2 + (b)^2 + (t)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * a * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j0i2_hd a b c h).deriv

lemma k1j0i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * a * t) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) ((((-1:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * a * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const c (-1:ℝ)).fun_mul (hasDerivAt_const c a)).fun_mul (hasDerivAt_id' c))).div ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j0i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * a * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => (((-1:ℝ) * a * t) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j0i2_d1 a b t ht
  exact ((k1j0i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j1i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => b / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) (((-1:ℝ) * a * b) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const a b)).div (HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => b / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) = (fun t => b / Real.sqrt (((t)^2 + (b)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * a * b) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j1i0_hd a b c h).deriv

lemma k1j1i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * t * b) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) ((((-1:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * b * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const a (-1:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul (hasDerivAt_const a b))).div ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * b * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => (((-1:ℝ) * t * b) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j1i0_d1 t b c ht
  exact ((k1j1i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j1i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => t / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_id' b)).div (HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => t / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) = (fun t => t / Real.sqrt (((a)^2 + (t)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j1i1_hd a b c h).deriv

lemma k1j1i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) ((((3:ℝ) * (b)^3) + ((-3:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2).fun_add ((hasDerivAt_const b (-1:ℝ)).fun_mul ((hasDerivAt_id' b).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((3:ℝ) * (b)^3) + ((-3:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => (((Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j1i1_d1 a t c ht
  exact ((k1j1i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j1i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => b / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) (((-1:ℝ) * b * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const c b)).div (HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => b / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) = (fun t => b / Real.sqrt (((a)^2 + (b)^2 + (t)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * b * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j1i2_hd a b c h).deriv

lemma k1j1i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * b * t) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) ((((-1:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * b * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const c (-1:ℝ)).fun_mul (hasDerivAt_const c b)).fun_mul (hasDerivAt_id' c))).div ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j1i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * b * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => (((-1:ℝ) * b * t) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j1i2_d1 a b t ht
  exact ((k1j1i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j2i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => c / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) (((-1:ℝ) * a * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const a c)).div (HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => c / Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2)) = (fun t => c / Real.sqrt (((t)^2 + (b)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * a * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j2i0_hd a b c h).deriv

lemma k1j2i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * t * c) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) ((((-1:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * c * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const a (-1:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul (hasDerivAt_const a c))).div ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * c * (a)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => (((-1:ℝ) * t * c) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j2i0_d1 t b c ht
  exact ((k1j2i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j2i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => c / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) (((-1:ℝ) * b * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_const b c)).div (HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => c / Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)) = (fun t => c / Real.sqrt (((a)^2 + (t)^2 + (c)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((-1:ℝ) * b * c) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j2i1_hd a b c h).deriv

lemma k1j2i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-1:ℝ) * t * c) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) ((((-1:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * c * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const b (-1:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul (hasDerivAt_const b c))).div ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((-1:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((3:ℝ) * c * (b)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => (((-1:ℝ) * t * c) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j2i1_d1 a t c ht
  exact ((k1j2i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k1j2i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => t / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((hasDerivAt_id' c)).div (HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)) (by positivity)
  have e : (fun t => t / Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2)) = (fun t => t / Real.sqrt (((a)^2 + (b)^2 + (t)^2))) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c = (((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2 + ((-1:ℝ) * (c)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3) := by
  exact (k1j2i2_hd a b c h).deriv

lemma k1j2i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) ((((3:ℝ) * (c)^3) + ((-3:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2).fun_add ((hasDerivAt_const c (-1:ℝ)).fun_mul ((hasDerivAt_id' c).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 3) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k1j2i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a b c = ((((3:ℝ) * (c)^3) + ((-3:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^5) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => (((Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2 + ((-1:ℝ) * (t)^2)) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^3)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k1j2i2_d1 a b t ht
  exact ((k1j2i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma id_k1j0 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((3:ℝ) * (a)^3) + ((-3:ℝ) * a * (r)^2)) / (r)^5) + ((((-1:ℝ) * a * (r)^2) + ((3:ℝ) * a * (b)^2)) / (r)^5) + ((((-1:ℝ) * a * (r)^2) + ((3:ℝ) * a * (c)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (a / r) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((3:ℝ) * (a)^3) + ((-3:ℝ) * a * (r)^2)) / (r)^5) + ((((-1:ℝ) * a * (r)^2) + ((3:ℝ) * a * (b)^2)) / (r)^5) + ((((-1:ℝ) * a * (r)^2) + ((3:ℝ) * a * (c)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (a / r) = ((a)^5 + (a * (b)^4) + (a * (c)^4) + ((a)^3 * (r)^2) + ((-2:ℝ) * a * (r)^4) + ((2:ℝ) * (a)^3 * (b)^2) + ((2:ℝ) * (a)^3 * (c)^2) + (a * (b)^2 * (r)^2) + (a * (c)^2 * (r)^2) + ((2:ℝ) * a * (b)^2 * (c)^2)) / (r)^7 := by
    field_simp
    ring
  have e2 : ((a)^5 + (a * (b)^4) + (a * (c)^4) + ((a)^3 * (r)^2) + ((-2:ℝ) * a * (r)^4) + ((2:ℝ) * (a)^3 * (b)^2) + ((2:ℝ) * (a)^3 * (c)^2) + (a * (b)^2 * (r)^2) + (a * (c)^2 * (r)^2) + ((2:ℝ) * a * (b)^2 * (c)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((-1:ℝ) * (a)^3) + ((-1:ℝ) * a * (b)^2) + ((-1:ℝ) * a * (c)^2) + ((-2:ℝ) * a * (r)^2)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

lemma id_k1j1 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((-1:ℝ) * b * (r)^2) + ((3:ℝ) * b * (a)^2)) / (r)^5) + ((((3:ℝ) * (b)^3) + ((-3:ℝ) * b * (r)^2)) / (r)^5) + ((((-1:ℝ) * b * (r)^2) + ((3:ℝ) * b * (c)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (b / r) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((-1:ℝ) * b * (r)^2) + ((3:ℝ) * b * (a)^2)) / (r)^5) + ((((3:ℝ) * (b)^3) + ((-3:ℝ) * b * (r)^2)) / (r)^5) + ((((-1:ℝ) * b * (r)^2) + ((3:ℝ) * b * (c)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (b / r) = ((b)^5 + (b * (a)^4) + (b * (c)^4) + ((b)^3 * (r)^2) + ((-2:ℝ) * b * (r)^4) + ((2:ℝ) * (a)^2 * (b)^3) + ((2:ℝ) * (b)^3 * (c)^2) + (b * (a)^2 * (r)^2) + (b * (c)^2 * (r)^2) + ((2:ℝ) * b * (a)^2 * (c)^2)) / (r)^7 := by
    field_simp
    ring
  have e2 : ((b)^5 + (b * (a)^4) + (b * (c)^4) + ((b)^3 * (r)^2) + ((-2:ℝ) * b * (r)^4) + ((2:ℝ) * (a)^2 * (b)^3) + ((2:ℝ) * (b)^3 * (c)^2) + (b * (a)^2 * (r)^2) + (b * (c)^2 * (r)^2) + ((2:ℝ) * b * (a)^2 * (c)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((-1:ℝ) * (b)^3) + ((-1:ℝ) * b * (a)^2) + ((-1:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

lemma id_k1j2 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((-1:ℝ) * c * (r)^2) + ((3:ℝ) * c * (a)^2)) / (r)^5) + ((((-1:ℝ) * c * (r)^2) + ((3:ℝ) * c * (b)^2)) / (r)^5) + ((((3:ℝ) * (c)^3) + ((-3:ℝ) * c * (r)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (c / r) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((-1:ℝ) * c * (r)^2) + ((3:ℝ) * c * (a)^2)) / (r)^5) + ((((-1:ℝ) * c * (r)^2) + ((3:ℝ) * c * (b)^2)) / (r)^5) + ((((3:ℝ) * (c)^3) + ((-3:ℝ) * c * (r)^2)) / (r)^5) + ((((r)^2 + ((-1:ℝ) * (a)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * b) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (b)^2)) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((-1:ℝ) * a * c) / (r)^3) ^ 2 + (((-1:ℝ) * b * c) / (r)^3) ^ 2 + (((r)^2 + ((-1:ℝ) * (c)^2)) / (r)^3) ^ 2) * (c / r) = ((c)^5 + (c * (a)^4) + (c * (b)^4) + ((c)^3 * (r)^2) + ((-2:ℝ) * c * (r)^4) + ((2:ℝ) * (a)^2 * (c)^3) + ((2:ℝ) * (b)^2 * (c)^3) + (c * (a)^2 * (r)^2) + (c * (b)^2 * (r)^2) + ((2:ℝ) * c * (a)^2 * (b)^2)) / (r)^7 := by
    field_simp
    ring
  have e2 : ((c)^5 + (c * (a)^4) + (c * (b)^4) + ((c)^3 * (r)^2) + ((-2:ℝ) * c * (r)^4) + ((2:ℝ) * (a)^2 * (c)^3) + ((2:ℝ) * (b)^2 * (c)^3) + (c * (a)^2 * (r)^2) + (c * (b)^2 * (r)^2) + ((2:ℝ) * c * (a)^2 * (b)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((-1:ℝ) * (c)^3) + ((-1:ℝ) * c * (a)^2) + ((-1:ℝ) * c * (b)^2) + ((-2:ℝ) * c * (r)^2)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

lemma norm_k1 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    (a / r) ^ 2 + (b / r) ^ 2 + (c / r) ^ 2 = 1 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : (a / r) ^ 2 + (b / r) ^ 2 + (c / r) ^ 2 - 1 = ((a)^2 + (b)^2 + (c)^2 + ((-1:ℝ) * (r)^2)) / (r)^2 := by
    field_simp
    ring
  have e2 : ((a)^2 + (b)^2 + (c)^2 + ((-1:ℝ) * (r)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (-1:ℝ) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  linarith

lemma k2j0i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (t ^ 2 - b ^ 2) / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a (-1:ℝ)).fun_mul ((hasDerivAt_const a b).fun_pow 2)))).div (((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => (t ^ 2 - b ^ 2) / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((t)^2 + ((-1:ℝ) * (b)^2)) / ((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j0i0_hd a b c h).deriv

lemma k2j0i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((-2:ℝ) * (t)^3) + ((2:ℝ) * t * (b)^2) + ((2:ℝ) * t * (c)^2) + ((2:ℝ) * t * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2)) ((((2:ℝ) * (c)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((8:ℝ) * (a)^4) + ((-10:ℝ) * (a)^2 * (c)^2) + ((-10:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-8:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (b)^2 * (c)^2) + ((2:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((((hasDerivAt_const a (-2:ℝ)).fun_mul ((hasDerivAt_id' a).fun_pow 3)).fun_add (((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul ((hasDerivAt_const a b).fun_pow 2))).fun_add (((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul ((hasDerivAt_const a c).fun_pow 2))).fun_add (((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((2:ℝ) * (c)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((8:ℝ) * (a)^4) + ((-10:ℝ) * (a)^2 * (c)^2) + ((-10:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-8:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (b)^2 * (c)^2) + ((2:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => ((((-2:ℝ) * (t)^3) + ((2:ℝ) * t * (b)^2) + ((2:ℝ) * t * (c)^2) + ((2:ℝ) * t * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j0i0_d1 t b c ht
  exact ((k2j0i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j0i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (a ^ 2 - t ^ 2) / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_const b (-1:ℝ)).fun_mul ((hasDerivAt_id' b).fun_pow 2)))).div (((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => (a ^ 2 - t ^ 2) / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((a)^2 + ((-1:ℝ) * (t)^2)) / ((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j0i1_hd a b c h).deriv

lemma k2j0i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((2:ℝ) * (t)^3) + ((-2:ℝ) * t * (a)^2) + ((-2:ℝ) * t * (c)^2) + ((-2:ℝ) * t * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2)) ((((-8:ℝ) * (b)^4) + ((-2:ℝ) * (c)^4) + ((-2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((-4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-2:ℝ) * (a)^2 * (c)^2) + ((-2:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((8:ℝ) * (a)^2 * (b)^2) + ((10:ℝ) * (b)^2 * (c)^2) + ((10:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((((hasDerivAt_const b (2:ℝ)).fun_mul ((hasDerivAt_id' b).fun_pow 3)).fun_add (((hasDerivAt_const b (-2:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul ((hasDerivAt_const b a).fun_pow 2))).fun_add (((hasDerivAt_const b (-2:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul ((hasDerivAt_const b c).fun_pow 2))).fun_add (((hasDerivAt_const b (-2:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-8:ℝ) * (b)^4) + ((-2:ℝ) * (c)^4) + ((-2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((-4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-2:ℝ) * (a)^2 * (c)^2) + ((-2:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((8:ℝ) * (a)^2 * (b)^2) + ((10:ℝ) * (b)^2 * (c)^2) + ((10:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => ((((2:ℝ) * (t)^3) + ((-2:ℝ) * t * (a)^2) + ((-2:ℝ) * t * (c)^2) + ((-2:ℝ) * t * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j0i1_d1 a t c ht
  exact ((k2j0i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j0i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c (-1:ℝ)).fun_mul ((hasDerivAt_const c b).fun_pow 2)))).div (((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) = (fun t => ((a)^2 + ((-1:ℝ) * (b)^2)) / ((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j0i2_hd a b c h).deriv

lemma k2j0i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((-4:ℝ) * t * (a)^2) + ((4:ℝ) * t * (b)^2)) / (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2)) ((((-28:ℝ) * (b)^2 * (c)^2) + ((-4:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((4:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((28:ℝ) * (a)^2 * (c)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := (((((hasDerivAt_const c (-4:ℝ)).fun_mul (hasDerivAt_id' c)).fun_mul ((hasDerivAt_const c a).fun_pow 2)).fun_add (((hasDerivAt_const c (4:ℝ)).fun_mul (hasDerivAt_id' c)).fun_mul ((hasDerivAt_const c b).fun_pow 2)))).div ((((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j0i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-28:ℝ) * (b)^2 * (c)^2) + ((-4:ℝ) * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((4:ℝ) * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((28:ℝ) * (a)^2 * (c)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => (a ^ 2 - b ^ 2) / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => ((((-4:ℝ) * t * (a)^2) + ((4:ℝ) * t * (b)^2)) / (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j0i2_d1 a b t ht
  exact ((k2j0i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j1i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * t * b / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul (hasDerivAt_const a b))).div (((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * t * b / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((2:ℝ) * t * b) / ((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j1i0_hd a b c h).deriv

lemma k2j1i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((-4:ℝ) * b * (t)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2)) ((((16:ℝ) * b * (a)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((((hasDerivAt_const a (-4:ℝ)).fun_mul (hasDerivAt_const a b)).fun_mul ((hasDerivAt_id' a).fun_pow 2)).fun_add (((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_const a b)).fun_mul ((hasDerivAt_const a c).fun_pow 2))).fun_add (((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_const a b)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((16:ℝ) * b * (a)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => ((((-4:ℝ) * b * (t)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j1i0_d1 t b c ht
  exact ((k2j1i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j1i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * a * t / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const b (2:ℝ)).fun_mul (hasDerivAt_const b a)).fun_mul (hasDerivAt_id' b))).div (((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * a * t / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((2:ℝ) * a * t) / ((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j1i1_hd a b c h).deriv

lemma k2j1i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((-4:ℝ) * a * (t)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2)) ((((16:ℝ) * a * (b)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((((hasDerivAt_const b (-4:ℝ)).fun_mul (hasDerivAt_const b a)).fun_mul ((hasDerivAt_id' b).fun_pow 2)).fun_add (((hasDerivAt_const b (2:ℝ)).fun_mul (hasDerivAt_const b a)).fun_mul ((hasDerivAt_const b c).fun_pow 2))).fun_add (((hasDerivAt_const b (2:ℝ)).fun_mul (hasDerivAt_const b a)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((16:ℝ) * a * (b)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => ((((-4:ℝ) * a * (t)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j1i1_d1 a t c ht
  exact ((k2j1i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j1i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) (((-8:ℝ) * a * b * c) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const c (2:ℝ)).fun_mul (hasDerivAt_const c a)).fun_mul (hasDerivAt_const c b))).div (((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) = (fun t => ((2:ℝ) * a * b) / ((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = (((-8:ℝ) * a * b * c) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2) := by
  exact (k2j1i2_hd a b c h).deriv

lemma k2j1i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => (((-8:ℝ) * a * b * t) / (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2)) ((((-8:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((56:ℝ) * a * b * (c)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := (((((hasDerivAt_const c (-8:ℝ)).fun_mul (hasDerivAt_const c a)).fun_mul (hasDerivAt_const c b)).fun_mul (hasDerivAt_id' c))).div ((((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j1i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-8:ℝ) * a * b * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((56:ℝ) * a * b * (c)^2)) / (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => 2 * a * b / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => (((-8:ℝ) * a * b * t) / (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j1i2_d1 a b t ht
  exact ((k2j1i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j2i0_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_const a c)).fun_mul (HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)))).div (((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (t ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((2:ℝ) * c * Real.sqrt (((t)^2 + (b)^2 + (c)^2))) / ((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i0_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) := by
  exact (k2j2i0_hd a b c h).deriv

lemma k2j2i0_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((2:ℝ) * t * (c)^3) + ((-2:ℝ) * t * c * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2))) ((((-2:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-2:ℝ) * (a)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-12:ℝ) * (a)^2 * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((6:ℝ) * c * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) a := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := (((((hasDerivAt_const a (2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul ((hasDerivAt_const a c).fun_pow 3)).fun_add ((((hasDerivAt_const a (-2:ℝ)).fun_mul (hasDerivAt_id' a)).fun_mul (hasDerivAt_const a c)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_mul ((((hasDerivAt_const a c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_id' a).fun_pow 2).fun_add ((hasDerivAt_const a b).fun_pow 2)).fun_add ((hasDerivAt_const a c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2)) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i0_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D1 (D1 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-2:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-2:ℝ) * (a)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-12:ℝ) * (a)^2 * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((6:ℝ) * c * (a)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) := by
  have hopen : IsOpen {t : ℝ | 0 < ((t)^2 + (b)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D1 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) t b c) =ᶠ[nhds a] (fun t => ((((2:ℝ) * t * (c)^3) + ((-2:ℝ) * t * c * (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((t)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((t)^2 + (b)^2 + (c)^2)))^2))^2))) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j2i0_d1 t b c ht
  exact ((k2j2i0_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j2i1_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const b (2:ℝ)).fun_mul (hasDerivAt_const b c)).fun_mul (HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)))).div (((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2) ^ 2 + c ^ 2)) = (fun t => ((2:ℝ) * c * Real.sqrt (((a)^2 + (t)^2 + (c)^2))) / ((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i1_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) := by
  exact (k2j2i1_hd a b c h).deriv

lemma k2j2i1_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((2:ℝ) * t * (c)^3) + ((-2:ℝ) * t * c * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2))) ((((-2:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-2:ℝ) * (b)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-12:ℝ) * (b)^2 * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((6:ℝ) * c * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) b := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := (((((hasDerivAt_const b (2:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul ((hasDerivAt_const b c).fun_pow 3)).fun_add ((((hasDerivAt_const b (-2:ℝ)).fun_mul (hasDerivAt_id' b)).fun_mul (hasDerivAt_const b c)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_mul ((((hasDerivAt_const b c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const b a).fun_pow 2).fun_add ((hasDerivAt_id' b).fun_pow 2)).fun_add ((hasDerivAt_const b c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2)) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i1_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D2 (D2 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-2:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-2:ℝ) * (b)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((-12:ℝ) * (b)^2 * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((6:ℝ) * c * (b)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (t)^2 + (c)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D2 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a t c) =ᶠ[nhds b] (fun t => ((((2:ℝ) * t * (c)^3) + ((-2:ℝ) * t * c * (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (t)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (t)^2 + (c)^2)))^2))^2))) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j2i1_d1 a t c ht
  exact ((k2j2i1_hd2 a b c h).congr_of_eventuallyEq hev).deriv

lemma k2j2i2_hd (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => 2 * Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) * t / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) ((((2:ℝ) * (c)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((-4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := ((((hasDerivAt_const c (2:ℝ)).fun_mul (hasDerivAt_id' c)).fun_mul (HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)))).div (((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)) (by positivity)
  have e : (fun t => 2 * Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) * t / (Real.sqrt (a ^ 2 + b ^ 2 + t ^ 2) ^ 2 + t ^ 2)) = (fun t => ((2:ℝ) * t * Real.sqrt (((a)^2 + (b)^2 + (t)^2))) / ((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2)) := by
    funext t
    ring
  rw [e]
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i2_d1 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b c = ((((2:ℝ) * (c)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4) + ((-4:ℝ) * (c)^2 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (c)^2)) * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^2)) := by
  exact (k2j2i2_hd a b c h).deriv

lemma k2j2i2_hd2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (fun t => ((((2:ℝ) * (t)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^4) + ((-4:ℝ) * (t)^2 * (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)) * (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2))) ((((-2:ℝ) * (c)^7) + ((-18:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-14:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((34:ℝ) * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) c := by
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr h
  have hq : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2 := by positivity
  have H := (((((hasDerivAt_const c (2:ℝ)).fun_mul ((hasDerivAt_id' c).fun_pow 4)).fun_add ((hasDerivAt_const c (2:ℝ)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 4))).fun_add (((hasDerivAt_const c (-4:ℝ)).fun_mul ((hasDerivAt_id' c).fun_pow 2)).fun_mul ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)))).div ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_mul ((((hasDerivAt_id' c).fun_pow 2).fun_add ((HasDerivAt.sqrt ((((hasDerivAt_const c a).fun_pow 2).fun_add ((hasDerivAt_const c b).fun_pow 2)).fun_add ((hasDerivAt_id' c).fun_pow 2)) (by positivity)).fun_pow 2)).fun_pow 2)) (by positivity)
  refine H.congr_deriv ?_
  field_simp
  ring

lemma k2j2i2_d2 (a b c : ℝ) (h : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    D3 (D3 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2))) a b c = ((((-2:ℝ) * (c)^7) + ((-18:ℝ) * c * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^6) + ((-14:ℝ) * (c)^5 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2) + ((34:ℝ) * (c)^3 * (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^4)) / ((Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^3 * (((c)^2 + (Real.sqrt (((a)^2 + (b)^2 + (c)^2)))^2))^3)) := by
  have hopen : IsOpen {t : ℝ | 0 < ((a)^2 + (b)^2 + (t)^2)} := isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t => D3 (fun a b c => 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) * c / (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + c ^ 2)) a b t) =ᶠ[nhds c] (fun t => ((((2:ℝ) * (t)^4) + ((2:ℝ) * (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^4) + ((-4:ℝ) * (t)^2 * (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2)) / (Real.sqrt (((a)^2 + (b)^2 + (t)^2)) * (((t)^2 + (Real.sqrt (((a)^2 + (b)^2 + (t)^2)))^2))^2))) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact k2j2i2_d1 a b t ht
  exact ((k2j2i2_hd2 a b c h).congr_of_eventuallyEq hev).deriv

set_option maxHeartbeats 20000000 in
lemma id_k2j0 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((8:ℝ) * (a)^4) + ((-10:ℝ) * (a)^2 * (c)^2) + ((-10:ℝ) * (a)^2 * (r)^2) + ((-8:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (b)^2 * (c)^2) + ((2:ℝ) * (b)^2 * (r)^2) + ((4:ℝ) * (c)^2 * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-8:ℝ) * (b)^4) + ((-2:ℝ) * (c)^4) + ((-2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2) + ((-2:ℝ) * (a)^2 * (c)^2) + ((-2:ℝ) * (a)^2 * (r)^2) + ((8:ℝ) * (a)^2 * (b)^2) + ((10:ℝ) * (b)^2 * (c)^2) + ((10:ℝ) * (b)^2 * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-28:ℝ) * (b)^2 * (c)^2) + ((-4:ℝ) * (a)^2 * (r)^2) + ((4:ℝ) * (b)^2 * (r)^2) + ((28:ℝ) * (a)^2 * (c)^2)) / (((c)^2 + (r)^2))^3) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * ((a ^ 2 - b ^ 2) / (r ^ 2 + c ^ 2)) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((8:ℝ) * (a)^4) + ((-10:ℝ) * (a)^2 * (c)^2) + ((-10:ℝ) * (a)^2 * (r)^2) + ((-8:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (b)^2 * (c)^2) + ((2:ℝ) * (b)^2 * (r)^2) + ((4:ℝ) * (c)^2 * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-8:ℝ) * (b)^4) + ((-2:ℝ) * (c)^4) + ((-2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2) + ((-2:ℝ) * (a)^2 * (c)^2) + ((-2:ℝ) * (a)^2 * (r)^2) + ((8:ℝ) * (a)^2 * (b)^2) + ((10:ℝ) * (b)^2 * (c)^2) + ((10:ℝ) * (b)^2 * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-28:ℝ) * (b)^2 * (c)^2) + ((-4:ℝ) * (a)^2 * (r)^2) + ((4:ℝ) * (b)^2 * (r)^2) + ((28:ℝ) * (a)^2 * (c)^2)) / (((c)^2 + (r)^2))^3) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * ((a ^ 2 - b ^ 2) / (r ^ 2 + c ^ 2)) = (((-16:ℝ) * (b)^4 * (r)^6) + ((-12:ℝ) * (a)^2 * (r)^8) + ((-8:ℝ) * (a)^6 * (r)^4) + ((-4:ℝ) * (b)^2 * (c)^8) + ((-4:ℝ) * (b)^4 * (c)^6) + ((-4:ℝ) * (b)^8 * (r)^2) + ((4:ℝ) * (a)^2 * (c)^8) + ((4:ℝ) * (a)^4 * (c)^6) + ((4:ℝ) * (a)^8 * (r)^2) + ((8:ℝ) * (b)^6 * (r)^4) + ((12:ℝ) * (b)^2 * (r)^8) + ((16:ℝ) * (a)^4 * (r)^6) + ((-40:ℝ) * (b)^2 * (c)^4 * (r)^4) + ((-36:ℝ) * (b)^4 * (c)^2 * (r)^4) + ((-32:ℝ) * (a)^2 * (c)^2 * (r)^6) + ((-8:ℝ) * (a)^2 * (b)^6 * (r)^2) + ((-8:ℝ) * (a)^4 * (b)^2 * (r)^4) + ((-8:ℝ) * (b)^4 * (c)^4 * (r)^2) + ((-8:ℝ) * (b)^6 * (c)^2 * (r)^2) + ((8:ℝ) * (a)^2 * (b)^4 * (r)^4) + ((8:ℝ) * (a)^4 * (c)^4 * (r)^2) + ((8:ℝ) * (a)^6 * (b)^2 * (r)^2) + ((8:ℝ) * (a)^6 * (c)^2 * (r)^2) + ((32:ℝ) * (b)^2 * (c)^2 * (r)^6) + ((36:ℝ) * (a)^4 * (c)^2 * (r)^4) + ((40:ℝ) * (a)^2 * (c)^4 * (r)^4) + ((-8:ℝ) * (a)^2 * (b)^4 * (c)^2 * (r)^2) + ((8:ℝ) * (a)^4 * (b)^2 * (c)^2 * (r)^2)) / ((r)^2 * (((c)^2 + (r)^2))^5) := by
    field_simp
    ring
  have e2 : (((-16:ℝ) * (b)^4 * (r)^6) + ((-12:ℝ) * (a)^2 * (r)^8) + ((-8:ℝ) * (a)^6 * (r)^4) + ((-4:ℝ) * (b)^2 * (c)^8) + ((-4:ℝ) * (b)^4 * (c)^6) + ((-4:ℝ) * (b)^8 * (r)^2) + ((4:ℝ) * (a)^2 * (c)^8) + ((4:ℝ) * (a)^4 * (c)^6) + ((4:ℝ) * (a)^8 * (r)^2) + ((8:ℝ) * (b)^6 * (r)^4) + ((12:ℝ) * (b)^2 * (r)^8) + ((16:ℝ) * (a)^4 * (r)^6) + ((-40:ℝ) * (b)^2 * (c)^4 * (r)^4) + ((-36:ℝ) * (b)^4 * (c)^2 * (r)^4) + ((-32:ℝ) * (a)^2 * (c)^2 * (r)^6) + ((-8:ℝ) * (a)^2 * (b)^6 * (r)^2) + ((-8:ℝ) * (a)^4 * (b)^2 * (r)^4) + ((-8:ℝ) * (b)^4 * (c)^4 * (r)^2) + ((-8:ℝ) * (b)^6 * (c)^2 * (r)^2) + ((8:ℝ) * (a)^2 * (b)^4 * (r)^4) + ((8:ℝ) * (a)^4 * (c)^4 * (r)^2) + ((8:ℝ) * (a)^6 * (b)^2 * (r)^2) + ((8:ℝ) * (a)^6 * (c)^2 * (r)^2) + ((32:ℝ) * (b)^2 * (c)^2 * (r)^6) + ((36:ℝ) * (a)^4 * (c)^2 * (r)^4) + ((40:ℝ) * (a)^2 * (c)^4 * (r)^4) + ((-8:ℝ) * (a)^2 * (b)^4 * (c)^2 * (r)^2) + ((8:ℝ) * (a)^4 * (b)^2 * (c)^2 * (r)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((r)^2 * (((-4:ℝ) * (a)^6) + ((4:ℝ) * (b)^6) + ((-4:ℝ) * (a)^2 * (c)^4) + ((-4:ℝ) * (a)^4 * (b)^2) + ((-4:ℝ) * (a)^4 * (c)^2) + ((4:ℝ) * (a)^2 * (b)^4) + ((4:ℝ) * (b)^2 * (c)^4) + ((4:ℝ) * (b)^4 * (c)^2))) + ((r)^4 * (((-4:ℝ) * (b)^4) + ((4:ℝ) * (a)^4) + ((-44:ℝ) * (a)^2 * (c)^2) + ((44:ℝ) * (b)^2 * (c)^2))) + ((r)^6 * (((-12:ℝ) * (a)^2) + ((12:ℝ) * (b)^2))) + ((-4:ℝ) * (a)^2 * (c)^6) + ((4:ℝ) * (b)^2 * (c)^6)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

set_option maxHeartbeats 20000000 in
lemma id_k2j1 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((16:ℝ) * b * (a)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((16:ℝ) * a * (b)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-8:ℝ) * a * b * (r)^2) + ((56:ℝ) * a * b * (c)^2)) / (((c)^2 + (r)^2))^3) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * (2 * a * b / (r ^ 2 + c ^ 2)) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((16:ℝ) * b * (a)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((16:ℝ) * a * (b)^3) + ((-12:ℝ) * a * b * (c)^2) + ((-12:ℝ) * a * b * (r)^2)) / (((c)^2 + (r)^2))^3) + ((((-8:ℝ) * a * b * (r)^2) + ((56:ℝ) * a * b * (c)^2)) / (((c)^2 + (r)^2))^3) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * (2 * a * b / (r ^ 2 + c ^ 2)) = (((-32:ℝ) * (a)^3 * (b)^3 * (r)^4) + ((-24:ℝ) * a * b * (r)^8) + ((-16:ℝ) * a * (b)^5 * (r)^4) + ((-16:ℝ) * b * (a)^5 * (r)^4) + ((8:ℝ) * a * b * (c)^8) + ((8:ℝ) * a * (b)^3 * (c)^6) + ((8:ℝ) * a * (b)^7 * (r)^2) + ((8:ℝ) * b * (a)^3 * (c)^6) + ((8:ℝ) * b * (a)^7 * (r)^2) + ((24:ℝ) * (a)^3 * (b)^5 * (r)^2) + ((24:ℝ) * (a)^5 * (b)^3 * (r)^2) + ((32:ℝ) * a * (b)^3 * (r)^6) + ((32:ℝ) * b * (a)^3 * (r)^6) + ((-64:ℝ) * a * b * (c)^2 * (r)^6) + ((16:ℝ) * a * (b)^3 * (c)^4 * (r)^2) + ((16:ℝ) * a * (b)^5 * (c)^2 * (r)^2) + ((16:ℝ) * b * (a)^3 * (c)^4 * (r)^2) + ((16:ℝ) * b * (a)^5 * (c)^2 * (r)^2) + ((32:ℝ) * (a)^3 * (b)^3 * (c)^2 * (r)^2) + ((72:ℝ) * a * (b)^3 * (c)^2 * (r)^4) + ((72:ℝ) * b * (a)^3 * (c)^2 * (r)^4) + ((80:ℝ) * a * b * (c)^4 * (r)^4)) / ((r)^2 * (((c)^2 + (r)^2))^5) := by
    field_simp
    ring
  have e2 : (((-32:ℝ) * (a)^3 * (b)^3 * (r)^4) + ((-24:ℝ) * a * b * (r)^8) + ((-16:ℝ) * a * (b)^5 * (r)^4) + ((-16:ℝ) * b * (a)^5 * (r)^4) + ((8:ℝ) * a * b * (c)^8) + ((8:ℝ) * a * (b)^3 * (c)^6) + ((8:ℝ) * a * (b)^7 * (r)^2) + ((8:ℝ) * b * (a)^3 * (c)^6) + ((8:ℝ) * b * (a)^7 * (r)^2) + ((24:ℝ) * (a)^3 * (b)^5 * (r)^2) + ((24:ℝ) * (a)^5 * (b)^3 * (r)^2) + ((32:ℝ) * a * (b)^3 * (r)^6) + ((32:ℝ) * b * (a)^3 * (r)^6) + ((-64:ℝ) * a * b * (c)^2 * (r)^6) + ((16:ℝ) * a * (b)^3 * (c)^4 * (r)^2) + ((16:ℝ) * a * (b)^5 * (c)^2 * (r)^2) + ((16:ℝ) * b * (a)^3 * (c)^4 * (r)^2) + ((16:ℝ) * b * (a)^5 * (c)^2 * (r)^2) + ((32:ℝ) * (a)^3 * (b)^3 * (c)^2 * (r)^2) + ((72:ℝ) * a * (b)^3 * (c)^2 * (r)^4) + ((72:ℝ) * b * (a)^3 * (c)^2 * (r)^4) + ((80:ℝ) * a * b * (c)^4 * (r)^4)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((r)^2 * (((-16:ℝ) * (a)^3 * (b)^3) + ((-8:ℝ) * a * (b)^5) + ((-8:ℝ) * b * (a)^5) + ((-8:ℝ) * a * b * (c)^4) + ((-8:ℝ) * a * (b)^3 * (c)^2) + ((-8:ℝ) * b * (a)^3 * (c)^2))) + ((r)^4 * (((8:ℝ) * a * (b)^3) + ((8:ℝ) * b * (a)^3) + ((-88:ℝ) * a * b * (c)^2))) + ((-24:ℝ) * a * b * (r)^6) + ((-8:ℝ) * a * b * (c)^6)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

set_option maxHeartbeats 20000000 in
lemma id_k2j2 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((((-2:ℝ) * c * (r)^6) + ((-2:ℝ) * (a)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (r)^2) + ((-12:ℝ) * (a)^2 * (c)^3 * (r)^2) + ((6:ℝ) * c * (a)^2 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + ((((-2:ℝ) * c * (r)^6) + ((-2:ℝ) * (b)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (r)^2) + ((-12:ℝ) * (b)^2 * (c)^3 * (r)^2) + ((6:ℝ) * c * (b)^2 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + ((((-2:ℝ) * (c)^7) + ((-18:ℝ) * c * (r)^6) + ((-14:ℝ) * (c)^5 * (r)^2) + ((34:ℝ) * (c)^3 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * (2 * r * c / (r ^ 2 + c ^ 2)) = 0 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((((-2:ℝ) * c * (r)^6) + ((-2:ℝ) * (a)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (r)^2) + ((-12:ℝ) * (a)^2 * (c)^3 * (r)^2) + ((6:ℝ) * c * (a)^2 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + ((((-2:ℝ) * c * (r)^6) + ((-2:ℝ) * (b)^2 * (c)^5) + ((2:ℝ) * (c)^5 * (r)^2) + ((-12:ℝ) * (b)^2 * (c)^3 * (r)^2) + ((6:ℝ) * c * (b)^2 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + ((((-2:ℝ) * (c)^7) + ((-18:ℝ) * c * (r)^6) + ((-14:ℝ) * (c)^5 * (r)^2) + ((34:ℝ) * (c)^3 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^3)) + (((((-2:ℝ) * (a)^3) + ((2:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * (b)^3) + ((-2:ℝ) * b * (a)^2) + ((-2:ℝ) * b * (c)^2) + ((-2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * c * (a)^2) + ((4:ℝ) * c * (b)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * b * (a)^2) + ((2:ℝ) * b * (c)^2) + ((2:ℝ) * b * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + ((((-4:ℝ) * a * (b)^2) + ((2:ℝ) * a * (c)^2) + ((2:ℝ) * a * (r)^2)) / (((c)^2 + (r)^2))^2) ^ 2 + (((-8:ℝ) * a * b * c) / (((c)^2 + (r)^2))^2) ^ 2 + ((((2:ℝ) * a * (c)^3) + ((-2:ℝ) * a * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * b * (c)^3) + ((-2:ℝ) * b * c * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2 + ((((2:ℝ) * (c)^4) + ((2:ℝ) * (r)^4) + ((-4:ℝ) * (c)^2 * (r)^2)) / (r * (((c)^2 + (r)^2))^2)) ^ 2) * (2 * r * c / (r ^ 2 + c ^ 2)) = (((-2:ℝ) * (c)^11) + ((-42:ℝ) * (c)^3 * (r)^8) + ((-20:ℝ) * (c)^7 * (r)^4) + ((-14:ℝ) * c * (r)^10) + ((-6:ℝ) * (c)^9 * (r)^2) + ((-2:ℝ) * (a)^2 * (c)^9) + ((-2:ℝ) * (b)^2 * (c)^9) + ((84:ℝ) * (c)^5 * (r)^6) + ((-20:ℝ) * (a)^2 * (c)^5 * (r)^4) + ((-20:ℝ) * (b)^2 * (c)^5 * (r)^4) + ((-16:ℝ) * c * (a)^4 * (r)^6) + ((-16:ℝ) * c * (b)^4 * (r)^6) + ((-8:ℝ) * (a)^2 * (c)^7 * (r)^2) + ((-8:ℝ) * (b)^2 * (c)^7 * (r)^2) + ((8:ℝ) * c * (a)^6 * (r)^4) + ((8:ℝ) * c * (b)^6 * (r)^4) + ((16:ℝ) * (a)^4 * (c)^3 * (r)^4) + ((16:ℝ) * (b)^4 * (c)^3 * (r)^4) + ((22:ℝ) * c * (a)^2 * (r)^8) + ((22:ℝ) * c * (b)^2 * (r)^8) + ((40:ℝ) * (a)^2 * (c)^3 * (r)^6) + ((40:ℝ) * (b)^2 * (c)^3 * (r)^6) + ((-32:ℝ) * c * (a)^2 * (b)^2 * (r)^6) + ((24:ℝ) * c * (a)^2 * (b)^4 * (r)^4) + ((24:ℝ) * c * (a)^4 * (b)^2 * (r)^4) + ((32:ℝ) * (a)^2 * (b)^2 * (c)^3 * (r)^4)) / ((r)^3 * (((c)^2 + (r)^2))^5) := by
    field_simp
    ring
  have e2 : (((-2:ℝ) * (c)^11) + ((-42:ℝ) * (c)^3 * (r)^8) + ((-20:ℝ) * (c)^7 * (r)^4) + ((-14:ℝ) * c * (r)^10) + ((-6:ℝ) * (c)^9 * (r)^2) + ((-2:ℝ) * (a)^2 * (c)^9) + ((-2:ℝ) * (b)^2 * (c)^9) + ((84:ℝ) * (c)^5 * (r)^6) + ((-20:ℝ) * (a)^2 * (c)^5 * (r)^4) + ((-20:ℝ) * (b)^2 * (c)^5 * (r)^4) + ((-16:ℝ) * c * (a)^4 * (r)^6) + ((-16:ℝ) * c * (b)^4 * (r)^6) + ((-8:ℝ) * (a)^2 * (c)^7 * (r)^2) + ((-8:ℝ) * (b)^2 * (c)^7 * (r)^2) + ((8:ℝ) * c * (a)^6 * (r)^4) + ((8:ℝ) * c * (b)^6 * (r)^4) + ((16:ℝ) * (a)^4 * (c)^3 * (r)^4) + ((16:ℝ) * (b)^4 * (c)^3 * (r)^4) + ((22:ℝ) * c * (a)^2 * (r)^8) + ((22:ℝ) * c * (b)^2 * (r)^8) + ((40:ℝ) * (a)^2 * (c)^3 * (r)^6) + ((40:ℝ) * (b)^2 * (c)^3 * (r)^6) + ((-32:ℝ) * c * (a)^2 * (b)^2 * (r)^6) + ((24:ℝ) * c * (a)^2 * (b)^4 * (r)^4) + ((24:ℝ) * c * (a)^4 * (b)^2 * (r)^4) + ((32:ℝ) * (a)^2 * (b)^2 * (c)^3 * (r)^4)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * (((2:ℝ) * (c)^9) + ((r)^4 * (((28:ℝ) * (c)^5) + ((-8:ℝ) * c * (a)^4) + ((-8:ℝ) * c * (b)^4) + ((-8:ℝ) * (a)^2 * (c)^3) + ((-8:ℝ) * (b)^2 * (c)^3) + ((-16:ℝ) * c * (a)^2 * (b)^2))) + ((r)^6 * (((-56:ℝ) * (c)^3) + ((8:ℝ) * c * (a)^2) + ((8:ℝ) * c * (b)^2))) + ((-14:ℝ) * c * (r)^8) + ((8:ℝ) * (c)^7 * (r)^2)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  exact e1

lemma norm_k2 (a b c r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :
    ((a ^ 2 - b ^ 2) / (r ^ 2 + c ^ 2)) ^ 2 + (2 * a * b / (r ^ 2 + c ^ 2)) ^ 2 + (2 * r * c / (r ^ 2 + c ^ 2)) ^ 2 = 1 := by
  have hq : 0 < r ^ 2 + c ^ 2 := by positivity
  have e1 : ((a ^ 2 - b ^ 2) / (r ^ 2 + c ^ 2)) ^ 2 + (2 * a * b / (r ^ 2 + c ^ 2)) ^ 2 + (2 * r * c / (r ^ 2 + c ^ 2)) ^ 2 - 1 = ((a)^4 + (b)^4 + ((-1:ℝ) * (c)^4) + ((-1:ℝ) * (r)^4) + ((2:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (c)^2 * (r)^2)) / (((c)^2 + (r)^2))^2 := by
    field_simp
    ring
  have e2 : ((a)^4 + (b)^4 + ((-1:ℝ) * (c)^4) + ((-1:ℝ) * (r)^4) + ((2:ℝ) * (a)^2 * (b)^2) + ((2:ℝ) * (c)^2 * (r)^2)) = (r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)) * ((c)^2 + ((-1:ℝ) * (a)^2) + ((-1:ℝ) * (b)^2) + ((-1:ℝ) * (r)^2)) := by
    ring
  have hz : r ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by rw [hr2]; ring
  rw [e2, hz, zero_mul, zero_div] at e1
  linarith


lemma pos_of_ne (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
  rcases h with h | h | h <;> positivity

lemma harm1 (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 + (b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2
      + (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 = 1 ∧
    (lap (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
      + energy (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
        * (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) = 0) ∧
    (lap (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
      + energy (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
        * (b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) = 0) ∧
    (lap (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
      + energy (fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))
        (fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a b c
        * (c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) = 0) := by
  have hs := pos_of_ne a b c h
  have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hs
  have hr2 : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt hs.le
  refine ⟨norm_k1 a b c _ hr hr2, ?_, ?_, ?_⟩
  · unfold lap energy
    rw [k1j0i0_d2 a b c hs, k1j0i1_d2 a b c hs, k1j0i2_d2 a b c hs, k1j0i0_d1 a b c hs, k1j0i1_d1 a b c hs, k1j0i2_d1 a b c hs, k1j1i0_d1 a b c hs, k1j1i1_d1 a b c hs, k1j1i2_d1 a b c hs, k1j2i0_d1 a b c hs, k1j2i1_d1 a b c hs, k1j2i2_d1 a b c hs]
    exact id_k1j0 a b c _ hr hr2
  · unfold lap energy
    rw [k1j1i0_d2 a b c hs, k1j1i1_d2 a b c hs, k1j1i2_d2 a b c hs, k1j0i0_d1 a b c hs, k1j0i1_d1 a b c hs, k1j0i2_d1 a b c hs, k1j1i0_d1 a b c hs, k1j1i1_d1 a b c hs, k1j1i2_d1 a b c hs, k1j2i0_d1 a b c hs, k1j2i1_d1 a b c hs, k1j2i2_d1 a b c hs]
    exact id_k1j1 a b c _ hr hr2
  · unfold lap energy
    rw [k1j2i0_d2 a b c hs, k1j2i1_d2 a b c hs, k1j2i2_d2 a b c hs, k1j0i0_d1 a b c hs, k1j0i1_d1 a b c hs, k1j0i2_d1 a b c hs, k1j1i0_d1 a b c hs, k1j1i1_d1 a b c hs, k1j1i2_d1 a b c hs, k1j2i0_d1 a b c hs, k1j2i1_d1 a b c hs, k1j2i2_d1 a b c hs]
    exact id_k1j2 a b c _ hr hr2

lemma pd_fun0 (F : ℝ → ℝ → ℝ → ℝ) :
    partialD (fun y : E => F (y 0) (y 1) (y 2)) 0 = fun y => D1 F (y 0) (y 1) (y 2) := by
  funext x
  simp [partialD, D1]

lemma pd_fun1 (F : ℝ → ℝ → ℝ → ℝ) :
    partialD (fun y : E => F (y 0) (y 1) (y 2)) 1 = fun y => D2 F (y 0) (y 1) (y 2) := by
  funext x
  simp [partialD, D2]

lemma pd_fun2 (F : ℝ → ℝ → ℝ → ℝ) :
    partialD (fun y : E => F (y 0) (y 1) (y 2)) 2 = fun y => D3 F (y 0) (y 1) (y 2) := by
  funext x
  simp [partialD, D3]

lemma lap_bridge (F : ℝ → ℝ → ℝ → ℝ) (x : E) :
    (∑ i, partialD (partialD (fun y : E => F (y 0) (y 1) (y 2)) i) i x)
      = lap F (x 0) (x 1) (x 2) := by
  rw [Fin.sum_univ_three, pd_fun0, pd_fun1, pd_fun2, pd_fun0, pd_fun1, pd_fun2]
  simp [lap]

lemma en_bridge (F G H : ℝ → ℝ → ℝ → ℝ) (x : E) :
    (∑ i, ∑ b, (partialD (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
        H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) b) i x) ^ 2)
      = energy F G H (x 0) (x 1) (x 2) := by
  have e0 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
        H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 0) = fun y : E => F (y 0) (y 1) (y 2) := by
    funext y; simp
  have e1 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
        H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 1) = fun y : E => G (y 0) (y 1) (y 2) := by
    funext y; simp
  have e2 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
        H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 2) = fun y : E => H (y 0) (y 1) (y 2) := by
    funext y; simp
  simp only [Fin.sum_univ_three, e0, e1, e2, pd_fun0, pd_fun1, pd_fun2]
  unfold energy
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463152.main := by
  let F : ℝ → ℝ → ℝ → ℝ := fun a b c => a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  let G : ℝ → ℝ → ℝ → ℝ := fun a b c => b / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  let H : ℝ → ℝ → ℝ → ℝ := fun a b c => c / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hnz : ∀ x : E, x ≠ 0 → (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    funext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  refine ⟨fun x => ![F (x 0) (x 1) (x 2), G (x 0) (x 1) (x 2), H (x 0) (x 1) (x 2)], ?_, ?_, ?_, ?_⟩
  · have hd : ContDiffOn ℝ ⊤ (fun x : E => Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ({0}ᶜ : Set E) := by
      apply ContDiffOn.sqrt
      · exact (by fun_prop : ContDiff ℝ ⊤ (fun x : E => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)).contDiffOn
      · intro x hx
        exact (pos_of_ne _ _ _ (hnz x hx)).ne'
    have hne : ∀ x ∈ ({0}ᶜ : Set E), Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := by
      intro x hx
      exact (Real.sqrt_pos.mpr (pos_of_ne _ _ _ (hnz x hx))).ne'
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (((contDiff_apply ℝ ℝ 0).contDiffOn)).div hd hne
    · exact (((contDiff_apply ℝ ℝ 1).contDiffOn)).div hd hne
    · exact (((contDiff_apply ℝ ℝ 2).contDiffOn)).div hd hne
  · intro x hx
    simp only [Fin.sum_univ_three]
    exact (harm1 _ _ _ (hnz x hx)).1
  · intro x hx a
    have hh := harm1 _ _ _ (hnz x hx)
    have hb := en_bridge F G H x
    match a with
    | 0 =>
      have e0 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
          H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 0) = fun y : E => F (y 0) (y 1) (y 2) := by
        funext y; simp
      simp only [e0, lap_bridge, hb]
      simpa using hh.2.1
    | 1 =>
      have e0 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
          H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 1) = fun y : E => G (y 0) (y 1) (y 2) := by
        funext y; simp
      simp only [e0, lap_bridge, hb]
      simpa using hh.2.2.1
    | 2 =>
      have e0 : (fun y : E => (![F (y 0) (y 1) (y 2), G (y 0) (y 1) (y 2),
          H (y 0) (y 1) (y 2)] : Fin 3 → ℝ) 2) = fun y : E => H (y 0) (y 1) (y 2) := by
        funext y; simp
      simp only [e0, lap_bridge, hb]
      simpa using hh.2.2.2
  · refine ⟨![1, 0, 0], ?_, ![0, 1, 0], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h 1
      simp at this
    · intro h
      have := congrFun h 0
      simp [F] at this
