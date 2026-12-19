/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Specification Checks for `SunSeriesIX1` (`Challenge.lean`)

Compiles against `Challenge.lean` only (without importing `Solution.lean` or
proof modules) to verify:
1. Concrete ground evaluations, positivity/sign bounds, and negative (contrastive)
   checks covering all 18 public definitions in `Challenge.lean` (`T`, `term`,
   `ixArg`, `ixKernel`, `ixPeriod`, `ixK`, `ixE`, `ixM`, `ixMixed`, `ixA`, `ixG`,
   `ixJ`, `ixPull`, `ixMean`, `ixZ`, `ixPencil`, `ixDisc`, `ixOsc`).
2. Canonical hypothesis-satisfiability witnesses matching the exact leading
   binders of every parameterized compared theorem in `Challenge.lean`.
-/

@[expose] public section

namespace SunSeriesIX1.Sanity

open Arxiv2009_04379
open scoped Real

/-! ## Definition Ground Evaluations and Contrastive Checks (All 18 Surface Definitions) -/

theorem check_T_zero : T 0 14 1 = 1 := by
  simp [T]

theorem check_T_zero_ne : T 0 14 1 ≠ 0 := by
  rw [check_T_zero]
  norm_num

theorem check_term_zero : term 0 = 367 := by
  simp [term, T]

theorem check_term_zero_ne : term 0 ≠ 0 := by
  rw [check_term_zero]
  norm_num

theorem check_ixArg_zero : ixArg 0 0 = 25 / 49 := by
  simp [ixArg]
  norm_num

theorem check_ixArg_pi : ixArg π π = 27 / 196 := by
  simp [ixArg]
  norm_num

theorem check_ixArg_distinguishes : ixArg 0 0 ≠ ixArg π π := by
  rw [check_ixArg_zero, check_ixArg_pi]
  norm_num

theorem check_ixKernel_zero : ixKernel 0 = 367 := by
  simp [ixKernel]

theorem check_ixKernel_ne_zero : ixKernel 0 ≠ 0 := by
  rw [check_ixKernel_zero]
  norm_num

theorem check_ixPeriod_const_one : ixPeriod (fun _ => 1) = π ^ 2 := by
  simp only [ixPeriod, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

theorem check_ixPeriod_const_one_ne : ixPeriod (fun _ => 1) ≠ 0 := by
  rw [check_ixPeriod_const_one]
  positivity

theorem check_ixK_zero : ixK 0 = π / 2 := by
  simp only [ixK, zero_mul, sub_zero, Real.sqrt_one, div_one, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

theorem check_ixK_zero_ne : ixK 0 ≠ 0 := by
  rw [check_ixK_zero]
  positivity

theorem check_ixE_zero : ixE 0 = π / 2 := by
  simp only [ixE, zero_mul, sub_zero, Real.sqrt_one, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

theorem check_ixE_zero_ne : ixE 0 ≠ 0 := by
  rw [check_ixE_zero]
  positivity

theorem check_ixM_bounds : 0 < ixM ∧ ixM < 1 / 200 := by
  unfold ixM
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hden : (28 : ℝ) < 28 + 12 * Real.sqrt 5 := by linarith
  have hden_sq : (784 : ℝ) < (28 + 12 * Real.sqrt 5) ^ 2 := by nlinarith
  have hinv_pos : 0 < 1 / (28 + 12 * Real.sqrt 5) ^ 2 := by positivity
  have hinv_lt : 1 / (28 + 12 * Real.sqrt 5) ^ 2 < 1 / 784 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hu_pos : (0 : ℝ) ≤ 1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2 := by linarith
  have hsq_lt : Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2) < 1 :=
    lt_of_not_ge fun h => by
      have h1 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) h
      rw [Real.mul_self_sqrt hu_pos] at h1
      linarith
  have hsq_gt : (99 / 100 : ℝ) < Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2) :=
    lt_of_not_ge fun h => by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) h
      rw [Real.mul_self_sqrt hu_pos] at h1
      linarith
  constructor <;> linarith

theorem check_ixM_pos : 0 < ixM :=
  check_ixM_bounds.1

theorem check_ixM_ne_zero : ixM ≠ 0 :=
  ne_of_gt check_ixM_pos

theorem check_ixMixed_pos : 0 < ixMixed := by
  have hM := check_ixM_bounds
  have hpi : (0 : ℝ) < π / 2 := by positivity
  have h1m : (99 / 100 : ℝ) ^ 2 < 1 - ixM := by linarith
  have hsqrt_1m : (99 / 100 : ℝ) < Real.sqrt (1 - ixM) :=
    lt_of_not_ge fun h => by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
      rw [Real.mul_self_sqrt (by linarith)] at hsq
      nlinarith
  have hA_bounds : ∀ t : ℝ,
      (99 / 100 : ℝ) ≤ Real.sqrt (1 - ixM * Real.sin t ^ 2) ∧
        Real.sqrt (1 - ixM * Real.sin t ^ 2) ≤ 1 := fun t => by
    have hs0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
    have hs1 : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t]
    have hlo : 1 - ixM ≤ 1 - ixM * Real.sin t ^ 2 := by nlinarith
    have hhi : 1 - ixM * Real.sin t ^ 2 ≤ 1 := by nlinarith
    constructor
    · exact le_trans hsqrt_1m.le (Real.sqrt_le_sqrt hlo)
    · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hhi
  have hcontE : Continuous (fun t => Real.sqrt (1 - ixM * Real.sin t ^ 2)) := by fun_prop
  have hcontK : Continuous (fun t => 1 / Real.sqrt (1 - ixM * Real.sin t ^ 2)) :=
    continuous_const.div hcontE fun t => by
      have hge := (hA_bounds t).1
      linarith
  have hK_lo : π / 2 ≤ ixK ixM := by
    unfold ixK
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := π / 2)
      hpi.le (intervalIntegrable_const (c := (1 : ℝ))) (hcontK.intervalIntegrable _ _) fun t _ => by
        have hpos : 0 < Real.sqrt (1 - ixM * Real.sin t ^ 2) := by linarith [(hA_bounds t).1]
        rw [le_div_iff₀ hpos]
        linarith [(hA_bounds t).2]
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hmono
  have hK_hi : ixK ixM ≤ (100 / 99 : ℝ) * (π / 2) := by
    unfold ixK
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := π / 2)
      hpi.le (hcontK.intervalIntegrable _ _) (intervalIntegrable_const (c := (100 / 99 : ℝ))) fun t _ => by
        have hpos : 0 < Real.sqrt (1 - ixM * Real.sin t ^ 2) := by linarith [(hA_bounds t).1]
        rw [div_le_iff₀ hpos]
        linarith [(hA_bounds t).1]
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have hE_lo : (99 / 100 : ℝ) * (π / 2) ≤ ixE ixM := by
    unfold ixE
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := π / 2)
      hpi.le intervalIntegrable_const (hcontE.intervalIntegrable _ _) fun t _ => (hA_bounds t).1
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have h15_lo : (38 / 10 : ℝ) < Real.sqrt 15 :=
    lt_of_not_ge fun h => by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
      rw [Real.mul_self_sqrt (by norm_num)] at hsq
      norm_num at hsq
  have h15_hi : Real.sqrt 15 < (39 / 10 : ℝ) :=
    lt_of_not_ge fun h => by
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 39 / 10) h
      rw [Real.mul_self_sqrt (by norm_num)] at hsq
      norm_num at hsq
  have h5_hi : Real.sqrt 5 < (23 / 10 : ℝ) :=
    lt_of_not_ge fun h => by
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 23 / 10) h
      rw [Real.mul_self_sqrt (by norm_num)] at hsq
      norm_num at hsq
  unfold ixMixed
  have hK_pos : 0 < ixK ixM := lt_of_lt_of_le hpi hK_lo
  have hdiff : 0 < Real.sqrt 15 * ixE ixM - (Real.sqrt 15 + Real.sqrt 5 + 1) / 2 * ixK ixM := by
    have h1 : (38 / 10 : ℝ) * ((99 / 100) * (π / 2)) < Real.sqrt 15 * ixE ixM := by nlinarith
    have h2 : (Real.sqrt 15 + Real.sqrt 5 + 1) / 2 * ixK ixM <
        ((39 / 10 + 23 / 10 + 1) / 2 : ℝ) * ((100 / 99) * (π / 2)) := by nlinarith
    nlinarith
  positivity

theorem check_ixMixed_ne_zero : ixMixed ≠ 0 :=
  ne_of_gt check_ixMixed_pos

theorem check_ixA_zero (x : ℝ) : ixA 0 x = 1 := by
  simp [ixA]

theorem check_ixA_quarter_pi_half : ixA (3 / 4) (π / 2) = 1 / 2 := by
  unfold ixA
  have h : (1 : ℝ) - 3 / 4 * Real.sin (π / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [Real.sin_pi_div_two]
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem check_ixA_distinguishes : ixA 0 (π / 2) ≠ ixA (3 / 4) (π / 2) := by
  rw [check_ixA_zero, check_ixA_quarter_pi_half]
  norm_num

theorem check_ixG_zero_nonneg : 0 ≤ ixG 0 := by
  unfold ixG
  apply intervalIntegral.integral_nonneg (by positivity)
  intro t _
  unfold ixA
  positivity

theorem check_ixG_zero_ne_neg_one : ixG 0 ≠ -1 := by
  have h := check_ixG_zero_nonneg
  linarith

theorem check_ixJ_zero_nonneg : 0 ≤ ixJ 0 := by
  unfold ixJ
  apply intervalIntegral.integral_nonneg (by positivity)
  intro t _
  unfold ixA
  positivity

theorem check_ixJ_zero_ne_neg_one : ixJ 0 ≠ -1 := by
  have h := check_ixJ_zero_nonneg
  linarith

theorem check_ixMean_zero : ixMean 0 0 = π * (π / 2) := by
  simp only [ixMean, zero_mul, sub_zero, add_zero, Real.sqrt_zero, mul_zero, check_ixK_zero,
    intervalIntegral.integral_const, smul_eq_mul]

theorem check_ixMean_zero_ne : ixMean 0 0 ≠ 0 := by
  rw [check_ixMean_zero]
  positivity

theorem check_ixZ_origin : ixZ 1 0 0 0 0 = 4 := by
  simp [ixZ]

theorem check_ixZ_ne : ixZ 1 0 0 0 0 ≠ 0 := by
  rw [check_ixZ_origin]
  norm_num

theorem check_ixZ_product_point : ixZ 1 (5 / 13) 0 0 0 = 32 / 13 := by
  simp [ixZ]
  norm_num

theorem check_ixPencil_unit : ixPencil 1 0 0 = π ^ 2 / 2 := by
  have hz : ∀ x y : ℝ, ixZ 1 0 0 x y = 4 := fun x y => by simp [ixZ]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ixPencil, hz, hsq4, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem check_ixPencil_unit_ne : ixPencil 1 0 0 ≠ 0 := by
  rw [check_ixPencil_unit]
  positivity

theorem check_ixDisc_origin : ixDisc 1 0 0 0 0 = 1 := by
  simp [ixDisc]

theorem check_ixDisc_ne : ixDisc 1 0 0 0 0 ≠ 0 := by
  rw [check_ixDisc_origin]
  norm_num

theorem check_ixOsc_unit : ixOsc 1 0 0 0 0 = 1 := by
  simp [ixOsc]

theorem check_ixOsc_ne : ixOsc 1 0 0 0 0 ≠ 0 := by
  rw [check_ixOsc_unit]
  norm_num

theorem check_ixOsc_landen_point : ixOsc 2 1 2 2 0 = 1 / Real.sqrt 5 := by
  unfold ixOsc
  have h1 : (2 : ℝ) + 1 + 2 * Real.cos 0 + 2 * Real.sin 0 = 5 := by
    rw [Real.cos_zero, Real.sin_zero]
    norm_num
  have h2 : (2 : ℝ) + 1 + 2 * Real.cos 0 - 2 * Real.sin 0 = 5 := by
    rw [Real.cos_zero, Real.sin_zero]
    norm_num
  rw [h1, h2]
  ring

/-- Affirmative check: identity map witnesses `ixPull 0 0 1 1 0`. -/
theorem check_ixPull_id : ixPull 0 0 1 1 0 := by
  refine ⟨fun x => x, fun _ => 0, fun _ => 1, rfl, rfl, rfl, fun x _ => ?_⟩
  refine ⟨hasDerivAt_id x, by ring, ?_⟩
  have h0 : ixA 0 x * 1 - (1 * ixA 0 x - 0 * (1 / ixA 0 x)) = 0 := by ring
  rw [h0]
  exact hasDerivAt_const x (0 : ℝ)

/-- Contrastive check: no pullback witness satisfies `ixPull 0 0 0 1 0`, since `r = 0` forces
`d x = 0` on `[0, π/2]`, contradicting `f 0 = 0` and `f (π/2) = π/2` via FTC. -/
theorem check_ixPull_not_r_zero : ¬ ixPull 0 0 0 1 0 := by
  rintro ⟨f, g, d, hf0, hfpi, _, hderiv⟩
  have hd0 : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt f 0 x := by
    intro x hx
    have hrel := (hderiv x hx).2.1
    have hdc : d x = 0 := by simpa [ixA] using hrel
    simpa [hdc] using (hderiv x hx).1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun _ => (0 : ℝ)) hd0 intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hfpi, hf0, sub_zero] at hftc
  have hpi : (0 : ℝ) < π / 2 := by positivity
  linarith

/-! ## Canonical Hypothesis-Satisfiability Witnesses for Parameterized Compared Theorems -/

/-- Binder-inhabitation witness for `T_17_16_eq_sum_sq`. -/
theorem sat_T_17_16_eq_sum_sq : ∃ (_k : ℕ), True :=
  ⟨0, trivial⟩

/-- Binder-inhabitation witness for `T_eq_sum`. -/
theorem sat_T_eq_sum : ∃ (_k : ℕ) (_b : ℤ) (_c : ℤ), True :=
  ⟨0, 14, 1, trivial⟩

/-- Binder-inhabitation witness for `ix_cos_moment`. -/
theorem sat_ix_cos_moment : ∃ (_k : ℕ) (_b : ℤ) (_r : ℤ), True :=
  ⟨0, 14, 1, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_dK`, `ix_dG`, and `ix_K_ode`. -/
theorem sat_ix_deriv_ode : ∃ (m : ℝ) (_ : m < 1), True :=
  ⟨1 / 2, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_addition`. -/
theorem sat_ix_addition :
    ∃ (m : ℝ) (s : ℝ) (_ : 0 < m) (_ : 0 < s) (_ : m + s < 1), True :=
  ⟨1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_rotate`. -/
theorem sat_ix_rotate :
    ∃ (a : ℝ) (r : ℝ) (q : ℝ) (_ : 0 < r) (_ : 2 * r < a) (_ : |q| < 1 / 4), True :=
  ⟨1, 1 / 4, 0, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_legendre`. -/
theorem sat_ix_legendre :
    ∃ (m : ℝ) (_ : 0 < m) (_ : m < 1), True :=
  ⟨1 / 2, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_landen`. -/
theorem sat_ix_landen :
    ∃ (V : ℝ) (U : ℝ) (B : ℝ) (C : ℝ) (n : ℝ)
      (_ : 0 ≤ U) (_ : U < V) (_ : B ^ 2 + C ^ 2 = 4 * V * U) (_ : n = 1 ∨ n = 2), True :=
  ⟨2, 1, 2, 2, 1, by norm_num, by norm_num, by norm_num, Or.inl rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `ix_product`
(`a = 1`, `r = 5 / 13`, `m = s = 1 / 26`). -/
theorem sat_ix_product :
    ∃ (a : ℝ) (r : ℝ) (m : ℝ) (s : ℝ)
      (_ : 0 < r) (_ : 2 * r < a) (_ : 0 < m) (_ : 0 < s) (_ : m + s < 1)
      (_ : m + s - 2 * m * s = 1 - a ^ 2 + r ^ 2 / 2)
      (_ : 2 * Real.sqrt (m * (1 - m) * s * (1 - s)) = r ^ 2 / 2), True := by
  refine ⟨1, 5 / 13, 1 / 26, 1 / 26, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, trivial⟩
  have hsq : (1 / 26 : ℝ) * (1 - 1 / 26) * (1 / 26) * (1 - 1 / 26) = (25 / 676 : ℝ) ^ 2 := by
    norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Hypothesis-satisfiability witness for `ix_transport` (identity pullback at `m = n = 0`). -/
theorem sat_ix_transport :
    ∃ (m : ℝ) (n : ℝ) (r : ℝ) (b : ℝ) (c : ℝ)
      (_ : ixPull m n r b c) (_ : m < 1) (_ : n < 1), True :=
  ⟨0, 0, 1, 1, 0, check_ixPull_id, by norm_num, by norm_num, trivial⟩

end SunSeriesIX1.Sanity
