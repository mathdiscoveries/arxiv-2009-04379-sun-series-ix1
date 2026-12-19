/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SunSeriesIX1.Defs
public import SunSeriesIX1.Prelims
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Pure-Kernel Proof of Zhi-Wei Sun's Type-IX Series `(IX1)` (`SunSeriesIX1.Proof`)

Unconditional real-analytic proof of `Arxiv2009_04379.sun_series_IX1` and all
supporting pillars (double-cosine period, spherical-mean elliptic addition law —
whose antecedent is Hobson's coupling specialization, proved here via the Legendre
ODE and a Wronskian argument — double-Landen 3-parameter pencil rotation,
tangent-vector evaluation, general differential transport `ix_transport` (with no
rationality requirement in `ixPull`) instantiated by the concrete degree-3 and
degree-5 rational-map construction `ix_maps` and its transport instances `ix_cubic`
and `ix_quintic` at singular modulus `15`, and Legendre's relation). Zero `sorry`,
zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace Arxiv2009_04379
open Polynomial
open scoped Real
noncomputable def ixCoeff (k : ℕ) : ℝ := (4290 * (k : ℝ) + 367) * (Nat.choose (2 * k) k : ℝ) / 4 ^ k
lemma ix_even_cos (n : ℕ) : (∫ x in (0 : ℝ)..π, Real.cos x ^ (2 * n)) =
      π * (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    rw [Nat.mul_succ, integral_cos_pow, Real.sin_pi, Real.sin_zero, ih, pow_succ]
    have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    push_cast; field_simp; linear_combination -2 * π * 4 ^ n * h
lemma ix_odd_cos (n : ℕ) : (∫ x in (0 : ℝ)..π, Real.cos x ^ (2 * n + 1)) = 0 := by
  induction n with
  | zero => simp [integral_cos]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, integral_cos_pow, ih]; simp
lemma ix_pure_moment (k : ℕ) (r : ℤ) : (∫ x in (0 : ℝ)..π, (2 * (r : ℝ) * Real.cos x) ^ k) =
      π * (((X ^ 2 + C (r ^ 2) : ℤ[X]) ^ k).coeff k : ℝ) := by
  rw [coeff_X_sq_add_C_pow]; simp_rw [mul_pow, intervalIntegral.integral_const_mul]
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [hn, ← two_mul, ix_even_cos, if_pos (dvd_mul_right 2 n),
      show 2 * n / 2 = n by omega, show 2 * n - n = n by omega]
    unfold Nat.centralBinom
    push_cast; rw [pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp
  · rw [hn, ix_odd_cos, if_neg (by omega)]
    simp
lemma ix_cos_moment (k : ℕ) (b r : ℤ) : (∫ x in (0 : ℝ)..π, ((b : ℝ) + 2 * (r : ℝ) * Real.cos x) ^ k) =
      π * (T k b (r ^ 2) : ℝ) := by
  rw [T_eq_sum]; simp_rw [add_pow (b : ℝ) _ k]; rw [intervalIntegral.integral_finsetSum, Int.cast_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, ix_pure_moment, coeff_X_sq_add_C_pow]
    push_cast; ring
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
-- Binomial-square representation of the second moment factor.
lemma ix_square_moment (k : ℕ) : (∫ y in (0 : ℝ)..π, (17 + 8 * Real.cos y) ^ k) =
      π * ((∑ i ∈ Finset.range (k+1), (k.choose i : ℤ)^2 * 16^i : ℤ) : ℝ) := by
  have hy := ix_cos_moment k 17 4
  norm_num at hy
  rwa [T_17_16_eq_sum_sq] at hy
lemma ix_separate (k : ℕ) : ixPeriod (fun z => ixCoeff k * z ^ k) = π ^ 2 * term k := by
  have hx := ix_cos_moment k 14 1
  have hy := ix_square_moment k
  norm_num at hx
  have hxy (x y : ℝ) : ixCoeff k * ixArg x y ^ k = (ixCoeff k / 784 ^ k * (14 + 2 * Real.cos x) ^ k) *
        (17 + 8 * Real.cos y) ^ k := by
    rw [ixArg, div_pow, mul_pow]; ring
  unfold ixPeriod; simp_rw [hxy, intervalIntegral.integral_const_mul, hy]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hx]; unfold term ixCoeff
  rw [T_17_16_eq_sum_sq, show (3136 : ℝ) = 4 * 784 by norm_num, mul_pow]; ring
noncomputable def ixB (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k
lemma ixB_step (k : ℕ) : ((k : ℝ) + 1) * ixB (k+1) = (k + 1 / 2 : ℝ) * ixB k := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * (k : ℝ) + 1) * Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold ixB; rw [pow_succ, ← mul_div_assoc, h]; ring
open Finset in
lemma ixB_square (n : ℕ) : ∑ p ∈ antidiagonal n, ixB p.1 * ixB p.2 = 1 := by
  induction n with
  | zero => simp [ixB, Nat.centralBinom]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    calc
      _ = (∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) * ixB p.1 * ixB p.2) +
          ∑ p ∈ antidiagonal (n+1), ixB p.1 * (p.2 * ixB p.2) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have e : (p.1 : ℝ) + p.2 = n + 1 := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← e]; ring
      _ = ((n : ℝ) + 1) * ∑ p ∈ antidiagonal n, ixB p.1 * ixB p.2 := by
        rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
          (f := fun p => ixB p.1 * (p.2 * ixB p.2))]
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_mul, mul_zero, zero_add,
          ixB_step, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have e : (p.1 : ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← e]; ring
      _ = _ := by rw [ih]
lemma ixB_prefix (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ixB k = (2 * n + 1 : ℝ) * ixB n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]; linear_combination -2 * ixB_step n
lemma ix_cauchy (a b : ℕ → ℝ) (z A B : ℝ) (ha : HasSum (fun k => a k * z ^ k) A)
    (hb : HasSum (fun k => b k * z ^ k) B) :
    HasSum (fun n => (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) * z ^ n)
      (A * B) := by
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : z ^ i * z ^ (n - i) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [← he]; ring
lemma ix_binomial (z : ℝ) (hz : 0 ≤ z) (hz' : z < 1) : HasSum (fun k => ixCoeff k * z ^ k) (ixKernel z) := by
  have hg := hasSum_geometric_of_lt_one hz hz'
  have hb : Summable (fun k => ixB k * z ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by unfold ixB; positivity) ?_ hg.summable
    intro k
    have hk : ixB k ≤ 1 := by
      rw [ixB, div_le_one (by positivity)]; exact centralBinom_le_four_pow_real k
    exact mul_le_of_le_one_left (pow_nonneg hz _) hk
  let s := ∑' k, ixB k * z ^ k
  have hsq : s * s = (1 - z)⁻¹ := by
    have h := ix_cauchy ixB ixB z s s hb.hasSum hb.hasSum
    have hc (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ixB k * ixB (n - k) = 1 := by
      simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ixB i * ixB j)] using ixB_square n
    simp_rw [hc, one_mul] at h
    exact h.unique hg
  have ht : 0 < 1 - z := sub_pos.mpr hz'
  have hs : s = (Real.sqrt (1 - z))⁻¹ := by
    have hn : 0 ≤ s := tsum_nonneg fun k => by unfold ixB; positivity
    rw [← Real.sqrt_inv, ← hsq, Real.sqrt_mul_self hn]
  have hg' : HasSum (fun k : ℕ => (1 : ℝ) * z ^ k) (1 - z)⁻¹ := by simpa using hg
  have h := ((ix_cauchy ixB (fun _ => 1) z s _ hb.hasSum hg').mul_left 2145).sub (hb.hasSum.mul_left 1778)
  change HasSum _ (2145 * (s * (1 - z)⁻¹) - 1778 * s) at h; rw [hs] at h
  have he : 2145 * ((Real.sqrt (1 - z))⁻¹ * (1 - z)⁻¹) - 1778 * (Real.sqrt (1 - z))⁻¹ = ixKernel z := by
    unfold ixKernel
    have hp := Real.sqrt_pos.mpr ht
    field_simp; rw [Real.sq_sqrt ht.le]; ring
  rw [he] at h
  refine h.congr_fun fun k => ?_
  simp only [mul_one, ixB_prefix]; unfold ixCoeff ixB Nat.centralBinom; ring
lemma ix_arg_bound (x y : ℝ) : |ixArg x y| ≤ 3 / 4 := by
  have hx : |14 + 2 * Real.cos x| ≤ 16 := by
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one x, Real.neg_one_le_cos x]
  have hy : |17 + 8 * Real.cos y| ≤ 25 := by
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one y, Real.neg_one_le_cos y]
  rw [ixArg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 784)]
  have h := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  linarith
lemma ix_integrate_once (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (b : ℕ → ℝ)
    (hb : Summable b) (hc : ∀ k, Continuous (g k))
    (h : ∀ k t, ‖g k t‖ ≤ b k) (hs : ∀ t, HasSum (fun k => g k t) (f t)) :
    HasSum (fun k => ∫ t in (0 : ℝ)..π, g k t) (∫ t in (0 : ℝ)..π, f t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => b k) (fun k => (hc k).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun t _ => h k t)
    (Filter.Eventually.of_forall fun _ _ => hb) intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ => hs t)
lemma ix_integrate (a : ℕ → ℝ) (f : ℝ → ℝ)
    (hs : ∀ z : ℝ, 0 ≤ z → z < 1 → HasSum (fun k => a k * z ^ k) (f z)) :
    HasSum (fun k => ixPeriod (fun z => a k * z ^ k)) (ixPeriod f) := by
  let b := fun k => ‖a k * (3 / 4 : ℝ) ^ k‖
  have hb : Summable b := (hs (3 / 4) (by norm_num) (by norm_num)).summable.norm
  have hbound (k : ℕ) (x y : ℝ) : ‖a k * ixArg x y ^ k‖ ≤ b k := by
    unfold b
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs (ixArg x y),
      Real.norm_eq_abs (3 / 4), abs_of_pos (by norm_num : (0:ℝ) < 3 / 4)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (ix_arg_bound x y) k) (norm_nonneg _)
  refine ix_integrate_once (fun k x => ∫ y in (0 : ℝ)..π, a k * ixArg x y ^ k)
    (fun x => ∫ y in (0 : ℝ)..π, f (ixArg x y))
    (fun k => b k * |π - 0|) (hb.mul_right _) ?_ ?_ ?_
  · intro k
    unfold ixArg; fun_prop
  · exact fun k x => intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => hbound k x y)
  · intro x
    refine ix_integrate_once (fun k y => a k * ixArg x y ^ k)
      (fun y => f (ixArg x y)) b hb ?_ (fun k y => hbound k x y) ?_
    · intro k
      unfold ixArg; fun_prop
    · intro y
      apply hs
      · unfold ixArg
        exact div_nonneg (mul_nonneg (by linarith [Real.neg_one_le_cos x])
          (by linarith [Real.neg_one_le_cos y])) (by norm_num)
      · exact lt_of_le_of_lt ((le_abs_self _).trans (ix_arg_bound x y)) (by norm_num)
lemma ix_series_period : HasSum term (ixPeriod ixKernel / π ^ 2) := by
  have h := ix_integrate ixCoeff ixKernel ix_binomial
  have he : (fun k => ixPeriod (fun z => ixCoeff k * z ^ k)) = (fun k => π ^ 2 * term k) := funext ix_separate
  rw [he] at h
  have hd := h.div_const (π ^ 2)
  have hs : (fun k => π ^ 2 * term k / π ^ 2) = term := by
    funext k
    field_simp [Real.pi_ne_zero]
  rwa [hs] at hd
section Isogenies
open Real
noncomputable def ixS : ℝ := (16 + √3 * (7 - √5)) / 32
lemma ix_modulus : 0 < ixM ∧ ixM < 1 := by
  have h : ixM < 1/2 := ixM_lt_half
  have he : 4 * ixM * (1-ixM) = 1 / (28 + 12 * √5) ^ 2 := ixM_mul_compl_value
  have hp : 0 < 4 * ixM * (1-ixM) := he.symm ▸ (by positivity : 0 < 1 / (28 + 12 * √5) ^ 2)
  exact ⟨by nlinarith [sq_nonneg ixM], by linarith⟩
lemma ixS_lt : ixS < 1 := by
  unfold ixS
  have ht : √3 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  linarith [ht, mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 5)]
lemma ix_transport {m n r b c : ℝ} (h : ixPull m n r b c) (hm' : m < 1) (hn' : n < 1) :
    ixK n = r * ixK m ∧ ixE n = b * ixE m - c * ixK m := by
  obtain ⟨f, g, d, h0, h1, hg, hd⟩ := h
  have ha (s : ℝ) : Continuous (ixA s) := by unfold ixA; fun_prop
  have hm : Continuous (fun x => 1 / ixA m x) := ixK_integrand_continuous hm'
  have hn : Continuous (fun x => 1 / ixA n x) := ixK_integrand_continuous hn'
  have chain {u : ℝ → ℝ} (hu : Continuous u) (x) (hx : x ∈ Set.uIcc 0 (π/2)) :
      HasDerivAt (fun t => ∫ y in (0 : ℝ)..f t, u y) (u (f x) * d x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 (f x))
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).comp x (hd x hx).1
  constructor
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun x => r * (1 / ixA m x)) (f := fun t => ∫ y in (0 : ℝ)..f t, 1 / ixA n y)
      (fun x hx => by rw [← (hd x hx).2.1]; exact chain hn x hx) (((continuous_const (y := r)).mul hm).intervalIntegrable 0 (π/2))
    rw [h0, h1, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_const_mul] at H; exact H.symm
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun x => b * ixA m x - c * (1 / ixA m x))
      (f := fun t => (∫ y in (0 : ℝ)..f t, ixA n y) - g t)
      (fun x hx => by simpa only [sub_sub_cancel] using! (chain (ha n) x hx).sub (hd x hx).2.2)
      (((continuous_const (y := b)).mul (ha m) |>.sub ((continuous_const (y := c)).mul hm)).intervalIntegrable 0 (π/2))
    rw [h0, h1, hg, intervalIntegral.integral_same, sub_sub_sub_cancel_right, sub_zero,
      intervalIntegral.integral_sub (f := fun x => b * ixA m x) (g := fun x => c * (1 / ixA m x))
        ((continuous_const.mul (ha m)).intervalIntegrable _ _)
        ((continuous_const.mul hm).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
    exact H.symm
abbrev ixPoly := ℝ × ℝ × ℝ
noncomputable def ixV (p : ixPoly) (t : ℝ) := p.1 + p.2.1*t + p.2.2*t^2
noncomputable def ixD (p : ixPoly) (t : ℝ) := p.2.1 + 2*p.2.2*t
def ixIdent (m n r b c : ℝ) (P Q D R : ixPoly) (t : ℝ) : Prop := let p := ixV P t
  let q := ixV Q t
  let d := ixV D t
  let s := ixV R t
  let a := 1-m*t
  let w := t*(1-t)
  t*p^2 + (1-t)*q^2 = d^2 ∧ d^2-n*t*p^2 = a*s^2 ∧
  p*q + 2*w*(ixD P t*q-p*ixD Q t) = r*d*s ∧
  2*((1-2*t)*a-m*w)*ixD D t*d + 4*w*a*(2*D.2.2*d-ixD D t^2) = r*(r*a*s^2 - b*a*d^2 + c*d^2)
def ixPos (p : ixPoly) := p.1 = 1 ∧ -1 < p.2.1 ∧ 0 ≤ p.2.2
def ixMap (m n r b c : ℝ) : Prop := ∃ P Q D R : ixPoly, ixPos Q ∧ ixPos D ∧ ixPos R ∧ ixV P 1 = ixV D 1 ∧
    ∀ t, ixIdent m n r b c P Q D R t
lemma ixM_explicit : ixM = (16 - √3 * (7 + √5))/32 := by
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h : 1 / (28 + 12 * √5) = (7-3*√5)/16 := by
    field_simp; linear_combination 36*h5
  have e : 1 - ixM = (1 + √(1 - 1 / (28 + 12 * √5)^2)) / 2 := ixM_one_sub _
  rw [show 1 / (28 + 12 * √5)^2 = ((7-3*√5)/16)^2 by rw [← h,div_pow,one_pow],
      show (1:ℝ) - ((7-3*√5)/16)^2 = (√3*(7+√5)/16)^2 by
        rw [div_pow (√3 * _), mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; linear_combination -3/64*h5,
      Real.sqrt_sq (by positivity)] at e
  linarith
set_option maxHeartbeats 8000000 in
lemma ix_maps : ixMap ixS (1 - ixM) (√3 * (1 + √5) / 2) (√3 * (√5 - 1) / 2) (1 - √3 / 2) ∧
    ixMap ixM ixS ((5 - √5) / 2) ((5 + √5) / 2) (√3 + √5 / 2) := by
  rw [ixM_explicit]; unfold ixS
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have pow (x a : ℝ) (h : x^2 = a) : x^3 = a*x ∧ x^4 = a^2 ∧ x^5 = a^2*x := by
    simp only [← h]; refine ⟨by ring,by ring,by ring⟩
  obtain ⟨h33,h34,h35⟩ := pow _ _ h3
  obtain ⟨h53,h54,h55⟩ := pow _ _ h5
  let u := √3
  let v := √5
  have hu : 1.732050 < u ∧ u < 1.732051 := by unfold u; constructor <;> nlinarith [Real.sqrt_nonneg 3]
  have hv : 2.236067 < v ∧ v < 2.236068 := by unfold v; constructor <;> nlinarith [Real.sqrt_nonneg 5]
  have hw : 3.872983 < u*v ∧ u*v < 3.872984 := by
    have e : (u*v)^2 = 15 := by unfold u v; rw [mul_pow,h3,h5]; norm_num
    have hp : 0 < u*v := by unfold u v; positivity
    constructor <;> nlinarith
  let a := (11-2*u+3*v-2*u*v)/8
  let z := (36-20*u-11*v+6*u*v)/16
  refine ⟨⟨((u+u*v)/2,a,0),(1,-a,0),(1,(3+2*u+3*v+2*u*v)/8,0), (1,(-2-u)/4,0),?_,?_,?_,?_,?_⟩,
    ⟨((5-v)/2,(-10+10*u+2*v-3*u*v)/4,z),(1,(-21+10*u+5*v-2*u*v)/8,z), (1,(5+10*u-5*v-2*u*v)/8,(10-v-2*u*v)/16),
      (1,(-8+u+u*v)/8,(9-2*u+v-2*u*v)/32),?_,?_,?_,?_,?_⟩⟩
  all_goals
    first
    | refine ⟨rfl, ?_, ?_⟩ <;> dsimp only [a,z] <;> linarith [hu.1,hu.2,hv.1,hv.2,hw.1,hw.2]
    | dsimp only [ixV,a,z,u,v]; ring1
    | intro t
      dsimp only [ixIdent,ixV,ixD,a,z,u,v]
      refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> simp only [h3,h5,h33,h34,h35,h53,h54,h55] <;> ring
noncomputable def ixScale (D R : ixPoly) (x : ℝ) := ixV R (sin x ^ 2) / ixV D (sin x ^ 2)
variable {m n r b c : ℝ} {P Q D R : ixPoly}
lemma ixVp (hd : ixPos D) (x : ℝ) : 0 < ixV D (sin x ^ 2) := by
  obtain ⟨h0,h1,h2⟩ := hd
  unfold ixV; rw [h0]
  have ht : sin x ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x]
  have hp : 0 < 1 + D.2.1 * sin x ^ 2 := by
    rcases (sq_nonneg (sin x)).eq_or_lt with h|h
    · rw [← h]; norm_num
    · nlinarith [mul_lt_mul_of_pos_right h1 h]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg h2 (sq_nonneg _))
lemma ixVd (D : ixPoly) (x : ℝ) : HasDerivAt (fun y => ixV D (sin y ^ 2)) (ixD D (sin x ^ 2) * (2*sin x*cos x)) x := by
  have h := (hasDerivAt_sin x).pow 2
  convert ((h.const_mul D.2.1).const_add D.1).add ((h.pow 2).const_mul D.2.2) using 1 <;> try rfl
  simp only [ixD,Pi.pow_apply]; ring
lemma ix_half_angle {X Y Z : ℝ → ℝ} {x a b d : ℝ} (hx : 0 ≤ X x) (hz : 0 < Z x)
    (hc : ∀ t, X t ^ 2 + Y t ^ 2 = Z t ^ 2)
    (dx : HasDerivAt X a x) (dy : HasDerivAt Y b x) (dz : HasDerivAt Z d x) :
    HasDerivAt (fun t => 2 * arctan (Y t / (Z t + X t))) ((X x*b-Y x*a)/Z x^2) x ∧
    sin (2 * arctan (Y x / (Z x + X x))) = Y x / Z x := by
  have hp := add_pos_of_pos_of_nonneg hz hx
  have h : 1 + (Y x / (Z x + X x))^2 = 2*Z x / (Z x + X x) := by
    field_simp; linear_combination hc x
  constructor
  · have e := ((dx.pow 2).add (dy.pow 2))
    rw [show X ^ 2 + Y ^ 2 = Z ^ 2 from funext hc] at e
    have he := e.unique (dz.pow 2)
    norm_num at he
    convert (dy.div (dz.add dx) hp.ne').arctan.const_mul 2 using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.div_apply,h]; field_simp; linear_combination b * hc x - Y x / 2 * he
  · rw [sin_two_mul,sin_arctan,cos_arctan,h]
    field_simp; rw [Real.sq_sqrt (by positivity)]; field_simp
lemma ix_angle_lift (hm : m < 1) (hq : ixPos Q) (hd : ixPos D) (hs : ixPos R)
    (he : ixV P 1 = ixV D 1) (h : ∀ t, ixIdent m n r b c P Q D R t) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ f (π/2) = π/2 ∧ ∀ x ∈ Set.uIcc 0 (π/2),
      HasDerivAt f (r * ixScale D R x) x ∧ ixA n (f x) = ixA m x * ixScale D R x := by
  let X (y : ℝ) := cos y * ixV Q (sin y^2)
  let Y (y : ℝ) := sin y * ixV P (sin y^2)
  let Z (y : ℝ) := ixV D (sin y^2)
  refine ⟨fun y => 2 * arctan (Y y / (Z y + X y)), by simp [Y], ?_, fun x hx => ?_⟩
  · have H := ixVp hd (π/2)
    rw [sin_pi_div_two,one_pow] at H; simp [X,Y,Z,he,H.ne',arctan_one]; ring
  have hc (t : ℝ) : cos t ^ 2 = 1-sin t^2 := by linarith [sin_sq_add_cos_sq t]
  have hu (t : ℝ) : X t ^ 2 + Y t ^ 2 = Z t ^ 2 := by
    unfold X Y Z; rw [mul_pow,mul_pow,hc,add_comm]; exact (h _).1
  rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)] at hx
  have hx' : 0 ≤ X x := mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩) (ixVp hq x).le
  obtain ⟨df,hf⟩ := ix_half_angle hx' (ixVp hd x) hu ((hasDerivAt_cos x).mul (ixVd Q x))
    ((hasDerivAt_sin x).mul (ixVd P x)) (ixVd D x)
  have hz := ixVp hd x
  constructor
  · convert df using 1
    unfold X Y Z ixScale; field_simp; ring_nf
    rw [hc]; linear_combination -(h (sin x^2)).2.2.1
  · have ha : 0 < ixA m x := one_div_pos.mp (ixK_integrand_pos hm x)
    have hn : 0 < ixScale D R x := div_pos (ixVp hs x) hz
    have e : ixA m x ^ 2 = 1-m*sin x^2 := Real.sq_sqrt (Real.sqrt_pos.mp ha).le
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos ha hn)).mpr; rw [← sq,mul_pow,e,hf]; unfold ixScale Y Z
    field_simp; linear_combination -(h (sin x^2)).2.1
lemma ix_correction (hm : m < 1) (hr : 0 < r) (hd : ixPos D) (h : ∀ t, ixIdent m n r b c P Q D R t) :
    ∃ g : ℝ → ℝ, g 0 = g (π/2) ∧ ∀ x ∈ Set.uIcc 0 (π/2),
      HasDerivAt g (ixA m x * ixScale D R x * (r * ixScale D R x) - (b * ixA m x - c * (1 / ixA m x))) x := by
  refine ⟨fun x => 2/r * (sin x * cos x * ixA m x) * (ixD D (sin x^2) / ixV D (sin x^2)), by simp, fun x _ => ?_⟩
  have hp : 0 < ixA m x := one_div_pos.mp (ixK_integrand_pos hm x)
  have ha : ixA m x ^ 2 = 1-m*sin x^2 := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have hc : cos x ^ 2 = 1-sin x^2 := by linarith [sin_sq_add_cos_sq x]
  have hs := (hasDerivAt_sin x).pow 2
  have da := (hs.const_mul m).const_sub 1 |>.sqrt (Real.sqrt_pos.mp hp).ne'
  have dp := (hs.const_mul (2*D.2.2)).const_add D.2.1
  have hv := ixVp hd x
  have dl := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul da
  have e := (h (sin x^2)).2.2.2
  convert (dl.const_mul (2/r)).mul (dp.div (ixVd D x) hv.ne') using 1 <;> try rfl
  norm_num [ixScale]; unfold ixA at *; field_simp
  ring_nf; rw [ha,hc]; unfold ixD at e ⊢
  linear_combination -e
lemma ix_pull_of_map (hm : m < 1) (hn : n < 1) (hr : 0 < r) (h : ixMap m n r b c) : ixPull m n r b c := by
  obtain ⟨P,Q,D,R,hq,hd,hs,he,H⟩ := h
  obtain ⟨f,h0,h1,hf⟩ := ix_angle_lift hm hq hd hs he H
  obtain ⟨g,hg,dg⟩ := ix_correction hm hr hd H
  refine ⟨f,g,fun x => r * ixScale D R x,h0,h1,hg,fun x hx => ?_⟩
  obtain ⟨df,ha⟩ := hf x hx
  refine ⟨df,?_,by rw [ha]; exact dg x hx⟩
  have hp : 0 < 1 / ixA n (f x) := ixK_integrand_pos hn _
  rw [ha] at hp ⊢
  have hne := (one_div_pos.mp hp).ne'
  have hd' := left_ne_zero_of_mul hne
  have hs' := right_ne_zero_of_mul hne
  field_simp
lemma ix_cubic : ixPull ixS (1 - ixM) (√3 * (1 + √5) / 2) (√3 * (√5 - 1) / 2) (1 - √3 / 2) :=
  ix_pull_of_map ixS_lt (sub_lt_self _ ix_modulus.1) (by positivity) ix_maps.1
lemma ix_quintic : ixPull ixM ixS ((5 - √5) / 2) ((5 + √5) / 2) (√3 + √5 / 2) :=
  ix_pull_of_map ix_modulus.2 ixS_lt (by
    have h : √5 < 5 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 5)).mpr (by norm_num)
    linarith) ix_maps.2
lemma ix_sqrt15 : √15 = √3 * √5 := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
theorem ix_complement_K : ixK (1 - ixM) = Real.sqrt 15 * ixK ixM := by
  rw [(ix_transport ix_cubic ixS_lt (sub_lt_self _ ix_modulus.1)).1,
      (ix_transport ix_quintic ix_modulus.2 ixS_lt).1, ix_sqrt15]
  linear_combination -√3 * ixK ixM / 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
theorem ix_complement_E : ixE (1 - ixM) = Real.sqrt 15 * ixE ixM - (Real.sqrt 5 + 1) * ixK ixM := by
  rw [(ix_transport ix_cubic ixS_lt (sub_lt_self _ ix_modulus.1)).2, (ix_transport ix_quintic ix_modulus.2 ixS_lt).1,
      (ix_transport ix_quintic ix_modulus.2 ixS_lt).2, ix_sqrt15]
  linear_combination
    (1 - √5) * ixK ixM / 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) +
    √3 * (ixE ixM - ixK ixM) / 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
end Isogenies
section Bailey
open Real
lemma ix_bailey_parameters :
    ixM + ixS - 2*ixM*ixS = 97/128 ∧
    2*√(ixM*(1-ixM)*ixS*(1-ixS)) = 1/128 ∧
    √3*(ixS-ixM) = 21/16 := by
  rw [ixM_explicit]
  unfold ixS
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h4 : √3 ^ 4 = 9 := by linear_combination (√3 ^ 2 + 3) * h
  have k4 : √5 ^ 4 = 25 := by linear_combination (√5 ^ 2 + 5) * k
  refine ⟨?_,?_,?_⟩
  · ring_nf; simp only [h,k]; ring
  · rw [show (1:ℝ)/128 = 2 * (1/256) by norm_num]
    congr 1
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/256)).mpr
    ring_nf
    simp only [h,k,h4,k4]
    ring
  · ring_nf; rw [h]; ring
open Filter Topology
def ixLegendreSol (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 b) ∧ ∃ p : ℝ → ℝ, p 0 = 0 ∧
    ContinuousOn p (Set.Icc 0 b) ∧ ∀ x ∈ Set.Ioo 0 b,
      HasDerivAt f (p x / (x*(1-x))) x ∧ HasDerivAt p (f x/4) x
open MeasureTheory
lemma ix_compact_diff {H A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [IsLocallyFiniteMeasure (volume : Measure A)]
    {p : H} {s k : Set A} (hk : IsCompact k) (hs : s ⊆ k) (F : H → A → ℝ)
    (hf : ∀ᶠ x in 𝓝 p, ∀ a, ContDiffAt ℝ 1 F.uncurry (x,a)) :
    ∃ D : H →L[ℝ] ℝ, HasFDerivAt (fun x => ∫ a in s, F x a) D p ∧
      ∀ v, D v = ∫ a in s, fderiv ℝ (fun x => F x a) p v := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  have hp := Metric.mem_closedBall_self (x := p) hr.le
  let G (x : H) (a : A) := fderiv ℝ (fun y => F y a) x
  have cf (x) (hx : x ∈ Metric.closedBall p r) : Continuous (F x) :=
    continuous_iff_continuousAt.mpr fun a =>
      (h hx a).continuousAt.comp (f := fun b => (x,b)) (by fun_prop)
  have cg (x) (hx : x ∈ Metric.closedBall p r) (a : A) : ContinuousAt G.uncurry (x,a) := by
    have e : ContDiffAt ℝ 1 (fun z : (H × A) × H => F z.2 z.1.2) ((x,a),x) :=
      (h hx a).comp _ (g := F.uncurry) (f := fun z : (H × A) × H => (z.2,z.1.2)) (by fun_prop)
    exact (ContDiffAt.fderiv (f := fun z : H × A => fun y => F y z.2)
      (g := Prod.fst) (m := 0) e contDiffAt_fst (by simp)).continuousAt
  have cp : Continuous (G p) := continuous_iff_continuousAt.mpr fun a =>
    (cg p hp a).comp (f := fun b => (p,b)) (by fun_prop)
  have ig : IntegrableOn (G p) s := (cp.continuousOn.integrableOn_compact hk).mono_set hs
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p r).prod hk).exists_bound_of_continuousOn
    (f := G.uncurry) (fun z hz => (cg z.1 hz.1 z.2).continuousWithinAt)
  refine ⟨∫ a in s, G p a, ?_, fun v => ContinuousLinearMap.integral_apply ig v⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds p hr) ?_
    (((cf p hp).continuousOn.integrableOn_compact hk).mono_set hs) ig.aestronglyMeasurable ?_
    ((continuous_const.continuousOn.integrableOn_compact hk).mono_set hs) ?_
  · filter_upwards [Metric.closedBall_mem_nhds p hr] with x hx using (cf x hx).aestronglyMeasurable
  · have ha' : ∀ᵐ a ∂(volume.restrict s), a ∈ k :=
      ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem hk.measurableSet)
    filter_upwards [ha'] with a ha
    exact fun x hx => hC (x,a) ⟨hx,ha⟩
  · exact ae_of_all _ fun a x hx =>
      (((h hx a).differentiableAt (by norm_num)).comp x
        (f := fun y => (y,a)) (by fun_prop)).hasFDerivAt
lemma ix_int_diff {p b : ℝ} (hb : 0 ≤ b) (F : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ᶠ x in 𝓝 p, ∀ a, ContDiffAt ℝ 1 F.uncurry (x,a))
    (hd : ∀ a, HasDerivAt (fun x => F x a) (g a) p) :
    HasDerivAt (fun x => ∫ a in (0:ℝ)..b, F x a) (∫ a in (0:ℝ)..b, g a) p := by
  obtain ⟨D,d,e⟩ := ix_compact_diff (isCompact_Icc (a := 0) (b := b)) Set.Ioc_subset_Icc_self F hf
  simp_rw [intervalIntegral.integral_of_le hb]
  have t := d.hasDerivAt
  rw [e] at t
  have eq (a : ℝ) : fderiv ℝ (fun x => F x a) p 1 = g a := (hd a).deriv
  simpa only [eq] using t
lemma ix_int_cont {s : Set ℝ} (b : ℝ) (F : ℝ → ℝ → ℝ)
    (h : ∀ x ∈ s, ∀ t, ContinuousAt F.uncurry (x,t)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..b, F x t) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x : s => F x.val)
  exact continuous_iff_continuousAt.mpr fun z =>
    (h _ z.1.property z.2).comp (f := fun y : s × ℝ => (y.1.val,y.2)) (by fun_prop)
lemma ix_smooth {f g : ℝ → ℝ} (d : ∀ x < 1, HasDerivAt f (g x) x)
    (c : ContinuousOn g (Set.Iio 1)) {x : ℝ} (hx : x < 1) : ContDiffAt ℝ 1 f x := by
  have e : ContDiffOn ℝ (0+1) f (Set.Iio 1) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun t ht => (d t ht).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (c.congr fun t ht => (d t ht).deriv)⟩
  exact e.contDiffAt (Iio_mem_nhds hx)
lemma ix_pos {m : ℝ} (h : m < 1) (t : ℝ) : 0 < ixA m t :=
  one_div_pos.mp (ixK_integrand_pos h t)
lemma ix_A_smooth {m : ℝ} (h : m < 1) (t : ℝ) :
    ContDiffAt ℝ 1 ixA.uncurry (m,t) := by
  unfold Function.uncurry ixA
  exact ContDiffAt.sqrt (by fun_prop) (sqrt_pos.mp (ix_pos h t)).ne'
lemma ix_A_der {m : ℝ} (h : m < 1) (t : ℝ) :
    HasDerivAt (fun x => ixA x t) (-(sin t^2)/(2*ixA m t)) m := by
  simpa [ixA] using (((hasDerivAt_id' m).mul_const (sin t^2)).const_sub 1).sqrt
    (sqrt_pos.mp (ix_pos h t)).ne'
lemma ix_dK (m : ℝ) (h : m < 1) : HasDerivAt ixK (ixG m) m := by
  refine ix_int_diff (by positivity : (0:ℝ) ≤ π/2) (fun x t => 1/ixA x t)
    (fun t => sin t^2/(2*ixA m t^3)) ?_ ?_
  · filter_upwards [Iio_mem_nhds h] with x hx
    exact fun t => contDiffAt_const.div (ix_A_smooth hx t) (ix_pos hx t).ne'
  · intro t
    convert! (hasDerivAt_const m (1:ℝ)).div (ix_A_der h t) (ix_pos h t).ne' using 1
    field_simp [(ix_pos h t).ne']; ring
lemma ix_dG (m : ℝ) (h : m < 1) : HasDerivAt ixG (ixJ m) m := by
  refine ix_int_diff (by positivity : (0:ℝ) ≤ π/2) (fun x t => sin t^2/(2*ixA x t^3))
    (fun t => 3*sin t^4/(4*ixA m t^5)) ?_ ?_
  · filter_upwards [Iio_mem_nhds h] with x hx
    intro t
    unfold Function.uncurry
    exact ContDiffAt.div (by fun_prop) (contDiffAt_const.mul ((ix_A_smooth hx t).pow 3))
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (ix_pos hx t).ne'))
  · intro t
    convert! (hasDerivAt_const m (sin t^2)).div (((ix_A_der h t).pow 3).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (ix_pos h t).ne')) using 1
    simp only [Pi.pow_apply]
    field_simp [(ix_pos h t).ne']; ring
lemma ix_K_smooth {m : ℝ} (h : m < 1) : ContDiffAt ℝ 1 ixK m :=
  ix_smooth ix_dK (fun t ht => (ix_dG t ht).continuousAt.continuousWithinAt) h
lemma ix_J_cont : ContinuousOn ixJ (Set.Iio 1) := by
  refine ix_int_cont (π/2) (fun x t => 3*sin t^4/(4*ixA x t^5)) ?_
  intro x hx t
  unfold Function.uncurry
  exact ContinuousAt.div (by fun_prop) (continuousAt_const.mul ((ix_A_smooth hx t).continuousAt.pow 5))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (ix_pos hx t).ne'))
lemma ix_G_smooth {m : ℝ} (h : m < 1) : ContDiffAt ℝ 1 ixG m :=
  ix_smooth ix_dG ix_J_cont h
set_option maxHeartbeats 900000 in
theorem ix_K_ode {m : ℝ} (h : m < 1) :
    m * (1 - m) * ixJ m + (1 - 2 * m) * ixG m = ixK m / 4 := by
  let F (t : ℝ) := -(sin t*cos t)/(4*ixA m t^3)
  let j (t : ℝ) := 3*sin t^4/(4*ixA m t^5)
  let g (t : ℝ) := sin t^2/(2*ixA m t^3)
  let k (t : ℝ) := 1/ixA m t
  have cj : Continuous j := Continuous.div (by fun_prop) (by unfold ixA; fun_prop)
    (fun t => mul_ne_zero (by norm_num) (pow_ne_zero _ (ix_pos h t).ne'))
  have cg : Continuous g := Continuous.div (by fun_prop) (by unfold ixA; fun_prop)
    (fun t => mul_ne_zero (by norm_num) (pow_ne_zero _ (ix_pos h t).ne'))
  have ck : Continuous k := ixK_integrand_continuous h
  have d (t) : HasDerivAt F (m*(1-m)*j t+(1-2*m)*g t-k t/4) t := by
    have hp := ix_pos h t
    have ha : HasDerivAt (ixA m) (-(m*(2*sin t*cos t))/(2*ixA m t)) t := by
      simpa [ixA] using! ((((hasDerivAt_sin t).pow 2).const_mul m).const_sub 1).sqrt
        (sqrt_pos.mp hp).ne'
    convert! ((hasDerivAt_sin t).mul (hasDerivAt_cos t)).neg.div
      ((ha.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne')) using 1
    simp only [j,g,k,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply]
    field_simp
    have hh : ixA m t^2 = 1-m*sin t^2 := sq_sqrt (sqrt_pos.mp hp).le
    ring_nf
    simp only [show ixA m t^6 = (1-m*sin t^2)^3 by rw [← hh]; ring,
      show ixA m t^4 = (1-m*sin t^2)^2 by rw [← hh]; ring,hh,
      show cos t^2 = 1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
    ring
  have c1 : Continuous (fun t => m*(1-m)*j t) := continuous_const.mul cj
  have c2 : Continuous (fun t => (1-2*m)*g t) := continuous_const.mul cg
  have i : IntervalIntegrable (fun t => m*(1-m)*j t+(1-2*m)*g t) volume 0 (π/2) :=
    (c1.add c2).intervalIntegrable _ _
  have l := (ck.div_const 4).intervalIntegrable (μ := volume) 0 (π/2)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := fun t => m*(1-m)*j t+(1-2*m)*g t-k t/4) (fun t _ => d t) (i.sub l)
  rw [intervalIntegral.integral_sub i l,intervalIntegral.integral_add
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,show F (π/2) = 0 by simp [F],show F 0 = 0 by simp [F],
    sub_zero] at eq
  exact sub_eq_zero.mp eq
noncomputable def ixRad (s t : ℝ) := √(t*(1-t)*s*(1-s))
noncomputable def ixLat (s t x : ℝ) := t+s-2*t*s+2*ixRad s t*cos x
noncomputable def ixVel (s t x : ℝ) := t*(1-t)*(1-2*s)+(1-2*t)*ixRad s t*cos x
lemma ix_rad_sq {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s < 1) :
    ixRad s t^2 = t*(1-t)*s*(1-s) := by
  have ht' : 0 < 1-t := by linarith
  have hs' : 0 < 1-s := by linarith
  exact sq_sqrt (by positivity)
lemma ix_lat_lt {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s < 1) (x : ℝ) :
    ixLat s t x < 1 := by
  have eq : (1-t-s+2*t*s)^2-(2*ixRad s t)^2 = (1-t-s)^2 := by
    rw [mul_pow,ix_rad_sq ht hs h]; ring
  have hp : 0 ≤ ixRad s t := sqrt_nonneg _
  have h1 : 2*ixRad s t < 1-t-s+2*t*s := by
    nlinarith [sq_pos_of_pos (show 0 < 1-t-s by linarith),mul_nonneg ht hs]
  unfold ixLat; nlinarith [mul_le_of_le_one_right hp (cos_le_one x)]
lemma ix_rad_smooth {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : t+s < 1) :
    ContDiffAt ℝ 1 (ixRad s) t := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [show ixRad 0 = fun _ => 0 by funext; simp [ixRad]]; exact contDiffAt_const
  · have ht' : 0 < 1-t := by linarith
    have hs' : 0 < 1-s := by linarith
    unfold ixRad
    exact ContDiffAt.sqrt (by fun_prop) (by positivity)
lemma ix_rad_der {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : t+s < 1) :
    HasDerivAt (ixRad s) ((1-2*t)*ixRad s t/(2*(t*(1-t)))) t := by
  have ht' : 0 < 1-t := by linarith
  rcases hs.eq_or_lt with rfl|hs
  · rw [show ixRad 0 = fun _ => 0 by funext; simp [ixRad]]
    simp [hasDerivAt_const]
  · have hs' : 0 < 1-s := by linarith
    have hp : 0 < t*(1-t)*s*(1-s) := by positivity
    have d := ((((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).mul_const s).mul_const
      (1-s)).sqrt hp.ne'
    unfold ixRad
    convert! d using 1
    simp only [Pi.mul_apply]
    field_simp
    rw [sq_sqrt hp.le]; ring
lemma ix_sphere {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : t+s < 1) (x : ℝ) :
    HasDerivAt (fun y => ixLat s y x) (ixVel s t x/(t*(1-t))) t ∧
    HasDerivAt (fun y => ixVel s y x)
      (1-2*ixLat s t x + ixRad s t/(2*(t*(1-t)))*cos x) t ∧
    ixVel s t x^2/(t*(1-t)) = ixLat s t x*(1-ixLat s t x)-s*(1-s)*sin x^2 := by
  have ht' : 0 < 1-t := by linarith
  have dt := hasDerivAt_id' t
  have dr := ix_rad_der ht hs h
  refine ⟨?_,?_,?_⟩
  · convert! ((dt.add_const s).sub ((dt.const_mul 2).mul_const s)).add
      ((dr.const_mul 2).mul_const (cos x)) using 1
    unfold ixVel; field_simp
  · convert! ((dt.mul (dt.const_sub 1)).mul_const (1-2*s)).add
      ((((dt.const_mul 2).const_sub 1).mul dr).mul_const (cos x)) using 1
    simp only [ixLat]; field_simp; ring
  · unfold ixVel ixLat
    field_simp
    ring_nf
    rw [ix_rad_sq ht.le hs h,show sin x^2 = 1-cos x^2 by linarith [sin_sq_add_cos_sq x]]
    ring
noncomputable def ixMeanFlux (s t x : ℝ) := ixVel s t x * ixG (ixLat s t x)
-- The longitude contribution is a total derivative with zero boundary values.
noncomputable def ixLongitude (s t x : ℝ) :=
  ixRad s t / (2*(t*(1-t))) * cos x * ixG (ixLat s t x) -
    s*(1-s)*sin x^2 * ixJ (ixLat s t x)
lemma ix_longitude_zero {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : t+s < 1) :
    Continuous (ixLongitude s t) ∧ (∫ x in (0:ℝ)..π, ixLongitude s t x) = 0 := by
  let a := ixRad s t / (2*(t*(1-t)))
  let F (x : ℝ) := a * sin x * ixG (ixLat s t x)
  have hl := ix_lat_lt ht.le hs h
  have cl : Continuous (ixLat s t) := by unfold ixLat; fun_prop
  have cg : Continuous (fun x => ixG (ixLat s t x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (ix_dG _ (hl x)).continuousAt.comp cl.continuousAt
  have cj : Continuous (fun x => ixJ (ixLat s t x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (ix_J_cont.continuousAt (Iio_mem_nhds (hl x))).comp cl.continuousAt
  have c : Continuous (ixLongitude s t) := by
    unfold ixLongitude
    exact ((continuous_const.mul continuous_cos).mul cg).sub
      ((continuous_const.mul (continuous_sin.pow 2)).mul cj)
  refine ⟨c,?_⟩
  have da : a * (2*ixRad s t) = s*(1-s) := by
    have h1 : 0 < 1-t := by linarith
    unfold a
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linear_combination 2 * ix_rad_sq ht.le hs h
  have d (x) : HasDerivAt F (ixLongitude s t x) x := by
    have dl : HasDerivAt (ixLat s t) (2*ixRad s t * -sin x) x :=
      ((hasDerivAt_cos x).const_mul _).const_add _
    convert! ((hasDerivAt_sin x).const_mul a).mul ((ix_dG _ (hl x)).comp x dl) using 1
    change a * cos x * ixG (ixLat s t x) - s*(1-s)*sin x^2 * ixJ (ixLat s t x) = _
    rw [← da, Function.comp_apply]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := ixLongitude s t) (fun x _ => d x) (c.intervalIntegrable (μ := volume) 0 π)
  simpa [F] using e
lemma ix_flux_der {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : t+s < 1) (x : ℝ) :
    HasDerivAt (fun y => ixMeanFlux s y x)
      (ixK (ixLat s t x)/4 + ixLongitude s t x) t := by
  obtain ⟨dl,dv,eq⟩ := ix_sphere ht hs h x
  have hl := ix_lat_lt ht.le hs h x
  convert! dv.mul ((ix_dG _ hl).comp t dl) using 1
  unfold ixLongitude
  rw [← ix_K_ode hl, Function.comp_apply]
  linear_combination -ixJ (ixLat s t x) * eq
lemma ix_mean_ode {m s : ℝ} (_hm : 0 < m) (hs : 0 ≤ s) (h : m+s < 1) :
    ixLegendreSol (fun t => ixMean t s) m := by
  let K (t x : ℝ) := ixK (ixLat s t x)
  let P (t : ℝ) := ∫ x in (0:ℝ)..π, ixMeanFlux s t x
  have bound (t) (ht : t ∈ Set.Icc 0 m) := ix_lat_lt ht.1 hs (show t+s < 1 by linarith [ht.2])
  have cl : Continuous (ixLat s).uncurry := by unfold Function.uncurry ixLat ixRad; fun_prop
  have cv : Continuous (ixVel s).uncurry := by unfold Function.uncurry ixVel ixRad; fun_prop
  refine ⟨ix_int_cont π K ?_,P,?_,ix_int_cont π (ixMeanFlux s) ?_,?_⟩
  · intro t ht x
    exact (ix_dK _ (bound t ht x)).continuousAt.comp
      (x := (t,x)) (f := (ixLat s).uncurry) cl.continuousAt
  · simp [P,ixMeanFlux,ixVel,ixRad]
  · intro t ht x
    exact cv.continuousAt.mul ((ix_dG _ (bound t ht x)).continuousAt.comp
      (x := (t,x)) (f := (ixLat s).uncurry) cl.continuousAt)
  intro t ht
  have ht' := ht.1
  have hts : t+s < 1 := by linarith [ht.2]
  have smooth : ∀ᶠ y in 𝓝 t, ∀ x, ContDiffAt ℝ 1 K.uncurry (y,x) ∧
      ContDiffAt ℝ 1 (ixMeanFlux s).uncurry (y,x) := by
    filter_upwards [Ioo_mem_nhds ht' (show t < 1-s by linarith)] with y hy
    intro x
    have hy' : y+s < 1 := by linarith [hy.2]
    have hl := ix_lat_lt hy.1.le hs hy' x
    have dr : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => ixRad s z.1) (y,x) :=
      (ix_rad_smooth hy.1 hs hy').comp (y,x) (g := ixRad s) (f := Prod.fst) contDiffAt_fst
    have dl : ContDiffAt ℝ 1 (ixLat s).uncurry (y,x) := by
      unfold Function.uncurry ixLat
      exact ContDiffAt.add (by fun_prop) ((contDiffAt_const.mul dr).mul (by fun_prop))
    have dv : ContDiffAt ℝ 1 (ixVel s).uncurry (y,x) := by
      unfold Function.uncurry ixVel
      exact ContDiffAt.add (by fun_prop) ((ContDiffAt.mul (by fun_prop) dr).mul (by fun_prop))
    exact ⟨(ix_K_smooth hl).comp (y,x) (g := ixK) (f := (ixLat s).uncurry) dl,
      dv.mul ((ix_G_smooth hl).comp (y,x) (g := ixG) (f := (ixLat s).uncurry) dl)⟩
  constructor
  · unfold P
    rw [← intervalIntegral.integral_div]
    refine ix_int_diff pi_pos.le K (fun x => ixMeanFlux s t x / (t*(1-t)))
      (smooth.mono fun y hy x => (hy x).1) ?_
    intro x
    convert! (ix_dK _ (ix_lat_lt ht'.le hs hts x)).comp t (ix_sphere ht' hs hts x).1 using 1
    unfold ixMeanFlux
    ring
  · obtain ⟨c,z⟩ := ix_longitude_zero ht' hs hts
    have ck : Continuous (K t) := continuous_iff_continuousAt.mpr fun x =>
      (smooth.self_of_nhds x).1.continuousAt.comp (x := x) (g := K.uncurry) (f := fun a => (t,a)) (by fun_prop)
    have d := ix_int_diff pi_pos.le (ixMeanFlux s) (fun x => K t x/4 + ixLongitude s t x)
      (smooth.mono fun y hy x => (hy x).2) (ix_flux_der ht' hs hts)
    rw [intervalIntegral.integral_add ((ck.div_const 4).intervalIntegrable _ _)
      (c.intervalIntegrable _ _),z,add_zero,intervalIntegral.integral_div] at d
    exact d
lemma ix_const {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn f (Set.Icc 0 b))
    (hd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f 0 x) : f b = f 0 := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℝ))
    hb.le hc hd (intervalIntegrable_const)
  simpa [sub_eq_zero] using e.symm
lemma ix_ratio {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ixLegendreSol f b) (hg : ixLegendreSol g b)
    (hn : ∀ x ∈ Set.Icc 0 b, g x ≠ 0) : f b / g b = f 0 / g 0 := by
  obtain ⟨cf,p,hp,cp,df⟩ := hf
  obtain ⟨cg,q,hq,cq,dg⟩ := hg
  apply ix_const hb (cf.div cg hn)
  intro x hx
  have h0 : Set.Icc 0 x ⊆ Set.Icc 0 b := Set.Icc_subset_Icc_right hx.2.le
  have w := ix_const hx.1 (((cp.mul cg).sub (cf.mul cq)).mono h0) (by
    intro t ht
    have hy : t ∈ Set.Ioo 0 b := ⟨ht.1, ht.2.trans hx.2⟩
    rw [show (0:ℝ) = (f t/4*g t+p t*(q t/(t*(1-t)))) -
        (p t/(t*(1-t))*q t+f t*(g t/4)) by ring]
    exact ((df t hy).2.mul (dg t hy).1).sub ((df t hy).1.mul (dg t hy).2))
  change p x*g x-f x*q x = p 0*g 0 - f 0*q 0 at w
  simp only [hp,hq,zero_mul,mul_zero,sub_zero] at w
  have he := (df x hx).1.div (dg x hx).1 (hn x ⟨hx.1.le,hx.2.le⟩)
  rw [show p x / (x*(1-x))*g x - f x*(q x/(x*(1-x))) =
      (p x*g x - f x*q x)/(x*(1-x)) by ring, w,zero_div,zero_div] at he
  exact he
theorem ix_addition {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (h : m + s < 1) :
    ixMean m s = 2 * ixK m * ixK s := by
  have ht : m < 1 := by linarith
  have z (x : ℝ) : ixMean x 0 = π * ixK x := by simp [ixMean]
  have n (x : ℝ) (hx : x ∈ Set.Icc 0 m) : ixMean x 0 ≠ 0 := by
    rw [z]; exact mul_ne_zero pi_ne_zero (ixK_pos (hx.2.trans_lt ht)).ne'
  have e := ix_ratio hm (ix_mean_ode hm hs.le h)
    (ix_mean_ode hm (le_refl 0) (by simpa using ht)) n
  have z' : ixMean 0 s = π * ixK s := by simp [ixMean]
  have k : ixK 0 = π / 2 := ixK_zero
  simp only [z,z',k] at e
  have hk : 0 < ixK m := ixK_pos ht
  field_simp [pi_ne_zero] at e; linarith
lemma ix_K_diff {m : ℝ} (hm : 0 < m) (ht : m < 1) :
    HasDerivAt ixK (((∫ t in (0:ℝ)..π/2, 1/(√(1-m*sin t^2))^3)-ixK m)/(2*m)) m := by
  have cp (t : ℝ) := ix_delta_positive hm.le ht t
  have c : Continuous (fun t => 1 / (√(1-m*sin t^2))^3) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero _ (sqrt_pos.mpr (cp t)).ne')
  unfold ixK
  rw [← intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    ((ixK_integrand_continuous ht).intervalIntegrable _ _), ← intervalIntegral.integral_div]
  apply ix_int_diff (by positivity) (fun x t => 1/√(1-x*sin t^2))
  · filter_upwards [Ioo_mem_nhds hm ht] with x hx
    intro t
    have e := ix_delta_positive hx.1.le hx.2 t
    unfold Function.uncurry
    exact contDiffAt_const.div (ContDiffAt.sqrt (by fun_prop) e.ne') (sqrt_pos.mpr e).ne'
  · intro t
    have e := sqrt_pos.mpr (cp t)
    convert! (hasDerivAt_const m (1:ℝ)).div
      ((((hasDerivAt_id' m).mul_const (sin t^2)).const_sub 1).sqrt (cp t).ne') e.ne' using 1
    field_simp
    nlinarith [sq_sqrt (cp t).le]
lemma ix_K_flow {m : ℝ} (hm : 0 < m) (ht : m < 1) :
    HasDerivAt ixK ((ixE m - (1-m)*ixK m)/(2*m*(1-m))) m := by
  have h := ix_K_diff hm ht
  rw [ix_delta_cube hm.le ht] at h
  have ht' : 0 < 1-m := sub_pos.mpr ht
  rw [show (ixE m - (1-m)*ixK m)/(2*m*(1-m)) =
    (ixE m/(1-m)-ixK m)/(2*m) by field_simp]
  exact h
noncomputable def ixU₁ : ℝ := -1024*√3*√5/3 - 2560*√3/7
noncomputable def ixU₂ : ℝ := -1024*√3*√5/3 + 2560*√3/7
noncomputable def ixLine (m u t : ℝ) := m+t*(u*m*(1-m))
noncomputable def ixDk (m u : ℝ) := u*(ixE m-(1-m)*ixK m)/2
lemma ix_line_diff {m : ℝ} (hm : 0 < m) (ht : m < 1) (u : ℝ) :
    HasDerivAt (fun t => ixK (ixLine m u t)) (ixDk m u) 0 := by
  have e : ixLine m u 0 = m := by simp [ixLine]
  have h : HasDerivAt (ixLine m u) (u*m*(1-m)) 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).mul_const (u*m*(1-m))).const_add m using 1; ring
  have d : HasDerivAt ixK ((ixE m-(1-m)*ixK m)/(2*m*(1-m))) (ixLine m u 0) := by
    rw [e]; exact ix_K_flow hm ht
  have ht' : 0 < 1-m := by linarith
  rw [show ixDk m u = ((ixE m-(1-m)*ixK m)/(2*m*(1-m)))*(u*m*(1-m)) by
    unfold ixDk; field_simp]
  exact d.comp 0 h
noncomputable def ixSlope := 2*ixDk ixM ixU₁*ixK ixS + 2*ixK ixM*ixDk ixS ixU₂
set_option maxHeartbeats 1200000 in
lemma ix_cm_value :
    2989/4*(2*ixK ixM*ixK ixS) - 1029/64*ixSlope = 5390*ixMixed := by
  obtain ⟨hK,hE⟩ := ix_transport ix_quintic ix_modulus.2 ixS_lt
  unfold ixSlope ixDk ixMixed ixU₁ ixU₂
  rw [hK,hE,ix_sqrt15]
  generalize ixK ixM = k
  generalize ixE ixM = e
  rw [ixM_explicit]; unfold ixS
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have j := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have j3 : √5^3 = 5*√5 := by rw [pow_succ,j]
  ring_nf
  simp only [h,j,j3]
  ring
noncomputable def ixL := ixLine ixM ixU₁
noncomputable def ixH := ixLine ixS ixU₂
noncomputable def ixC (t : ℝ) := ixL t + ixH t - 2*ixL t*ixH t
noncomputable def ixBend (t : ℝ) := 2*√(ixL t*(1-ixL t)*ixH t*(1-ixH t))
noncomputable def ixAxis (t : ℝ) := √(1-ixC t+ixBend t)
noncomputable def ixRadius (t : ℝ) := √(2*ixBend t)
lemma ix_start : ixC 0 = 97/128 ∧ ixBend 0 = 1/128 ∧
    ixAxis 0 = 1/2 ∧ ixRadius 0 = 1/8 := by
  have a : ixC 0 = 97/128 := by simpa [ixC,ixL,ixH,ixLine] using ix_bailey_parameters.1
  have b : ixBend 0 = 1/128 := by simpa [ixBend,ixL,ixH,ixLine] using ix_bailey_parameters.2.1
  refine ⟨a,b,?_,?_⟩
  · unfold ixAxis; rw [a,b]; exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  · unfold ixRadius; rw [b]; exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
set_option maxHeartbeats 1800000 in
lemma ix_tangent :
    ixU₁*ixM*(1-ixM)*(1-2*ixS) + ixU₂*ixS*(1-ixS)*(1-2*ixM) = -505/4 ∧
    ixU₁*(1-2*ixM) + ixU₂*(1-2*ixS) = -1600 := by
  rw [ixM_explicit]; unfold ixS ixU₁ ixU₂
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have j := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h4 : √3^4 = 9 := by linear_combination (√3^2+3)*h
  have j4 : √5^4 = 25 := by linear_combination (√5^2+5)*j
  constructor
  · ring_nf; simp only [h,j,h4,j4]; ring
  · ring_nf; simp only [h,j]; ring
lemma ix_curve_diff : HasDerivAt ixAxis 120 0 ∧ HasDerivAt ixRadius (-50) 0 := by
  have l : HasDerivAt ixL (ixU₁*ixM*(1-ixM)) 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).mul_const (ixU₁*ixM*(1-ixM))).const_add ixM using 1; ring
  have r : HasDerivAt ixH (ixU₂*ixS*(1-ixS)) 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).mul_const (ixU₂*ixS*(1-ixS))).const_add ixS using 1; ring
  have e : ixL 0 = ixM := by simp [ixL,ixLine]
  have f : ixH 0 = ixS := by simp [ixH,ixLine]
  have c := (l.add r).sub ((l.const_mul 2).mul r)
  simp only [e,f] at c
  have dc : HasDerivAt ixC (-505/4) 0 := by
    convert! c using 1
    linear_combination -ix_tangent.1
  let p (t : ℝ) := ixL t*(1-ixL t)*ixH t*(1-ixH t)
  have b : √(p 0) = 1/256 := by
    have h : 2*√(p 0) = 1/128 := ix_start.2.1
    linarith
  have bp : 0 < p 0 := Real.sqrt_pos.mp (by rw [b];norm_num)
  have dp : HasDerivAt p (-1600*p 0) 0 := by
    convert! ((l.mul (l.const_sub 1)).mul r).mul (r.const_sub 1) using 1
    unfold p; simp only [Pi.mul_apply,e,f]
    linear_combination -ixM*(1-ixM)*ixS*(1-ixS)*ix_tangent.2
  have db : HasDerivAt ixBend (-25/4) 0 := by
    convert! (dp.sqrt bp.ne').const_mul 2 using 1
    have h := Real.sq_sqrt bp.le
    rw [b] at h ⊢
    rw [← h]; norm_num
  have a : 0 < 1-ixC 0+ixBend 0 := by rw [ix_start.1,ix_start.2.1]; norm_num
  have d : 0 < 2*ixBend 0 := by rw [ix_start.2.1]; norm_num
  constructor
  · convert! ((dc.const_sub 1).add db).sqrt a.ne' using 1
    simp only [Pi.add_apply]; rw [show √(1-ixC 0+ixBend 0) = 1/2 from ix_start.2.2.1]; norm_num
  · convert! (db.const_mul 2).sqrt d.ne' using 1
    rw [show √(2*ixBend 0) = 1/8 from ix_start.2.2.2]; norm_num
open MeasureTheory
noncomputable def ixN (a r q y t : ℝ) :=
  ((1+q*cos y)*cos t + r*sin y*sin t)^2 + (q*sin y*cos t+(a-r*cos y)*sin t)^2
noncomputable def ixR (a r q y t : ℝ) :=
  (1/√(ixN a r q y t) + 1/√(ixN a r q (-y) t))/2
lemma ix_det {a r q : ℝ} (hr : 0 < r) (ha : 2*r < a) (hq : |q| < 1/4) (y : ℝ) :
    0 < a-r*cos y+q*(a*cos y-r) := by
  have hp : 0 < a := by linarith
  have h := abs_lt.mp hq
  have h1 := mul_pos (show 0 < 1+q by linarith) (show 0 < a-r by linarith)
  have h2 := mul_pos (show 0 < 1-q by linarith) (show 0 < a+r by linarith)
  nlinarith [mul_nonneg h1.le (show 0 ≤ 1+cos y by linarith [neg_one_le_cos y]),
    mul_nonneg h2.le (sub_nonneg.mpr (cos_le_one y))]
lemma ix_N_pos {a r q : ℝ} (hr : 0 < r) (ha : 2*r < a) (hq : |q| < 1/4)
    (y t : ℝ) : 0 < ixN a r q y t := by
  have h : 0 < (1+q*cos y)*(a-r*cos y)-r*sin y*(q*sin y) := by
    apply lt_of_lt_of_eq (ix_det hr ha hq y)
    linear_combination q*r*sin_sq_add_cos_sq y
  unfold ixN
  by_contra! hn
  have u := sq_eq_zero_iff.mp (le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hn) (sq_nonneg _))
  have v := sq_eq_zero_iff.mp (le_antisymm (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hn) (sq_nonneg _))
  have hs := (mul_eq_zero.mp (show ((1+q*cos y)*(a-r*cos y)-r*sin y*(q*sin y))*sin t = 0 by
    linear_combination (1+q*cos y)*v - q*sin y*u)).resolve_left h.ne'
  have hc := (mul_eq_zero.mp (show ((1+q*cos y)*(a-r*cos y)-r*sin y*(q*sin y))*cos t = 0 by
    linear_combination (a-r*cos y)*u - r*sin y*v)).resolve_left h.ne'
  have hh := sin_sq_add_cos_sq t; simp [hs,hc] at hh
lemma ix_Z_pos {a r q : ℝ} (hr : 0 < r) (ha : 2*r < a) (hq : |q| < 1/4)
    (x y : ℝ) : 0 < ixZ a r q x y := by
  have h := ix_det hr ha hq y
  have hq' : 0 ≤ (1-a)^2+(r+q)^2+2*(r+q)*(1-a)*cos y := by
    rw [show (1-a)^2+(r+q)^2+2*(r+q)*(1-a)*cos y =
        (1-a+(r+q)*cos y)^2+((r+q)*sin y)^2 by
      linear_combination -(r+q)^2 * sin_sq_add_cos_sq y]
    positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) h)
    (mul_nonneg hq' (div_nonneg (sub_nonneg.mpr (cos_le_one x)) (by norm_num)))
lemma ix_phase (f : ℝ → ℝ) (cf : Continuous f) (per : Function.Periodic f (2*π))
    (ev : ∀ t, f (-t) = f t) (d n : ℝ) (hn : n = 1 ∨ n = 2) :
    (∫ t in (0:ℝ)..π, (f (n*t-d)+f (-(n*t)-d))/2) = ∫ t in (0:ℝ)..π, f t := by
  let g (t : ℝ) := f (t-d)
  have cg : Continuous g := by unfold g; fun_prop
  have pg : Function.Periodic g (2*π) := fun t => by
    unfold g; rw [show t+2*π-d = t-d+2*π by ring, per]
  have I : (∫ t in (0:ℝ)..(2*π), g t) = ∫ t in (0:ℝ)..(2*π), f t := by
    unfold g
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_eq_add_neg, add_comm (2*π)]
    simpa using per.intervalIntegral_add_eq (-d) 0
  have half (u : ℝ → ℝ) (cu : Continuous u) (pu : Function.Periodic u (2*π)) :
      (∫ t in (0:ℝ)..π, u t + u (-t)) = ∫ t in (0:ℝ)..(2*π), u t := by
    rw [intervalIntegral.integral_add (cu.intervalIntegrable _ _)
      ((show Continuous (fun t => u (-t)) by fun_prop).intervalIntegrable _ _)]
    have b := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π) u (2*π)
    rw [sub_zero,show 2*π-π = π by ring] at b
    simp_rw [show ∀ t, u (2*π-t) = u (-t) by intro t; rw [show 2*π-t = -t+2*π by ring,pu]] at b
    rw [b,intervalIntegral.integral_add_adjacent_intervals
      (cu.intervalIntegrable _ _) (cu.intervalIntegrable _ _)]
  have h := half f cf per
  simp_rw [ev,← two_mul,intervalIntegral.integral_const_mul] at h
  change (∫ t in (0:ℝ)..π, (g (n*t)+g (-(n*t)))/2) = _
  rw [intervalIntegral.integral_div]
  rcases hn with rfl|rfl
  · simp_rw [one_mul]
    rw [half g cg pg,I,← h]; ring
  · let u (t : ℝ) := g t + g (-t)
    change (∫ t in (0:ℝ)..π, u (2*t))/2 = _
    rw [intervalIntegral.integral_comp_mul_left u (by norm_num : (2:ℝ) ≠ 0),mul_zero,smul_eq_mul]
    have b := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2*π) g (2*π)
    rw [sub_zero,sub_self] at b
    simp_rw [show ∀ t, g (2*π-t) = g (-t) by intro t; rw [show 2*π-t = -t+2*π by ring,pg]] at b
    unfold u
    rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _)
      ((show Continuous (fun t => g (-t)) by fun_prop).intervalIntegrable _ _),b,I,← h]; ring
set_option maxHeartbeats 900000 in
lemma ix_change_angle {a b : ℝ} (hb : 0 ≤ b) (ha : b < a) :
    (∫ t in (0:ℝ)..π, 1/√(a^2+b^2+2*a*b*cos t)) =
    ∫ t in (0:ℝ)..π, 1/√(a^2-b^2*sin t^2) := by
  let A (t : ℝ) := a+b*cos t
  let B (t : ℝ) := b*sin t
  let D (t : ℝ) := a^2+b^2+2*a*b*cos t
  let θ (t : ℝ) := t-arctan (B t/A t)
  have hA (t) : 0 < A t := by unfold A; nlinarith [neg_one_le_cos t]
  have hD (t) : A t^2+B t^2 = D t := by
    unfold A B D; linear_combination b^2*sin_sq_add_cos_sq t
  have hp (t) : 0 < D t := by rw [← hD]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA t)) (sq_nonneg _)
  have hd (t) : 1+(B t/A t)^2 = D t/A t^2 := by
    field_simp [(hA t).ne']; linear_combination hD t
  let u (t : ℝ) := 1/√(a^2-b^2*sin t^2)
  have cu : Continuous u := continuous_const.div (by fun_prop) fun t =>
    (sqrt_pos.mpr (by nlinarith [mul_le_of_le_one_right (sq_nonneg b) (sin_sq_le_one t)] :
      0 < a^2-b^2*sin t^2)).ne'
  have cf : Continuous (fun t => 1/√(D t)) :=
    continuous_const.div (by unfold D; fun_prop) fun t => (sqrt_pos.mpr (hp t)).ne'
  have e (t) : HasDerivAt θ (a*A t/D t) t := by
    have dA : HasDerivAt A (b * -sin t) t := ((hasDerivAt_cos t).const_mul b).const_add a
    have dB : HasDerivAt B (b*cos t) t := (hasDerivAt_sin t).const_mul b
    convert! (hasDerivAt_id' t).sub (dB.div dA (hA t).ne').arctan using 1
    simp only [Pi.div_apply,hd]
    field_simp [(hA t).ne',(hp t).ne']
    unfold A B D; linear_combination b^2*sin_sq_add_cos_sq t
  have s (t) : sin (θ t) = a*sin t/√(D t) := by
    unfold θ
    rw [sin_sub,cos_arctan,sin_arctan,hd,Real.sqrt_div (hp t).le,Real.sqrt_sq (hA t).le]
    field_simp [(hA t).ne',(sqrt_pos.mpr (hp t)).ne']
    unfold A B; ring
  have q (t) : u (θ t) * (a*A t/D t) = 1/√(D t) := by
    have h := sqrt_pos.mpr (hp t)
    have z : √(a^2-b^2*sin (θ t)^2) = a*A t/√(D t) := by
      apply (sqrt_eq_iff_mul_self_eq_of_pos (div_pos (mul_pos (hb.trans_lt ha) (hA t)) h)).mpr
      rw [s,div_pow,div_mul_div_comm,sq_sqrt (hp t).le,Real.mul_self_sqrt (hp t).le]
      field_simp [(hp t).ne']
      unfold D A; linear_combination a^2*b^2*sin_sq_add_cos_sq t
    unfold u; rw [z]
    field_simp [(hA t).ne',(hp t).ne', (hb.trans_lt ha).ne']
    nlinarith [sq_sqrt (hp t).le]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t => 1/√(D t))
    (f := fun t => ∫ y in (0:ℝ)..θ t, u y)
    (fun t _ => by
      rw [← q]
      exact (intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable 0 (θ t))
        cu.aestronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt).comp t (e t))
    (cf.intervalIntegrable 0 π)
  rw [show θ 0 = 0 by simp [θ,B], show θ π = π by simp [θ,B],
    intervalIntegral.integral_same,sub_zero] at eq
  exact eq
theorem ix_landen {V U B C n : ℝ} (hu : 0 ≤ U) (hv : U < V)
    (h : B ^ 2 + C ^ 2 = 4 * V * U) (hn : n = 1 ∨ n = 2) :
    (∫ t in (0 : ℝ)..π, ixOsc V U B C (n * t)) =
      ∫ x in (0 : ℝ)..π, 1 / Real.sqrt (V - U * ((1 + Real.cos x) / 2)) := by
  let z : ℂ := ⟨B,C⟩
  have hv' := hu.trans_lt hv
  have norm : ‖z‖ = 2*√V*√U := by
    have he : ‖z‖^2 = 4*V*U := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change B*B+C*C = _
      nlinarith
    have sq : (2*√V*√U)^2 = 4*V*U := by
      rw [mul_pow,mul_pow,sq_sqrt hu,sq_sqrt hv'.le]; ring
    nlinarith [norm_nonneg z, show 0 ≤ 2*√V*√U by positivity]
  let f (t : ℝ) := 1/√(V+U+‖z‖*cos t)
  have cf : Continuous f := by
    refine continuous_const.div (by fun_prop) fun t => (sqrt_pos.mpr ?_).ne'
    rw [norm]
    have e := Real.sqrt_lt_sqrt hu hv
    nlinarith [sq_sqrt hu,sq_sqrt hv'.le,mul_le_mul_of_nonneg_left (neg_one_le_cos t)
      (show 0 ≤ 2*√V*√U by positivity),sq_pos_of_pos (sub_pos.mpr e)]
  have step := ix_phase f cf (fun t => by simp [f,cos_add_two_pi]) (fun t => by simp [f]) z.arg n hn
  have h1 (t) : f (t-z.arg) = 1/√(V+U+B*cos t+C*sin t) := by
    unfold f
    rw [cos_sub,mul_add,mul_left_comm ‖z‖,Complex.norm_mul_cos_arg,
      mul_left_comm ‖z‖,Complex.norm_mul_sin_arg]
    change 1/√(V+U+(cos t*B+sin t*C)) = _
    ring_nf
  simp only [h1,sin_neg,cos_neg,mul_neg,← sub_eq_add_neg] at step
  refine step.trans ?_
  have ch := ix_change_angle (sqrt_nonneg _) (Real.sqrt_lt_sqrt hu hv)
  rw [sq_sqrt hu,sq_sqrt hv'.le] at ch
  unfold f; rw [norm,ch,ix_half_turn (fun x => 1/√(V-U*((1+cos x)/2)))]
  have e (x) : (1+cos (π-2*x))/2 = sin x^2 := by
    rw [cos_pi_sub,cos_two_mul]; nlinarith [sin_sq_add_cos_sq x]
  simp_rw [e]
  let g (t : ℝ) := 1/√(V-U*sin t^2)
  have cg : Continuous g := continuous_const.div (by fun_prop)
    fun t => (sqrt_pos.mpr (by nlinarith [mul_le_of_le_one_right hu (sin_sq_le_one t)] :
      0 < V-U*sin t^2)).ne'
  have r := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) g π
  rw [sub_zero,show π-π/2 = π/2 by ring] at r
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cg.intervalIntegrable 0 (π/2)) (cg.intervalIntegrable (π/2) π),← r,two_mul]
  simp only [g,sin_pi_sub]
set_option maxHeartbeats 1200000 in
lemma ix_matrix (a b c d : ℝ) (hd : 0 < a*d-b*c) :
    (∫ t in (0:ℝ)..π, (1/√((a*cos t+b*sin t)^2+(c*cos t+d*sin t)^2)+
      1/√((a*cos t+ -b*sin t)^2+(-c*cos t+d*sin t)^2))/2) =
    ∫ x in (0:ℝ)..π, 1/√(a*d-b*c+((a-d)^2+(b+c)^2)/4*((1-cos x)/2)) := by
  let U := ((a-d)^2+(b+c)^2)/4
  let V := a*d-b*c+U
  let B := (a^2+c^2-b^2-d^2)/2
  let C := a*b+c*d
  have e := ix_landen (U:=U) (V:=V) (B:=B) (C:=C) (by unfold U; positivity)
    (by unfold V; linarith) (by unfold V U B C; ring) (Or.inr rfl)
  have eq (t : ℝ) : V+U+B*cos (2*t) =
      (a^2+c^2)*cos t^2+(b^2+d^2)*sin t^2 := by
    rw [cos_two_mul]; unfold V U B
    linear_combination -(b^2+d^2)*sin_sq_add_cos_sq t
  have eq' (x : ℝ) : V-U*((1+cos x)/2) = a*d-b*c+U*((1-cos x)/2) := by unfold V; ring
  unfold ixOsc at e
  simp_rw [eq,eq',sin_two_mul] at e
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr
  intro t _
  unfold C; ring_nf
set_option maxHeartbeats 900000 in
lemma ix_ellipse {a r q : ℝ} (hr : 0 < r) (ha : 2*r < a) (hq : |q| < 1/4) (y : ℝ) :
    (∫ x in (0:ℝ)..π, 1/√(ixZ a r q x y)) = (∫ t in (0:ℝ)..π, ixR a r q y t)/2 := by
  have d : (1+q*cos y)*(a-r*cos y)-r*sin y*(q*sin y) = a-r*cos y+q*(a*cos y-r) := by
    linear_combination -q*r*sin_sq_add_cos_sq y
  have m := ix_matrix (1+q*cos y) (r*sin y) (q*sin y) (a-r*cos y)
    (by rw [d]; exact ix_det hr ha hq y)
  rw [d] at m
  have z (x : ℝ) : a-r*cos y+q*(a*cos y-r) +
      ((1+q*cos y-(a-r*cos y))^2+(r*sin y+q*sin y)^2)/4*((1-cos x)/2) =
      ixZ a r q x y/4 := by
    unfold ixZ
    linear_combination (r+q)^2*(1-cos x)/8*sin_sq_add_cos_sq y
  simp_rw [z] at m
  unfold ixR ixN
  simp only [cos_neg,sin_neg,mul_neg,neg_mul] at m ⊢
  rw [m,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [Real.sqrt_div (ix_Z_pos hr ha hq x y).le,
    show √4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
  field_simp [(Real.sqrt_pos.mpr (ix_Z_pos hr ha hq x y)).ne']
set_option maxHeartbeats 1200000 in
lemma ix_circle {a r q : ℝ} (hr : 0 < r) (ha : 2*r < a) (hq : |q| < 1/4) (t : ℝ) :
    (∫ y in (0:ℝ)..π, ixR a r q y t) = ∫ y in (0:ℝ)..π, 1/√(ixDisc a r q t y) := by
  let V := cos t^2+a^2*sin t^2
  let U := q^2*cos t^2+r^2*sin t^2
  let B := 2*(q*cos t^2-a*r*sin t^2)
  let C := 2*(r+a*q)*cos t*sin t
  have h : U < V := by
    have hq' : 0 < 1-q^2 := by nlinarith [abs_lt.mp hq |>.1,abs_lt.mp hq |>.2]
    have ha' : 0 < a^2-r^2 := by nlinarith
    unfold V U
    by_cases h : sin t = 0
    · have hc : cos t^2 = 1 := by simpa [h] using sin_sq_add_cos_sq t
      simp only [h,hc]; linarith
    nlinarith [mul_pos ha' (sq_pos_of_ne_zero h),mul_nonneg hq'.le (sq_nonneg (cos t))]
  have e := ix_landen (B:=B) (C:=C) (by unfold U; positivity) h
    (by unfold V U B C; ring) (Or.inl rfl)
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr
  intro y _
  have f (x : ℝ) : ixN a r q x t = V+U+B*cos x+C*sin x := by
    unfold ixN V U B C
    linear_combination (q^2*cos t^2+r^2*sin t^2)*sin_sq_add_cos_sq x
  simp only [ixR,f,cos_neg,sin_neg,mul_neg,← sub_eq_add_neg,ixOsc,one_mul]
lemma ix_swap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π, f x y) = ∫ y in (0:ℝ)..π, ∫ x in (0:ℝ)..π, f x y :=
  intervalIntegral_intervalIntegral_swap
    ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
set_option maxHeartbeats 1200000 in
theorem ix_rotate {a r q : ℝ} (hr : 0 < r) (ha : 2 * r < a) (hq : |q| < 1 / 4) :
    ixPencil a r q = (∫ t in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, 1 / Real.sqrt (ixDisc a r q t y)) / 2 := by
  have cr : Continuous (Function.uncurry (ixR a r q)) := by
    have h : Continuous (fun p : ℝ × ℝ => 1/√(ixN a r q p.1 p.2)) :=
      continuous_const.div (by unfold ixN; fun_prop) (fun p => (sqrt_pos.mpr (ix_N_pos hr ha hq _ _)).ne')
    have k : Continuous (fun p : ℝ × ℝ => 1/√(ixN a r q (-p.1) p.2)) :=
      continuous_const.div (by unfold ixN; fun_prop) (fun p => (sqrt_pos.mpr (ix_N_pos hr ha hq (-p.1) p.2)).ne')
    exact (h.add k).div_const 2
  have cz : Continuous (Function.uncurry (fun x y => 1/√(ixZ a r q x y))) := by
    change Continuous (fun p : ℝ × ℝ => 1/√(ixZ a r q p.1 p.2))
    exact continuous_const.div (by unfold ixZ; fun_prop)
      (fun p => (sqrt_pos.mpr (ix_Z_pos hr ha hq _ _)).ne')
  unfold ixPencil
  rw [ix_swap _ cz]
  simp_rw [ix_ellipse hr ha hq, intervalIntegral.integral_div, ix_swap _ cr, ix_circle hr ha hq]

set_option maxHeartbeats 1000000 in
theorem ix_product {a r m s : ℝ} (hr : 0 < r) (ha : 2 * r < a) (hm : 0 < m)
    (hs : 0 < s) (h : m + s < 1) (hA : m + s - 2 * m * s = 1 - a ^ 2 + r ^ 2 / 2)
    (hB : 2 * Real.sqrt (m * (1 - m) * s * (1 - s)) = r ^ 2 / 2) :
    ixPencil a r 0 = 2 * ixK m * ixK s := by
  let T (y : ℝ) := 1-a^2+r^2/2+r^2/2*cos y
  have ht (y : ℝ) : T y < 1 := by
    unfold T; nlinarith [mul_le_of_le_one_right (sq_nonneg r) (cos_le_one y)]
  let L (y t : ℝ) := 1/√(1-T y*sin t^2)
  have cf : Continuous (Function.uncurry L) := by
    unfold Function.uncurry L
    refine continuous_const.div (by unfold T; fun_prop) ?_
    intro p
    exact (one_div_pos.mp (ixK_integrand_pos (ht p.1) p.2)).ne'
  have e (y : ℝ) : (∫ t in (0:ℝ)..π, L y t) = 2 * ixK (T y) := by
    have c : Continuous (L y) := ixK_integrand_continuous (ht y)
    have z := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) (L y) π
    rw [sub_zero, show π-π/2 = π/2 by ring] at z
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 (π/2)) (c.intervalIntegrable (π/2) π), ← z, two_mul]
    simp only [L,sin_pi_sub,ixK]
  rw [ix_rotate hr ha (by norm_num), ← ix_addition hm hs h]
  have he (t y : ℝ) : ixDisc a r 0 t y = 1-T y*sin t^2 := by
    unfold ixDisc T
    linear_combination sin_sq_add_cos_sq t
  simp_rw [he]
  change (∫ t in (0:ℝ)..π, ∫ y in (0:ℝ)..π, L y t)/2 = _
  rw [← ix_swap _ cf]
  simp_rw [e, intervalIntegral.integral_const_mul]
  unfold ixMean; rw [hA,hB]; unfold T; ring
lemma ix_interior : 0 < ixS ∧ ixM+ixS < 1 := by
  rw [ixM_explicit]; unfold ixS
  have h : √5 < 7 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 7)).mpr (by norm_num)
  constructor
  · have : 0 < 7-√5 := by linarith
    positivity
  · nlinarith [show 0 < √3*√5 by positivity]
lemma ix_along :
    (fun t => ixPencil (ixAxis t) (ixRadius t) 0) =ᶠ[𝓝 (0:ℝ)]
      (fun t => 2*ixK (ixL t)*ixK (ixH t)) := by
  have a := ix_curve_diff.1.continuousAt
  have r := ix_curve_diff.2.continuousAt
  have l : ContinuousAt ixL 0 := by unfold ixL ixLine; fun_prop
  have s : ContinuousAt ixH 0 := by unfold ixH ixLine; fun_prop
  have c : ContinuousAt ixC 0 := by unfold ixC; fun_prop
  have b : ContinuousAt ixBend 0 := by unfold ixBend; fun_prop
  have el : ixL 0 = ixM := by simp [ixL,ixLine]
  have es : ixH 0 = ixS := by simp [ixH,ixLine]
  filter_upwards [r.eventually (Ioi_mem_nhds (show 0 < ixRadius 0 by rw [ix_start.2.2.2];norm_num)),
    (a.sub (r.const_mul 2)).eventually (Ioi_mem_nhds (show 0 < ixAxis 0-2*ixRadius 0 by
      rw [ix_start.2.2.1,ix_start.2.2.2]; norm_num)),
    l.eventually (Ioi_mem_nhds (show 0 < ixL 0 by rw [el];exact ix_modulus.1)),
    s.eventually (Ioi_mem_nhds (show 0 < ixH 0 by rw [es];exact ix_interior.1)),
    (l.add s).eventually (Iio_mem_nhds (show ixL 0+ixH 0 < 1 by rw [el,es];exact ix_interior.2)),
    ((continuousAt_const.sub c).add b).eventually (Ioi_mem_nhds (show 0 < 1-ixC 0+ixBend 0 by
      rw [ix_start.1,ix_start.2.1]; norm_num))] with t hr ha hl hs hm hp
  change 0 < 1-ixC t+ixBend t at hp
  have hb : 0 ≤ 2*ixBend t := by unfold ixBend; positivity
  refine ix_product hr (sub_pos.mp ha) hl hs hm ?_ ?_
  · change ixC t = _
    unfold ixAxis ixRadius; rw [sq_sqrt (le_of_lt hp),sq_sqrt hb]; ring
  · change ixBend t = _
    unfold ixRadius; rw [sq_sqrt hb]; ring
lemma ix_at_zero : ixPencil (1/2) (1/8) 0 = 2*ixK ixM*ixK ixS := by
  simpa [ix_start.2.2.1,ix_start.2.2.2,ixL,ixH,ixLine] using ix_along.eq_of_nhds
lemma ix_slope_eq :
    HasDerivAt (fun t => ixPencil (ixAxis t) (ixRadius t) 0) ixSlope 0 := by
  have h := ((ix_line_diff ix_modulus.1 ix_modulus.2 ixU₁).const_mul 2).mul
    (ix_line_diff ix_interior.1 ixS_lt ixU₂)
  apply HasDerivAt.congr_of_eventuallyEq _ ix_along
  simp only [ixLine,zero_mul,add_zero] at h; exact h
abbrev ixPoint := ℝ × ℝ × ℝ × ℝ
noncomputable def ixWeighted (p : ixPoint) := p.1 * ixPencil p.2.1 p.2.2.1 p.2.2.2
noncomputable def ixSpeed (a r u v w x y : ℝ) :=
  2*(u-v*cos y+w*(a*cos y-r)) +
    ((a-1)*u+r*(v+w)+((1-a)*(v+w)-r*u)*cos y)*((1-cos x)/2)
local notation "Ω" => Set.Ioc (0 : ℝ) π
lemma ix_square_integral (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ z in Ω ×ˢ Ω, f z) = ∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π, f (x,y) := by
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  rw [Measure.volume_eq_prod, setIntegral_prod]
  rw [← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
noncomputable def ixIntegrand (p : ixPoint) (z : ℝ × ℝ) :=
  p.1 / √(ixZ p.2.1 p.2.2.1 p.2.2.2 z.1 z.2)
lemma ix_local {p : ixPoint} (hr : 0 < p.2.2.1) (ha : 2*p.2.2.1 < p.2.1)
    (hq : |p.2.2.2| < 1/4) (z : ℝ × ℝ) :
    ContDiffAt ℝ 1 ixIntegrand.uncurry (p,z) := by
  have h := ix_Z_pos hr ha hq z.1 z.2
  unfold Function.uncurry ixIntegrand
  exact ContDiffAt.div (by fun_prop) (ContDiffAt.sqrt (by unfold ixZ; fun_prop) h.ne')
    (sqrt_pos.mpr h).ne'
set_option maxHeartbeats 900000 in
lemma ix_direction (k a r : ℝ) (hr : 0 < r) (ha : 2*r < a) (l u v w x y : ℝ) :
    fderiv ℝ (fun p => ixIntegrand p (x,y)) (k,a,r,0) (l,u,v,w) =
    (l * ixZ a r 0 x y - k * ixSpeed a r u v w x y) / (√(ixZ a r 0 x y))^3 := by
  let f (p : ixPoint) := ixIntegrand p (x,y)
  have df : DifferentiableAt ℝ f (k,a,r,0) :=
    ((ix_local (p := (k,a,r,0)) hr ha (by norm_num) (x,y)).differentiableAt
      (by norm_num)).comp _ (f := fun p => (p,(x,y))) (by fun_prop)
  let g (t : ℝ) : ixPoint := (k+t*l,a+t*u,r+t*v,t*w)
  have line (c b : ℝ) : HasDerivAt (fun t => c+t*b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add c
  have dw : HasDerivAt (fun t => t*w) w 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const w
  have dg : HasDerivAt g (l,u,v,w) 0 :=
    (line k l).prodMk ((line a u).prodMk ((line r v).prodMk dw))
  have e : g 0 = (k,a,r,0) := by simp [g]
  have d : HasDerivAt (fun t => f (g t)) (fderiv ℝ f (k,a,r,0) (l,u,v,w)) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f (k,a,r,0)) (g 0) := by rw [e]; exact df.hasFDerivAt
    exact h.comp_hasDerivAt 0 dg
  apply d.unique
  have dz : HasDerivAt (fun t => ixZ (a+t*u) (r+t*v) (t*w) x y)
      (2 * ixSpeed a r u v w x y) 0 := by
    have da := line a u
    have dr := line r v
    have db := da.const_sub 1
    have dc := dr.add dw
    convert! (((da.sub (dr.mul_const (cos y))).add
      (dw.mul ((da.mul_const (cos y)).sub dr))).const_mul 4).add
      ((((db.pow 2).add (dc.pow 2)).add
      (((dc.const_mul 2).mul db).mul_const (cos y))).mul_const ((1-cos x)/2)) using 1
    simp only [ixSpeed,Pi.add_apply,Pi.sub_apply]
    ring
  have h := ix_Z_pos hr ha (by norm_num : |(0:ℝ)| < 1/4) x y
  have d0 : ixZ (a+0*u) (r+0*v) (0*w) x y = ixZ a r 0 x y := by simp
  have h0 : 0 < ixZ (a+0*u) (r+0*v) (0*w) x y := by rwa [d0]
  convert! (line k l).div (dz.sqrt h0.ne') (sqrt_pos.mpr h0).ne' using 1
  rw [d0,zero_mul,add_zero]
  field_simp [(sqrt_pos.mpr h).ne']
  nlinarith [congrArg (fun t => l*t) (sq_sqrt h.le)]
lemma ix_differential (k a r : ℝ) (hr : 0 < r) (ha : 2*r < a) :
    ∃ D : ixPoint →L[ℝ] ℝ, HasFDerivAt ixWeighted D (k,a,r,0) ∧
      ∀ l u v w : ℝ, D (l,u,v,w) = ∫ x in (0:ℝ)..π, ∫ y in (0:ℝ)..π,
        (l * ixZ a r 0 x y - k * ixSpeed a r u v w x y) / (√(ixZ a r 0 x y))^3 := by
  have hf : ∀ᶠ p : ixPoint in 𝓝 (k,a,r,0), ∀ z, ContDiffAt ℝ 1 ixIntegrand.uncurry (p,z) := by
    have h : ∀ᶠ p : ixPoint in 𝓝 (k,a,r,0), 0 < p.2.2.1 ∧ 2*p.2.2.1 < p.2.1 ∧ |p.2.2.2| < 1/4 := by
      have op : IsOpen {p : ixPoint | 0 < p.2.2.1 ∧ 2*p.2.2.1 < p.2.1 ∧ |p.2.2.2| < 1/4} := by
        simp only [Set.ofPred_and]
        exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
          ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
      exact op.mem_nhds (x := (k,a,r,0)) ⟨hr,ha,by norm_num⟩
    exact h.mono fun p hp => ix_local hp.1 hp.2.1 hp.2.2
  obtain ⟨D,d,e⟩ := ix_compact_diff (s := Ω ×ˢ Ω) (isCompact_Icc.prod isCompact_Icc)
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) ixIntegrand hf
  refine ⟨D,d.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hf] with p hp
    have c : Continuous (ixIntegrand p) := continuous_iff_continuousAt.mpr fun z =>
      (hp z).continuousAt.comp (f := fun a => (p,a)) (by fun_prop)
    rw [ix_square_integral _ c]
    simp only [ixWeighted,ixPencil,ixIntegrand,← intervalIntegral.integral_const_mul,
      ← mul_div_assoc,mul_one]
  · intro l u v w
    rw [e]
    have h (z : ℝ × ℝ) := ix_direction k a r hr ha l u v w z.1 z.2
    simp_rw [h]
    apply ix_square_integral
    exact Continuous.div (by unfold ixZ ixSpeed; fun_prop) (by unfold ixZ; fun_prop)
      (fun z => pow_ne_zero _ (sqrt_pos.mpr (ix_Z_pos hr ha (by norm_num) z.1 z.2)).ne')
lemma ix_even_deriv {D : ixPoint →L[ℝ] ℝ} {k : ℝ}
    (hd : HasFDerivAt ixWeighted D (k,1/2,1/8,0)) : D (0,0,0,20) = 0 := by
  have d (v : ℝ) : HasDerivAt (fun t => k * ixPencil (1/2) (1/8) (v*t)) (D (0,0,0,v)) 0 := by
    have g : HasDerivAt (fun t : ℝ => (k,(1/2:ℝ),(1/8:ℝ),v*t)) (0,0,0,v) 0 := by
      have h : HasDerivAt (fun t : ℝ => v*t) v 0 := by
        convert! (hasDerivAt_id' (0:ℝ)).const_mul v using 1; ring
      exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h))
    have h : HasFDerivAt ixWeighted D (k,1/2,1/8,v*0) := by simpa using hd
    exact h.comp_hasDerivAt 0 g
  have he : (fun t : ℝ => k * ixPencil (1/2) (1/8) (20*t)) =ᶠ[𝓝 0]
      (fun t => k * ixPencil (1/2) (1/8) (-20*t)) := by
    filter_upwards [(show ContinuousAt (fun t : ℝ => |20*t|) 0 by fun_prop).eventually
      (Iio_mem_nhds (show |(20:ℝ)*0| < 1/4 by norm_num))] with t ht
    have hn : |-20*t| < 1/4 := by rw [neg_mul,abs_neg]; exact ht
    rw [ix_rotate (by norm_num) (by norm_num) ht, ix_rotate (by norm_num) (by norm_num) hn]
    simp only [ixDisc,neg_mul,neg_sq]
  have z := (d 20).unique ((d (-20)).congr_of_eventuallyEq he)
  rw [show ((0,0,0,-20) : ixPoint) = -(0,0,0,20) by ext <;> simp, map_neg] at z
  linarith
lemma ix_numerator (x y : ℝ) : ixKernel (ixArg x y) =
    (2989/4 * ixZ (1/2) (1/8) 0 x y - (-1029/64) * ixSpeed (1/2) (1/8) 120 (-50) 20 x y) /
      (√(ixZ (1/2) (1/8) 0 x y))^3 := by
  have e : 1-ixArg x y = (4/7)^2*ixZ (1/2) (1/8) 0 x y := by unfold ixArg ixZ; ring
  unfold ixKernel
  rw [e,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (4/7)^2),Real.sqrt_sq (by norm_num),mul_pow,div_mul_eq_div_div]
  congr 1
  unfold ixArg ixZ ixSpeed; ring
theorem ix_response : ixPeriod ixKernel = 5390 * ixMixed := by
  obtain ⟨D,hd,ev⟩ := ix_differential (-1029/64) (1/2) (1/8) (by norm_num) (by norm_num)
  let k (t : ℝ) := -1029/64+2989/4*t
  have dk : HasDerivAt k (2989/4) 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).const_mul (2989/4)).const_add (-1029/64) using 1; ring
  have g : HasDerivAt (fun t => (k t,ixAxis t,ixRadius t,(0:ℝ))) (2989/4,120,-50,0) 0 :=
    dk.prodMk (ix_curve_diff.1.prodMk (ix_curve_diff.2.prodMk (hasDerivAt_const _ _)))
  have h : HasFDerivAt ixWeighted D (k 0, ixAxis 0, ixRadius 0, 0) := by
    simp only [k,mul_zero,add_zero,ix_start.2.2.1,ix_start.2.2.2]; exact hd
  change HasFDerivAt ixWeighted D ((fun t => (k t,ixAxis t,ixRadius t,(0:ℝ))) 0) at h
  have hdg : HasDerivAt (fun t => k t * ixPencil (ixAxis t) (ixRadius t) 0) (D (2989/4,120,-50,0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (k t,ixAxis t,ixRadius t,(0:ℝ))) 0 h g
  have z := hdg.unique (dk.mul ix_slope_eq)
  simp only [k,mul_zero,add_zero,ix_start.2.2.1,ix_start.2.2.2,ix_at_zero] at z
  unfold ixPeriod
  simp_rw [ix_numerator]
  rw [← ev,show ((2989/4,120,-50,20) : ixPoint) = (2989/4,120,-50,0)+(0,0,0,20) by ext <;> simp,
    map_add,ix_even_deriv hd,add_zero,z]
  linear_combination ix_cm_value
end Bailey
section Quarter
open Real MeasureTheory
local notation "μ" => (volume.restrict (Set.Ioc (0 : ℝ) (π / 2)))
lemma ixA_pos {m : ℝ} (hm : 0 < m) (ht : m < 1) (x : ℝ) : 0 < ixA m x := by
  apply Real.sqrt_pos.mpr
  have h : sin x ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x]
  exact sub_pos.mpr ((mul_le_of_le_one_right hm.le h).trans_lt ht)
lemma ix_sine {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (π / 2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (by linarith [pi_pos]))
-- The two angles at (m,x,y) and (1-m,y,x) sum to a right angle.
noncomputable def ixAngle (m x y : ℝ) :=
  arctan (sin x * ixA (1-m) y / (sin y * ixA m x))
noncomputable def ixFlux (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := p.1
  let y := p.2
  cos x ^ 2 * sin y ^ 2 * ixA (1-m) y /
    (ixA m x * (sin x ^ 2 * ixA (1-m) y ^ 2 + sin y ^ 2 * ixA m x ^ 2)) -
    sin x * sin y * ixAngle m x y
lemma ix_flux_pair {m x y : ℝ} (hm : 0 < m) (ht : m < 1)
    (hx : 0 < sin x) (hy : 0 < sin y) :
    ixFlux m (x,y) + ixFlux (1-m) (y,x) =
    1 / ixA m x * ixA (1-m) y + ixA m x * (1 / ixA (1-m) y) -
    1 / ixA m x * (1 / ixA (1-m) y) - π / 2 * (sin x * sin y) := by
  have ha := ixA_pos hm ht x
  have hb := ixA_pos (sub_pos.mpr ht) (by linarith) y
  have hθ : ixAngle (1-m) y x = π / 2 - ixAngle m x y := by
    unfold ixAngle
    rw [sub_sub_cancel, ← arctan_inv_of_pos (by positivity :
      0 < sin x * ixA (1-m) y / (sin y * ixA m x)), inv_div]
  have ha2 : ixA m x ^ 2 = 1 - m * sin x ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp ha).le
  have hb2 : ixA (1-m) y ^ 2 = 1 - (1-m) * sin y ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hb).le
  have hd : 0 < sin x ^ 2 * ixA (1-m) y ^ 2 + sin y ^ 2 * ixA m x ^ 2 := by positivity
  unfold ixFlux
  dsimp only
  rw [hθ, sub_sub_cancel, add_comm (sin y ^ 2 * ixA m x ^ 2)]
  field_simp
  rw [show cos x ^ 2 = 1 - sin x ^ 2 by linarith [sin_sq_add_cos_sq x],
      show cos y ^ 2 = 1 - sin y ^ 2 by linarith [sin_sq_add_cos_sq y]]
  ring_nf
  simp only [show ixA m x ^ 4 = (1 - m * sin x ^ 2)^2 by rw [← ha2]; ring,
    show ixA (1-m) y ^ 4 = (1 - (1-m) * sin y ^ 2)^2 by rw [← hb2]; ring, ha2, hb2]
  ring
lemma ix_flux_integrable {m : ℝ} (hm : 0 < m) (ht : m < 1) :
    Integrable (ixFlux m) ((μ).prod μ) := by
  have ha := ixA_pos hm ht
  have hb := ixA_pos (sub_pos.mpr ht) (by linarith)
  have hi (r : ℝ) (h : ∀ x, 0 < ixA r x) :
      Integrable (fun x => 1 / ixA r x) μ := by
    have hc : Continuous (fun x => 1 / ixA r x) :=
      continuous_const.div (by unfold ixA; fun_prop) (fun t => (h t).ne')
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by positivity : (0 : ℝ) ≤ π / 2)).mp (hc.intervalIntegrable _ _)
  refine (((hi _ ha).mul_prod (hi _ hb)).add (integrable_const (π / 2))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold ixFlux ixAngle ixA
    fun_prop
  refine Filter.Eventually.of_forall fun ⟨x,y⟩ => ?_
  have hax := ha x
  have hby := hb y
  have hcos : cos x ^ 2 ≤ ixA m x ^ 2 := by
    rw [show ixA m x ^ 2 = 1 - m * sin x ^ 2 from Real.sq_sqrt (Real.sqrt_pos.mp hax).le]
    nlinarith [sin_sq_add_cos_sq x, mul_nonneg (sub_pos.mpr ht).le (sq_nonneg (sin x))]
  have hby' : ixA (1-m) y ^ 2 ≤ 1 := by
    rw [show ixA (1-m) y ^ 2 = 1 - (1-m) * sin y ^ 2 from Real.sq_sqrt (Real.sqrt_pos.mp hby).le]
    exact sub_le_self _ (mul_nonneg (sub_pos.mpr ht).le (sq_nonneg _))
  unfold ixFlux
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases h : sin x ^ 2 * ixA (1-m) y ^ 2 + sin y ^ 2 * ixA m x ^ 2 = 0
    · rw [h, mul_zero, div_zero]
      positivity
    have hd := lt_of_le_of_ne (by positivity) (Ne.symm h)
    field_simp
    rw [mul_comm (ixA (1-m) y ^ 2) (sin x ^ 2), div_le_one hd]
    calc
      _ ≤ cos x ^ 2 * sin y ^ 2 := mul_le_of_le_one_right (by positivity) hby'
      _ ≤ sin y ^ 2 * ixA m x ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcos (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hbnd : |ixAngle m x y| ≤ π / 2 :=
      abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _))).trans hbnd
lemma ix_flux_deriv {m y : ℝ} (hm : 0 < m) (ht : m < 1) (hy : 0 < sin y) (x : ℝ) :
    HasDerivAt (fun t => cos t * sin y * ixAngle m t y) (ixFlux m (x,y)) x := by
  have ha := ixA_pos hm ht x
  have hb := ixA_pos (sub_pos.mpr ht) (by linarith) y
  have hd : 0 < sin x ^ 2 * ixA (1-m) y ^ 2 + sin y ^ 2 * ixA m x ^ 2 := by positivity
  have hA : HasDerivAt (ixA m) ((-(m * (2 * sin x * cos x))) / (2 * ixA m x)) x := by
    simpa [ixA] using! ((((hasDerivAt_sin x).pow 2).const_mul m).const_sub 1).sqrt
      (Real.sqrt_pos.mp ha).ne'
  have hr : HasDerivAt (fun t => sin t * ixA (1-m) y / (sin y * ixA m t))
      (cos x * ixA (1-m) y / (sin y * ixA m x ^ 3)) x := by
    convert! ((hasDerivAt_sin x).mul_const (ixA (1-m) y)).div (hA.const_mul (sin y))
      (mul_pos hy ha).ne' using 1
    field_simp
    rw [show ixA m x ^ 2 = 1 - m * sin x ^ 2 from Real.sq_sqrt (Real.sqrt_pos.mp ha).le]
    ring
  convert! ((hasDerivAt_cos x).mul_const (sin y)).mul hr.arctan using 1
  unfold ixFlux ixAngle
  dsimp only
  field_simp
  ring
lemma ix_flux_zero {m : ℝ} (hm : 0 < m) (ht : m < 1) :
    (∫ p, ixFlux m p ∂((μ).prod μ)) = 0 := by
  have hi := ix_flux_integrable hm ht
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hi.prod_left_ae] with y hy hiy
  have hp : 0 ≤ π / 2 := by positivity
  rw [← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ix_flux_deriv hm ht (ix_sine hy) x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mpr hiy)]
  simp [ixAngle]
theorem ix_legendre (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    ixK m * ixE (1 - m) + ixE m * ixK (1 - m) - ixK m * ixK (1 - m) = π / 2 := by
  have hn := sub_pos.mpr hm'
  have hn' : 1-m < 1 := by linarith
  have hp : 0 ≤ π / 2 := by positivity
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp (hf.intervalIntegrable _ _)
  have he (r : ℝ) : Continuous (ixA r) := by unfold ixA; fun_prop
  have hk (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
      Integrable (fun t => 1 / ixA r t) μ :=
    hi _ (continuous_const.div (he r) (fun t => (ixA_pos hr hr' t).ne'))
  have hs := hi _ continuous_sin
  have hi₁ := (hk m hm hm').mul_prod (hi _ (he (1-m)))
  have hi₂ := (hi _ (he m)).mul_prod (hk _ hn hn')
  have hi₃ := (hk m hm hm').mul_prod (hk _ hn hn')
  have hi₄ := (hs.mul_prod hs).const_mul (π / 2)
  have hsum : Integrable (fun p : ℝ × ℝ => 1 / ixA m p.1 * ixA (1-m) p.2 +
      ixA m p.1 * (1 / ixA (1-m) p.2)) ((μ).prod μ) := hi₁.add hi₂
  have hdiff : Integrable (fun p : ℝ × ℝ => 1 / ixA m p.1 * ixA (1-m) p.2 +
      ixA m p.1 * (1 / ixA (1-m) p.2) -
      1 / ixA m p.1 * (1 / ixA (1-m) p.2)) ((μ).prod μ) := hsum.sub hi₃
  have hxy : ∀ᵐ p ∂((μ).prod μ), p ∈ Set.Ioc (0 : ℝ) (π / 2) ×ˢ Set.Ioc (0 : ℝ) (π / 2) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have h : (∫ p, ixFlux m p + ixFlux (1-m) p.swap ∂((μ).prod μ)) =
      ∫ p, 1 / ixA m p.1 * ixA (1-m) p.2 + ixA m p.1 * (1 / ixA (1-m) p.2) -
        1 / ixA m p.1 * (1 / ixA (1-m) p.2) - π / 2 * (sin p.1 * sin p.2) ∂((μ).prod μ) := by
    apply integral_congr_ae
    filter_upwards [hxy] with p hp'
    exact ix_flux_pair hm hm' (ix_sine hp'.1) (ix_sine hp'.2)
  have hswap : Integrable (fun p : ℝ × ℝ => ixFlux (1-m) p.swap) ((μ).prod μ) :=
    (ix_flux_integrable hn hn').swap
  rw [integral_add (ix_flux_integrable hm hm') hswap, integral_prod_swap,
      ix_flux_zero hm hm', ix_flux_zero hn hn', zero_add,
      integral_sub hdiff hi₄, integral_sub hsum hi₃,
      integral_add hi₁ hi₂, integral_const_mul,
      integral_prod_mul (fun x => 1 / ixA m x) (ixA (1-m)),
      integral_prod_mul (ixA m) (fun y => 1 / ixA (1-m) y),
      integral_prod_mul (fun x => 1 / ixA m x) (fun y => 1 / ixA (1-m) y),
      integral_prod_mul sin sin] at h
  have hsin : (∫ t, sin t ∂μ) = 1 := by
    rw [← intervalIntegral.integral_of_le hp, integral_sin]
    simp
  rw [hsin, one_mul, mul_one] at h
  unfold ixK ixE
  simp only [intervalIntegral.integral_of_le hp]
  exact sub_eq_zero.mp h.symm
end Quarter
lemma ix_mixed_value : ixMixed = π := by
  have h := ix_legendre ixM ix_modulus.1 ix_modulus.2
  rw [ix_complement_E, ix_complement_K] at h
  unfold ixMixed
  linear_combination 2 * h
lemma ix_period_value : ixPeriod ixKernel = 5390 * π := by rw [ix_response,ix_mixed_value]
/-- Sun's conjecture (IX1), stated in the abstract of arXiv:2009.04379v4:
the series `∑_{k≥0} (4290k+367)/3136^k C(2k,k) T_k(14,1) T_k(17,16)`
converges with sum `5390/π`. -/
theorem sun_series_IX1 : HasSum term (5390 / Real.pi) := by
  apply sun_series_IX1_iff_tsum.mpr
  rw [ix_series_period.tsum_eq, ix_period_value]
  field_simp [Real.pi_ne_zero]

end Arxiv2009_04379
