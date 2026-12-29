/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SunSeriesIX1.Defs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Preliminary Algebraic, Convergence, and Elliptic-Integral Lemmas (`SunSeriesIX1.Prelims`)

Self-contained algebraic identities for the generalized central trinomial
coefficients `T_k(b, c)` (including `T_eq_sum`, `T_17_16_eq_sum_sq`, and the
three-term recurrence `T_three_term`), geometric domination and unconditional
summability of Sun's Type-IX series `(IX1)`, affine-cosine elliptic reductions, the identity
`4 ixM (1 - ixM) = 1 / (28 + 12 √5)^2`, the bound `ixM < 1/2`, and `0 < ixK m` for `m < 1`.
-/

@[expose] public section

namespace Arxiv2009_04379

open Polynomial Real
open scoped Real

/-- Base value: `T_0(b, c) = 1`. -/
theorem sanity_T_zero (b c : ℤ) : T 0 b c = 1 := by
  simp [T]

/-- Base value: the `k = 0` summand of `(IX1)` equals `367`. -/
theorem sanity_term_zero : term 0 = 367 := by
  simp [term, T]

/-! ## Explicit Finite-Sum Formula for `T_k(b, c)` -/

/-- Central coefficient of `(x^2+c)^n`. -/
theorem coeff_X_sq_add_C_pow (c : ℤ) (n : ℕ) :
    ((X ^ 2 + C c : ℤ[X]) ^ n).coeff n =
      if 2 ∣ n then c ^ (n - n / 2) * (n.choose (n / 2) : ℤ) else 0 := by
  have h : (X ^ 2 + C c : ℤ[X]) ^ n = expand ℤ 2 ((X + C c) ^ n) := by
    simp
  rw [h, coeff_expand (by norm_num)]
  split_ifs with h2
  · rw [coeff_X_add_C_pow]
  · rfl

/-- Explicit finite-sum formula for `T_k(b,c)`. -/
theorem T_eq_sum (k : ℕ) (b c : ℤ) :
    T k b c = ∑ m ∈ Finset.range (k + 1),
      b ^ m * (if 2 ∣ (k - m) then
        c ^ ((k - m) - (k - m) / 2) * ((k - m).choose ((k - m) / 2) : ℤ)
        else 0) * (k.choose m : ℤ) := by
  unfold T
  have hsplit : (X ^ 2 + C b * X + C c : ℤ[X]) = C b * X + (X ^ 2 + C c) := by
    ring
  rw [hsplit, add_pow, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← C_eq_natCast, coeff_mul_C, mul_pow, ← C_pow, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', if_pos hmk]
  rw [← coeff_X_sq_add_C_pow c (k - m)]

/-- Sanity: `T_1(b,c) = b`. -/
theorem T_one (b c : ℤ) : T 1 b c = b := by
  rw [T_eq_sum]
  simp [Finset.sum_range_succ]

/-- Sanity: `T_2(b,c) = b^2 + 2c`. -/
theorem T_two (b c : ℤ) : T 2 b c = b ^ 2 + 2 * c := by
  rw [T_eq_sum]
  simp [Finset.sum_range_succ]
  ring

/-! ## Convergence and Geometric Domination of Sun Series `(IX1)` -/

/-- A coefficient of a natural-coefficient polynomial is at most its value
at `1`. -/
theorem natPoly_coeff_le_eval_one (p : ℕ[X]) (k : ℕ) :
    p.coeff k ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  by_cases hk : k ≤ p.natDegree
  · have hmem : k ∈ Finset.range (p.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have := Finset.single_le_sum (f := fun i => p.coeff i * 1 ^ i)
      (fun i _ => Nat.zero_le _) hmem
    simpa using this
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- For natural `b, c`, `T_k(b,c)` is the cast of the corresponding natural
coefficient. -/
theorem T_natCast (k b c : ℕ) :
    T k (b : ℤ) (c : ℤ) =
      (((X ^ 2 + C b * X + C c : ℕ[X]) ^ k).coeff k : ℤ) := by
  have h : ((X ^ 2 + C b * X + C c : ℕ[X]) ^ k).map (Nat.castRingHom ℤ) =
      (X ^ 2 + C (b : ℤ) * X + C (c : ℤ) : ℤ[X]) ^ k := by
    simp [Polynomial.map_pow]
  unfold T
  rw [← h, coeff_map]
  rfl

/-- `0 ≤ T_k(b,c)` for natural `b, c`. -/
theorem T_nonneg (k b c : ℕ) : 0 ≤ T k (b : ℤ) (c : ℤ) := by
  rw [T_natCast]
  exact Int.natCast_nonneg _

/-- `T_k(b,c) ≤ (1+b+c)^k` for natural `b, c`. -/
theorem T_le_pow (k b c : ℕ) : T k (b : ℤ) (c : ℤ) ≤ ((1 + b + c : ℕ) : ℤ) ^ k := by
  rw [T_natCast]
  have h1 := natPoly_coeff_le_eval_one ((X ^ 2 + C b * X + C c : ℕ[X]) ^ k) k
  have h2 : ((X ^ 2 + C b * X + C c : ℕ[X]) ^ k).eval 1 = (1 + b + c) ^ k := by
    simp [eval_pow]
  rw [h2] at h1
  exact_mod_cast h1

theorem T14_nonneg (k : ℕ) : (0 : ℝ) ≤ ((T k 14 1 : ℤ) : ℝ) := by
  have := T_nonneg k 14 1
  exact_mod_cast this

theorem T14_le (k : ℕ) : ((T k 14 1 : ℤ) : ℝ) ≤ (16 : ℝ) ^ k := by
  have := T_le_pow k 14 1
  norm_num at this
  exact_mod_cast this

theorem T17_nonneg (k : ℕ) : (0 : ℝ) ≤ ((T k 17 16 : ℤ) : ℝ) := by
  have := T_nonneg k 17 16
  exact_mod_cast this

theorem T17_le (k : ℕ) : ((T k 17 16 : ℤ) : ℝ) ≤ (34 : ℝ) ^ k := by
  have := T_le_pow k 17 16
  norm_num at this
  exact_mod_cast this

theorem centralBinom_le_four_pow_real (k : ℕ) :
    ((Nat.choose (2 * k) k : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by
  have h : Nat.choose (2 * k) k ≤ 4 ^ k := by
    calc Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  exact_mod_cast h

/-- Every summand is nonnegative. -/
theorem term_nonneg (k : ℕ) : 0 ≤ term k := by
  unfold term
  have := T14_nonneg k
  have := T17_nonneg k
  positivity

/-- Geometric domination: `term k ≤ (4290k+367) (2176/3136)^k`. -/
theorem term_le (k : ℕ) :
    term k ≤ (4290 * (k : ℝ) + 367) * ((2176 : ℝ) / 3136) ^ k := by
  unfold term
  have hb := centralBinom_le_four_pow_real k
  have h1 := T14_le k
  have h2 := T17_le k
  have h1n := T14_nonneg k
  have h2n := T17_nonneg k
  have hc0 : (0 : ℝ) ≤ ((Nat.choose (2 * k) k : ℕ) : ℝ) := by positivity
  have hprod : ((Nat.choose (2 * k) k : ℕ) : ℝ) * ((T k 14 1 : ℤ) : ℝ)
      * ((T k 17 16 : ℤ) : ℝ) ≤ (2176 : ℝ) ^ k := by
    calc ((Nat.choose (2 * k) k : ℕ) : ℝ) * ((T k 14 1 : ℤ) : ℝ)
          * ((T k 17 16 : ℤ) : ℝ)
        ≤ (4 : ℝ) ^ k * (16 : ℝ) ^ k * (34 : ℝ) ^ k := by
          gcongr
      _ = (2176 : ℝ) ^ k := by
          rw [← mul_pow, ← mul_pow]; norm_num
  have hA : (0 : ℝ) ≤ 4290 * (k : ℝ) + 367 := by positivity
  have hpos : (0 : ℝ) < (3136 : ℝ) ^ k := by positivity
  have e1 : (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k
      * ((Nat.choose (2 * k) k : ℕ) : ℝ) * ((T k 14 1 : ℤ) : ℝ)
      * ((T k 17 16 : ℤ) : ℝ)
      = (4290 * (k : ℝ) + 367) * (((Nat.choose (2 * k) k : ℕ) : ℝ)
        * ((T k 14 1 : ℤ) : ℝ) * ((T k 17 16 : ℤ) : ℝ)) / (3136 : ℝ) ^ k := by
    ring
  have e2 : (4290 * (k : ℝ) + 367) * ((2176 : ℝ) / 3136) ^ k
      = (4290 * (k : ℝ) + 367) * (2176 : ℝ) ^ k / (3136 : ℝ) ^ k := by
    rw [div_pow]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hA)
    hpos.le

/-- The dominating series `∑ (4290k+367) (2176/3136)^k` converges. -/
theorem summable_dominant :
    Summable (fun k : ℕ => (4290 * (k : ℝ) + 367) * ((2176 : ℝ) / 3136) ^ k) := by
  have hr : ‖(2176 : ℝ) / 3136‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num
  have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * ((2176 : ℝ) / 3136) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 : Summable (fun k : ℕ => ((2176 : ℝ) / 3136) ^ k) :=
    summable_geometric_of_norm_lt_one hr
  have := (h1.mul_left 4290).add (h0.mul_left 367)
  refine this.congr (fun k => ?_)
  simp only [pow_one]
  ring

/-- Sun's series (IX1) converges (absolutely: all terms are nonnegative). -/
theorem summable_term : Summable term :=
  Summable.of_nonneg_of_le term_nonneg term_le summable_dominant

/-- Reduction of the target to an identity of `tsum`s. -/
theorem sun_series_IX1_iff_tsum :
    HasSum term (5390 / Real.pi) ↔ ∑' k, term k = 5390 / Real.pi :=
  summable_term.hasSum_iff

/-! ## Binomial-Square Identity for `T_k(17, 16)` -/

theorem T_17_16_eq_sum_sq (k : ℕ) :
    T k 17 16 = ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℤ)) ^ 2 * 16 ^ i := by
  unfold T
  have hfac : (X ^ 2 + C (17 : ℤ) * X + C 16 : ℤ[X]) =
      (X + C 1) * (X + C 16) := by
    have h : (X + C 1) * (X + C 16 : ℤ[X]) =
        X ^ 2 + C ((1 : ℤ) + 16) * X + C ((1 : ℤ) * 16) := by
      rw [C_add, C_mul]; ring
    rw [h]; norm_num
  rw [hfac, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hik,
    Nat.choose_symm hik]
  simp
  ring

/-! ## Elliptic Inverse-Cube Differential and Affine-Cosine Reductions -/

/-- Positivity of the elliptic radicand, uniformly in the angle. -/
theorem ix_delta_positive {m : ℝ} (hm : 0 ≤ m) (ht : m < 1) (x : ℝ) :
    0 < 1 - m * sin x ^ 2 := by
  have h : sin x ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x]
  exact sub_pos.mpr ((mul_le_of_le_one_right hm h).trans_lt ht)

/-- The exact differential connecting the two weights of the period. -/
theorem ix_delta_deriv {m : ℝ} (hm : 0 ≤ m) (ht : m < 1) (x : ℝ) :
    HasDerivAt (fun t => m * sin t * cos t / √(1 - m * sin t ^ 2))
      (√(1 - m * sin x ^ 2) - (1-m) * (1 / (√(1 - m * sin x ^ 2)) ^ 3)) x := by
  have hx := ix_delta_positive hm ht x
  have hp := Real.sqrt_pos.mpr hx
  have hd := ((((Real.hasDerivAt_sin x).pow 2).const_mul m).const_sub 1).sqrt hx.ne'
  have hn := ((Real.hasDerivAt_sin x).const_mul m).mul (Real.hasDerivAt_cos x)
  convert hn.div hd hp.ne' using 1
  all_goals try rfl
  norm_num only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [show (√(1 - m * sin x ^ 2)) ^ 4 = (1 - m * sin x ^ 2) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx.le],
      Real.sq_sqrt hx.le, show cos x ^ 2 = 1 - sin x ^ 2 by linarith [sin_sq_add_cos_sq x]]
  ring

/-- Complete inverse-cube period in terms of the second kind. -/
theorem ix_delta_cube {m : ℝ} (hm : 0 ≤ m) (ht : m < 1) :
    (∫ t in (0 : ℝ)..(π / 2), 1 / (√(1 - m * sin t ^ 2)) ^ 3) =
    (∫ t in (0 : ℝ)..(π / 2), √(1 - m * sin t ^ 2)) / (1-m) := by
  have hc : Continuous (fun t => √(1 - m * sin t ^ 2)) := by fun_prop
  have hi : Continuous (fun t => (1-m) * (1 / (√(1 - m * sin t ^ 2)) ^ 3)) :=
    continuous_const.mul (continuous_const.div (hc.pow 3)
      (fun t => pow_ne_zero _ (Real.sqrt_pos.mpr (ix_delta_positive hm ht t)).ne'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ix_delta_deriv hm ht x) ((hc.sub hi).intervalIntegrable 0 (π/2))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, Real.cos_pi_div_two, Real.sin_zero] at h
  apply (eq_div_iff (sub_pos.mpr ht).ne').mpr
  simp only [mul_zero, zero_mul, zero_div, sub_zero, sub_eq_zero] at h
  rw [mul_comm, ← h]


/-- Reflection followed by angle doubling. -/
theorem ix_half_turn (f : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..π, f y) = 2 * (∫ t in (0 : ℝ)..(π/2), f (π - 2*t)) := by
  have h := intervalIntegral.integral_comp_mul_left
    (a := 0) (b := π/2) (fun y => f (π - y)) (by norm_num : (2 : ℝ) ≠ 0)
  rw [mul_zero, show 2*(π/2) = π by ring,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, smul_eq_mul] at h
  rw [h]
  ring

/-- Pull back any inverse power of the affine cosine square root. -/
theorem ix_affine_cosine {a b : ℝ} (ha : 0 < a+b) (n : ℕ) :
    (∫ y in (0 : ℝ)..π, 1 / (√(a - b * cos y)) ^ n) =
    2 * (1 / (√(a+b)) ^ n) *
      (∫ t in (0 : ℝ)..(π/2), 1 / (√(1 - (2*b/(a+b)) * sin t ^ 2)) ^ n) := by
  rw [ix_half_turn, mul_assoc]
  apply congrArg (fun u : ℝ => 2 * u)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [cos_pi_sub, cos_two_mul,
    show a - b * -(2 * cos t ^ 2 - 1) = (a+b)*(1 - (2*b/(a+b)) * sin t ^ 2) by
      rw [show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
      field_simp
      ring, Real.sqrt_mul ha.le, mul_pow, div_mul_div_comm, one_mul]

/-- Evaluation of both inner moments, with the same elliptic parameter. -/
theorem ix_cosine_pair {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    (∫ y in (0 : ℝ)..π, 1 / √(a - b * cos y)) =
      2 / √(a+b) *
        (∫ t in (0 : ℝ)..(π/2), 1 / √(1 - (2*b/(a+b)) * sin t ^ 2)) ∧
    (∫ y in (0 : ℝ)..π, 1 / (√(a - b * cos y)) ^ 3) =
      2 / ((a-b)*√(a+b)) *
        (∫ t in (0 : ℝ)..(π/2), √(1 - (2*b/(a+b)) * sin t ^ 2)) := by
  have hp : 0 < a+b := by linarith
  have hn := sub_pos.mpr hab
  have hs := Real.sqrt_pos.mpr hp
  have hm : 0 ≤ 2*b/(a+b) := by positivity
  have ht : 2*b/(a+b) < 1 := (div_lt_one hp).mpr (by linarith)
  constructor
  · simpa only [pow_one, ← mul_div_assoc, mul_one] using
      ix_affine_cosine (b := b) hp 1
  · rw [ix_affine_cosine hp, ix_delta_cube hm ht,
        show 1-2*b/(a+b) = (a-b)/(a+b) by field_simp; ring,
        pow_succ (√(a+b)) 2, Real.sq_sqrt hp.le]
    field_simp

/-! ## Three-Term Legendre Recurrence for `T_k(b, c)` -/

/-- The quadratic `X^2 + bX + c` defining `T_k(b,c)`. -/
noncomputable def tq (b c : ℤ) : ℤ[X] := X ^ 2 + C b * X + C c

/-- Coefficient of `(X^2 + bX + c) * p` at `j + 2`. -/
theorem tq_mul_coeff (b c : ℤ) (p : ℤ[X]) (j : ℕ) :
    (tq b c * p).coeff (j + 2) =
      p.coeff j + b * p.coeff (j + 1) + c * p.coeff (j + 2) := by
  have h1 : (X ^ 2 * p).coeff (j + 2) = p.coeff j := coeff_X_pow_mul p 2 j
  have h2 : (X * p).coeff (j + 2) = p.coeff (j + 1) := coeff_X_mul p (j + 1)
  unfold tq
  rw [add_mul, add_mul, coeff_add, coeff_add, h1, mul_assoc, coeff_C_mul, h2,
    coeff_C_mul]

/-- Multiplication step: `u (K+1) (j+2) = u K j + b u K (j+1) + c u K (j+2)`. -/
theorem tq_pow_succ_coeff (b c : ℤ) (K j : ℕ) :
    (tq b c ^ (K + 1)).coeff (j + 2) =
      (tq b c ^ K).coeff j + b * (tq b c ^ K).coeff (j + 1)
        + c * (tq b c ^ K).coeff (j + 2) := by
  rw [pow_succ', tq_mul_coeff]

theorem tq_derivative (b c : ℤ) : derivative (tq b c) = C 2 * X + C b := by
  unfold tq
  simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C,
    derivative_X, zero_mul, zero_add, mul_one, add_zero]
  norm_num

/-- Euler-type identity `f (f^K)' = K f' f^K`. -/
theorem tq_pow_derivative (b c : ℤ) (K : ℕ) :
    tq b c * derivative (tq b c ^ K) =
      C (K : ℤ) * derivative (tq b c) * tq b c ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, derivative_mul]
    have hC : C ((K + 1 : ℕ) : ℤ) = C (K : ℤ) + 1 := by
      push_cast; rw [C_add, C_1]
    rw [hC]
    linear_combination tq b c * ih

/-- Coefficient form of `f (f^K)' = K f' f^K` at index `j + 1`. -/
theorem tq_pow_euler (b c : ℤ) (K j : ℕ) :
    (j : ℤ) * (tq b c ^ K).coeff j
      + b * ((j : ℤ) + 1) * (tq b c ^ K).coeff (j + 1)
      + c * ((j : ℤ) + 2) * (tq b c ^ K).coeff (j + 2) =
      (K : ℤ) * (2 * (tq b c ^ K).coeff j + b * (tq b c ^ K).coeff (j + 1)) := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (j + 1)) (tq_pow_derivative b c K)
  set p := tq b c ^ K with hp
  have hl : (tq b c * derivative p).coeff (j + 1) =
      (X ^ 2 * derivative p).coeff (j + 1)
        + b * (derivative p).coeff j + c * (derivative p).coeff (j + 1) := by
    have h2 : (X * derivative p).coeff (j + 1) = (derivative p).coeff j :=
      coeff_X_mul _ j
    unfold tq
    rw [add_mul, add_mul, coeff_add, coeff_add, mul_assoc, coeff_C_mul, h2,
      coeff_C_mul]
  have hX : (X ^ 2 * derivative p).coeff (j + 1) = (j : ℤ) * p.coeff j := by
    rcases j with _ | i
    · rw [coeff_X_pow_mul', if_neg (by omega)]
      simp
    · rw [show i + 1 + 1 = i + 2 by omega, coeff_X_pow_mul, coeff_derivative]
      push_cast
      ring
  have hr : (C (K : ℤ) * derivative (tq b c) * p).coeff (j + 1) =
      (K : ℤ) * (2 * p.coeff j + b * p.coeff (j + 1)) := by
    rw [tq_derivative, mul_assoc, coeff_C_mul, add_mul, coeff_add, mul_assoc,
      coeff_C_mul, coeff_X_mul, coeff_C_mul]
  rw [hl, hX, hr, coeff_derivative, coeff_derivative] at h
  push_cast at h
  linear_combination h

theorem T_eq_tq (k : ℕ) (b c : ℤ) : T k b c = (tq b c ^ k).coeff k := rfl

/-- Three-term recurrence for the generalized central trinomial coefficients:
`(k+2) T_{k+2}(b,c) = (2k+3) b T_{k+1}(b,c) - (k+1)(b^2-4c) T_k(b,c)`. -/
theorem T_three_term (k : ℕ) (b c : ℤ) :
    ((k : ℤ) + 2) * T (k + 2) b c =
      (2 * (k : ℤ) + 3) * b * T (k + 1) b c
        - ((k : ℤ) + 1) * (b ^ 2 - 4 * c) * T k b c := by
  rcases k with _ | k
  · simp only [zero_add]
    rw [T_two,
      T_one,
      sanity_T_zero]
    push_cast
    ring
  · simp only [T_eq_tq]
    have e1 := tq_pow_succ_coeff b c (k + 1) k
    have e2 := tq_pow_euler b c (k + 1) k
    have e3 := tq_pow_euler b c (k + 1) (k + 1)
    have e4 := tq_pow_euler b c (k + 2) (k + 1)
    have e5 := tq_pow_succ_coeff b c (k + 2) (k + 1)
    have e6 := tq_pow_succ_coeff b c (k + 1) (k + 1)
    simp only [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega,
      show k + 2 + 1 = k + 3 by omega] at e1 e2 e3 e4 e5 e6 ⊢
    push_cast at e1 e2 e3 e4 e5 e6 ⊢
    linear_combination ((k : ℤ) + 3) * e5 - e4 + 2 * c * ((k : ℤ) + 3) * e6
      + 2 * c * e3 + b * e2 - b * ((k : ℤ) + 2) * e1

/-! ## Singular-Modulus Parameter `ixM` and First-Kind Positivity -/

/-- The complementary parameter of `ixM` is `(1 + √(1 - c)) / 2`
with `c = 1 / (28 + 12 √5)^2`. -/
theorem ixM_one_sub (c : ℝ) :
    1 - (1 - Real.sqrt (1 - c)) / 2 = (1 + Real.sqrt (1 - c)) / 2 := by
  ring

/-- `4 m (1 - m) = c` for `m = (1 - √(1 - c)) / 2`, `c ≤ 1`:
`ixM` is the smaller root of `4 m (1 - m) = 1 / (28 + 12 √5)^2`. -/
theorem ixM_mul_compl {c : ℝ} (hc : c ≤ 1) :
    4 * ((1 - Real.sqrt (1 - c)) / 2) * (1 - (1 - Real.sqrt (1 - c)) / 2)
      = c := by
  have hs : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  linear_combination -hs

/-- The concrete value: `4 ixM (1 - ixM) = 1 / (28 + 12 √5)^2`. -/
theorem ixM_mul_compl_value :
    4 * ((1 - Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2)) / 2) *
      (1 - (1 - Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2)) / 2)
      = 1 / (28 + 12 * Real.sqrt 5) ^ 2 := by
  apply ixM_mul_compl
  have h : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h1 : (1 : ℝ) ≤ (28 + 12 * Real.sqrt 5) ^ 2 := by nlinarith
  rw [div_le_one (by positivity)]
  exact h1

/-- `ixM < 1/2`: the modulus lies strictly below the self-dual point. -/
theorem ixM_lt_half :
    (1 - Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2)) / 2 < 1 / 2 := by
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hc : 1 / (28 + 12 * Real.sqrt 5) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hp : 0 < Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  linarith

/-- The first-kind integrand is positive on the whole line for `m < 1`. -/
theorem ixK_integrand_pos {m : ℝ} (hm : m < 1) (t : ℝ) :
    0 < 1 / Real.sqrt (1 - m * Real.sin t ^ 2) := by
  have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hs0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  have : 0 < 1 - m * Real.sin t ^ 2 := by
    rcases le_or_gt 0 m with h | h
    · nlinarith
    · nlinarith
  exact one_div_pos.mpr (Real.sqrt_pos.mpr this)

/-- The first-kind integrand is continuous for `m < 1`. -/
theorem ixK_integrand_continuous {m : ℝ} (hm : m < 1) :
    Continuous fun t : ℝ => 1 / Real.sqrt (1 - m * Real.sin t ^ 2) := by
  have hne : ∀ t : ℝ, Real.sqrt (1 - m * Real.sin t ^ 2) ≠ 0 := by
    intro t h
    have := ixK_integrand_pos hm t
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  exact continuous_const.div (by fun_prop) hne

/-- `K(m) > 0` for every `m < 1`. -/
theorem ixK_pos {m : ℝ} (hm : m < 1) :
    0 < ∫ t in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - m * Real.sin t ^ 2) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos
  · exact (ixK_integrand_continuous hm).intervalIntegrable _ _
  · exact ixK_integrand_pos hm
  · positivity

/-- `K(0) = π / 2`. -/
theorem ixK_zero :
    (∫ t in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - 0 * Real.sin t ^ 2))
      = π / 2 := by
  simp

end Arxiv2009_04379
