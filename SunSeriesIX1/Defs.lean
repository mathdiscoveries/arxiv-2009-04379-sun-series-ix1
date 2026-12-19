/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Shared Specification Definitions for Zhi-Wei Sun's Type-IX Series `(IX1)` (`SunSeriesIX1.Defs`)

Self-contained definitions for the unconditional pure-kernel Lean 4 proof of
Zhi-Wei Sun's Conjecture 4.1 `(IX1)` (`arXiv:2009.04379v4`, Abstract and Section 4;
published in *Colloq. Math.* **173** (2023), 89–109):

$$\sum_{k=0}^{\infty} \frac{4290k + 367}{3136^k}\binom{2k}{k} T_k(14,1)\,T_k(17,16) = \frac{5390}{\pi}.$$

All definitions match `Challenge.lean` byte-for-byte, and `T` and `term` match
the frozen specification verbatim. Complete elliptic integrals `ixK` and `ixE`
use the parameter convention `m = k^2` (`1 - m * sin^2 t`).
-/

@[expose] public section

namespace Arxiv2009_04379

open Polynomial
open scoped Real

/-- Generalized central trinomial coefficient: `T_k(b,c)` is the coefficient
of `x^k` in the expansion of `(x^2 + b x + c)^k`. -/
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ k).coeff k

/-- The `k`-th summand
`(4290k+367)/3136^k * C(2k,k) * T_k(14,1) * T_k(17,16)` as a real number. -/
noncomputable def term (k : ℕ) : ℝ :=
  ((4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k) * ((Nat.choose (2 * k) k : ℕ) : ℝ)
    * ((T k 14 1 : ℤ) : ℝ) * ((T k 17 16 : ℤ) : ℝ)

/-- Double-cosine argument `z(x, y) = (14 + 2 cos x)(17 + 8 cos y) / 784`. -/
noncomputable def ixArg (x y : ℝ) : ℝ :=
  (14 + 2 * Real.cos x) * (17 + 8 * Real.cos y) / 784

/-- Generating-function kernel `(367 + 1778 z) / (1 - z)^{3/2}`. -/
noncomputable def ixKernel (z : ℝ) : ℝ :=
  (367 + 1778 * z) / (Real.sqrt (1 - z)) ^ 3

/-- Double-cosine period functional `∫_0^π ∫_0^π f(z(x, y)) dy dx`. -/
noncomputable def ixPeriod (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, f (ixArg x y)

/-- Complete elliptic integral of the first kind `K(m)` in parameter convention `m = k^2`. -/
noncomputable def ixK (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - m * Real.sin t ^ 2)

/-- Complete elliptic integral of the second kind `E(m)` in parameter convention `m = k^2`. -/
noncomputable def ixE (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), Real.sqrt (1 - m * Real.sin t ^ 2)

/-- Singular-modulus parameter `m_0 = λ*(15)^2 = (1 - √(1 - 1/(28 + 12√5)^2)) / 2`. -/
noncomputable def ixM : ℝ :=
  (1 - Real.sqrt (1 - 1 / (28 + 12 * Real.sqrt 5) ^ 2)) / 2

/-- Legendre-relation combination `4 K(m_0) (√15 E(m_0) - (√15 + √5 + 1)/2 K(m_0))`. -/
noncomputable def ixMixed : ℝ :=
  4 * ixK ixM * (Real.sqrt 15 * ixE ixM -
    (Real.sqrt 15 + Real.sqrt 5 + 1) / 2 * ixK ixM)

/-- Elliptic integrand radical `√(1 - m sin^2 x)`. -/
noncomputable def ixA (m x : ℝ) : ℝ :=
  Real.sqrt (1 - m * Real.sin x ^ 2)

/-- First-derivative integral `K'(m) = ∫_0^{π/2} sin^2 t / (2 ixA(m, t)^3) dt`. -/
noncomputable def ixG (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ 2 / (2 * ixA m t ^ 3)

/-- Second-derivative integral `K''(m) = ∫_0^{π/2} 3 sin^4 t / (4 ixA(m, t)^5) dt`. -/
noncomputable def ixJ (m : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(π / 2), 3 * Real.sin t ^ 4 / (4 * ixA m t ^ 5)

/-- General differential transport witness from parameter `m` to parameter `n`.
Accepts arbitrary real functions `f, g, d : ℝ → ℝ` satisfying the endpoint and derivative
conditions, with no rationality requirement in the predicate itself; the concrete degree-3
and degree-5 rational-map construction (`ix_maps`) and its transport instances (`ix_cubic`,
`ix_quintic`) are in `SunSeriesIX1/Proof.lean`. -/
def ixPull (m n r b c : ℝ) : Prop := ∃ f g d : ℝ → ℝ,
  f 0 = 0 ∧ f (π / 2) = π / 2 ∧ g 0 = g (π / 2) ∧ ∀ x ∈ Set.uIcc 0 (π / 2),
    HasDerivAt f (d x) x ∧ 1 / ixA n (f x) * d x = r * (1 / ixA m x) ∧
    HasDerivAt g (ixA n (f x) * d x - (b * ixA m x - c * (1 / ixA m x))) x

/-- Spherical-cosine elliptic mean `M(m, s) = ∫_0^π K(m + s - 2ms + 2√(m(1-m)s(1-s)) cos x) dx`. -/
noncomputable def ixMean (m s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, ixK (m + s - 2 * m * s + 2 * Real.sqrt (m * (1 - m) * s * (1 - s)) * Real.cos x)

/-- Denominator quadratic `ixZ` of the 3-parameter elliptic pencil. -/
noncomputable def ixZ (a r q x y : ℝ) : ℝ :=
  4 * (a - r * Real.cos y + q * (a * Real.cos y - r)) +
    ((1 - a) ^ 2 + (r + q) ^ 2 + 2 * (r + q) * (1 - a) * Real.cos y) * ((1 - Real.cos x) / 2)

/-- Three-parameter elliptic pencil `I(a, r, q) = ∫_0^π ∫_0^π ixZ(a, r, q, x, y)^{-1/2} dy dx`. -/
noncomputable def ixPencil (a r q : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, 1 / Real.sqrt (ixZ a r q x y)

/-- Rotated discriminant `cos^2 t + a^2 sin^2 t - (q^2 cos^2 t + r^2 sin^2 t)((1 + cos y)/2)`. -/
noncomputable def ixDisc (a r q t y : ℝ) : ℝ :=
  Real.cos t ^ 2 + a ^ 2 * Real.sin t ^ 2 -
    (q ^ 2 * Real.cos t ^ 2 + r ^ 2 * Real.sin t ^ 2) * ((1 + Real.cos y) / 2)

/-- Symmetrized Landen integrand `(1/√(V+U+B cos t+C sin t) + 1/√(V+U+B cos t-C sin t)) / 2`. -/
noncomputable def ixOsc (V U B C t : ℝ) : ℝ :=
  (1 / Real.sqrt (V + U + B * Real.cos t + C * Real.sin t) +
    1 / Real.sqrt (V + U + B * Real.cos t - C * Real.sin t)) / 2

end Arxiv2009_04379
