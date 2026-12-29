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
# Palomar Challenge: Zhi-Wei Sun's Type-IX Series `(IX1)` for `1/π` (`arXiv:2009.04379v4`)

Self-contained problem specification comparing all 17 declarations covering every main
and supporting mathematical claim (8 direct main targets covering all 8 main results,
including `sun_series_IX1` matching the frozen target verbatim, plus 9 supporting
structural theorems):

- Main results (8 of 17):
  1. `sun_series_IX1` — Sun's Conjecture 4.1 `(IX1)`:
     `∑_{k=0}^∞ (4290k+367)/3136^k * C(2k,k) * T_k(14,1) * T_k(17,16) = 5390/π`
  2. `ix_series_period` — Double-cosine period identity `HasSum term (ixPeriod ixKernel / π^2)`
  3. `ix_addition` — Spherical-mean elliptic addition law (antecedent: elliptic specialization of Hobson's coupling formula) `ixMean m s = 2 * ixK m * ixK s` for real `m, s` with `0 < m`, `0 < s`, `m + s < 1`
  4. `ix_rotate` — Double-Landen rotation identity for the 3-parameter pencil `ixPencil a r q`
  5. `ix_response` — Tangent-vector evaluation `ixPeriod ixKernel = 5390 * ixMixed`
  6. `ix_complement_K` — Singular-modulus-15 first-kind relation `ixK (1 - ixM) = √15 * ixK ixM`
  7. `ix_complement_E` — Singular-modulus-15 second-kind relation
     `ixE (1 - ixM) = √15 * ixE ixM - (√5 + 1) * ixK ixM`
  8. `ix_legendre` — Legendre's relation for all `0 < m < 1`

- Supporting theorems (9 of 17):
  9. `T_eq_sum` — Binomial-sum expansion of `T_k(b, c)`
  10. `T_17_16_eq_sum_sq` — Squared-binomial identity `T_k(17, 16) = ∑_i C(k,i)^2 16^i`
  11. `ix_cos_moment` — Cosine-moment identity `∫_0^π (b + 2r cos x)^k dx = π * T_k(b, r^2)` for natural `k` and integers `b, r`
  12. `ix_dK` — First derivative `HasDerivAt ixK (ixG m) m` for real `m < 1`
  13. `ix_dG` — Second derivative `HasDerivAt ixG (ixJ m) m` for real `m < 1`
  14. `ix_K_ode` — Legendre ODE `m(1 - m) K''(m) + (1 - 2m) K'(m) = K(m) / 4` for real `m < 1`
  15. `ix_landen` — Unified Landen / phase-shift integral transformation
  16. `ix_product` — `K · K` factorization `ixPencil a r 0 = 2 * ixK m * ixK s` of the `q = 0` slice for real `a, r, m, s` with `0 < r`, `2r < a`, `0 < m`, `0 < s`, `m + s < 1`, `m + s - 2ms = 1 - a^2 + r^2/2` and `2√(m(1-m)s(1-s)) = r^2/2`
  17. `ix_transport` — General differential transport for `ixK` and `ixE` from any `ixPull m n r b c` witness with `m < 1` and `n < 1` (concrete degree-3 and degree-5 rational-map construction `ix_maps` and transport instances `ix_cubic`, `ix_quintic` are in `SunSeriesIX1/Proof.lean`)

Complete elliptic integrals `ixK` and `ixE` use the parameter convention `m = k^2`
(`1 - m * sin^2 t`).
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

/-! ### Main Results (8 of 17) -/

/-- Sun's conjecture (IX1), stated in the abstract of arXiv:2009.04379v4:
the series `∑_{k≥0} (4290k+367)/3136^k C(2k,k) T_k(14,1) T_k(17,16)`
converges with sum `5390/π`. -/
theorem sun_series_IX1 : HasSum term (5390 / Real.pi) := by
  sorry

/-- Double-cosine period identity: `term` sums to `ixPeriod ixKernel / π^2`. -/
theorem ix_series_period : HasSum term (ixPeriod ixKernel / π ^ 2) := by
  sorry

/-- Spherical-mean elliptic addition law (antecedent: elliptic specialization of Hobson's coupling formula):
for `m > 0`, `s > 0`, `m + s < 1`, `ixMean m s = 2 * ixK m * ixK s`. -/
theorem ix_addition {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (h : m + s < 1) :
    ixMean m s = 2 * ixK m * ixK s := by
  sorry

/-- Double-Landen rotation identity for the 3-parameter elliptic pencil `ixPencil a r q`. -/
theorem ix_rotate {a r q : ℝ} (hr : 0 < r) (ha : 2 * r < a) (hq : |q| < 1 / 4) :
    ixPencil a r q = (∫ t in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, 1 / Real.sqrt (ixDisc a r q t y)) / 2 := by
  sorry

/-- Tangent-vector evaluation of the double-cosine period: `ixPeriod ixKernel = 5390 * ixMixed`. -/
theorem ix_response : ixPeriod ixKernel = 5390 * ixMixed := by
  sorry

/-- Singular-modulus-15 first-kind complementary period relation:
`ixK (1 - ixM) = √15 * ixK ixM`. -/
theorem ix_complement_K : ixK (1 - ixM) = Real.sqrt 15 * ixK ixM := by
  sorry

/-- Singular-modulus-15 second-kind complementary period relation:
`ixE (1 - ixM) = √15 * ixE ixM - (√5 + 1) * ixK ixM`. -/
theorem ix_complement_E : ixE (1 - ixM) = Real.sqrt 15 * ixE ixM - (Real.sqrt 5 + 1) * ixK ixM := by
  sorry

/-- Legendre's relation for every parameter `0 < m < 1`:
`K(m) E(1 - m) + E(m) K(1 - m) - K(m) K(1 - m) = π / 2`. -/
theorem ix_legendre (m : ℝ) (hm : 0 < m) (hm' : m < 1) :
    ixK m * ixE (1 - m) + ixE m * ixK (1 - m) - ixK m * ixK (1 - m) = π / 2 := by
  sorry

/-! ### Supporting Theorems (9 of 17) -/

/-- Explicit finite-sum formula for the generalized central trinomial coefficient `T_k(b, c)`. -/
theorem T_eq_sum (k : ℕ) (b c : ℤ) :
    T k b c = ∑ m ∈ Finset.range (k + 1),
      b ^ m * (if 2 ∣ (k - m) then
        c ^ ((k - m) - (k - m) / 2) * ((k - m).choose ((k - m) / 2) : ℤ)
        else 0) * (k.choose m : ℤ) := by
  sorry

/-- Binomial-square factorization: `T_k(17, 16) = ∑_{i=0}^k C(k, i)^2 16^i`. -/
theorem T_17_16_eq_sum_sq (k : ℕ) :
    T k 17 16 = ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℤ)) ^ 2 * 16 ^ i := by
  sorry

/-- Cosine-moment representation: `∫_0^π (b + 2r cos x)^k dx = π * T_k(b, r^2)`. -/
theorem ix_cos_moment (k : ℕ) (b r : ℤ) :
    (∫ x in (0 : ℝ)..π, ((b : ℝ) + 2 * (r : ℝ) * Real.cos x) ^ k) =
      π * (T k b (r ^ 2) : ℝ) := by
  sorry

/-- First derivative of the complete elliptic integral `ixK` on `m < 1`. -/
theorem ix_dK (m : ℝ) (h : m < 1) : HasDerivAt ixK (ixG m) m := by
  sorry

/-- Second derivative of the complete elliptic integral `ixK` on `m < 1`. -/
theorem ix_dG (m : ℝ) (h : m < 1) : HasDerivAt ixG (ixJ m) m := by
  sorry

/-- Legendre's second-order ODE for `ixK` on `m < 1`:
`m (1 - m) K''(m) + (1 - 2 m) K'(m) = K(m) / 4`. -/
theorem ix_K_ode {m : ℝ} (h : m < 1) :
    m * (1 - m) * ixJ m + (1 - 2 * m) * ixG m = ixK m / 4 := by
  sorry

/-- Unified Landen / phase-shift integral transformation. -/
theorem ix_landen {V U B C n : ℝ} (hu : 0 ≤ U) (hv : U < V)
    (h : B ^ 2 + C ^ 2 = 4 * V * U) (hn : n = 1 ∨ n = 2) :
    (∫ t in (0 : ℝ)..π, ixOsc V U B C (n * t)) =
      ∫ x in (0 : ℝ)..π, 1 / Real.sqrt (V - U * ((1 + Real.cos x) / 2)) := by
  sorry

/-- Exact `K · K` factorization of the elliptic pencil on the `q = 0` matching slice. -/
theorem ix_product {a r m s : ℝ} (hr : 0 < r) (ha : 2 * r < a) (hm : 0 < m)
    (hs : 0 < s) (h : m + s < 1) (hA : m + s - 2 * m * s = 1 - a ^ 2 + r ^ 2 / 2)
    (hB : 2 * Real.sqrt (m * (1 - m) * s * (1 - s)) = r ^ 2 / 2) :
    ixPencil a r 0 = 2 * ixK m * ixK s := by
  sorry

/-- General differential transport lifting any `ixPull m n r b c` witness with `m < 1` and `n < 1`
(with no rationality requirement in `ixPull`) to exact `ixK` and `ixE` identities; the concrete
degree-3 and degree-5 rational-map construction (`ix_maps`) and its transport instances
(`ix_cubic`, `ix_quintic`) are in `SunSeriesIX1/Proof.lean`. -/
theorem ix_transport {m n r b c : ℝ} (h : ixPull m n r b c) (hm' : m < 1) (hn' : n < 1) :
    ixK n = r * ixK m ∧ ixE n = b * ixE m - c * ixK m := by
  sorry

end Arxiv2009_04379
