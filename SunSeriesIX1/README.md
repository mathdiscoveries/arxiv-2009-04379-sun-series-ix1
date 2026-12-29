# `SunSeriesIX1`: Library Overview

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) proof of Zhi-Wei Sun's
Type-IX Ramanujan-type series `(IX1)` (`arXiv:2009.04379v4`, Conjecture 4.1):

$$\sum_{k=0}^{\infty} \frac{4290k + 367}{3136^k} \binom{2k}{k} T_k(14, 1) T_k(17, 16) = \frac{5390}{\pi}.$$

All complete elliptic integrals `ixK` and `ixE` use the parameter convention
`m = k^2` (`1 - m * sin^2 t`).

## Module Layout

- `SunSeriesIX1/Defs.lean` — Transparent public definitions (`T`, `term`, `ixArg`, `ixKernel`, `ixPeriod`, `ixK`, `ixE`, `ixM`, `ixMixed`, `ixA`, `ixG`, `ixJ`, `ixPull`, `ixMean`, `ixZ`, `ixPencil`, `ixDisc`, `ixOsc`) matching `Challenge.lean`.
- `SunSeriesIX1/Prelims.lean` (`42` verified library theorems/lemmas) — Algebraic trinomial expansions (`T_eq_sum`, `T_17_16_eq_sum_sq`, three-term recurrence), geometric domination and summability of `term`, affine-cosine reductions, the product identity `4 ixM (1 - ixM) = 1 / (28 + 12 √5)^2`, the bound `ixM < 1/2`, and positivity of `ixK m` for `m < 1`.
- `SunSeriesIX1/Proof.lean` (`96` verified library theorems/lemmas) — Double-cosine period identity (`ix_series_period`), elliptic derivatives and Legendre ODE (`ix_dK`, `ix_dG`, `ix_K_ode`), ODE/Wronskian proof of the elliptic spherical-mean law (antecedent: Hobson's coupling specialization; `ix_addition`), unified Landen transform (`ix_landen`), double-Landen 3-parameter pencil rotation (`ix_rotate`), `K · K` matching slice (`ix_product`), tangent-vector period evaluation (`ix_response`), general differential transport (`ix_transport`, with no rationality requirement in `ixPull`), the concrete degree-3 and degree-5 rational-map construction (`ix_maps`) and its transport instances (`ix_cubic`, `ix_quintic`) at singular modulus `15` (yielding `ix_complement_K` and `ix_complement_E`), Legendre's relation (`ix_legendre`), and final assembly (`sun_series_IX1`).
- `SunSeriesIX1/Sanity.lean` — Definition ground evaluations, contrastive checks, and `10` witness theorems covering all `12` parameterized Comparator targets in `Challenge.lean` (the remaining `5` have no parameters): `7` distinct canonical hypothesis-satisfiability witnesses covering the `9` targets with substantive premises (`sat_ix_deriv_ode` is shared by `ix_dK`, `ix_dG`, and `ix_K_ode`), plus `3` binder-inhabitation witnesses for `T_eq_sum`, `T_17_16_eq_sum_sq`, and `ix_cos_moment`.
- `SunSeriesIX1/Verify.lean` — `138` explicit `#print axioms` queries covering every public proved theorem and lemma in `SunSeriesIX1.Prelims` and `SunSeriesIX1.Proof`.

## Scope and Trust Boundary

- `Solution.lean` and the `SunSeriesIX1` implementation library have zero `sorry`, zero `native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only; `Challenge.lean` intentionally holds `17` Palomar Comparator specification `sorry` placeholders.
- Companion Type-IX series `(IX2)` and Conjecture 4.2 of `arXiv:2009.04379v4` lie outside the scope of this work and are not addressed here.
