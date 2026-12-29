# Proof of Zhi-Wei Sun's Type-IX Series `(IX1)` for `1/π`: Lean 4 + Mathlib Formalization

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) formalization
proving Conjecture 4.1 `(IX1)` of Zhi-Wei Sun (`arXiv:2009.04379v4`):

$$\sum_{k=0}^{\infty} \frac{4290k + 367}{3136^k} \binom{2k}{k} T_k(14, 1) T_k(17, 16) = \frac{5390}{\pi},$$

where $T_k(b, c) = [x^k](x^2 + bx + c)^k$ denotes the generalized central trinomial
coefficient.

`Solution.lean` and the `SunSeriesIX1` implementation library prove all `17`
compared theorems matching `Challenge.lean` (`8` main targets plus `9` supporting
structural theorems; `138` explicitly listed library theorem and lemma axiom
queries in `SunSeriesIX1/Verify.lean`, excluding public definitions and
`Sanity.lean`) with zero `sorry`, zero `native_decide`, and standard axioms
(`propext`, `Quot.sound`, `Classical.choice`) only.
`Challenge.lean` intentionally holds `17` Palomar Comparator specification
`sorry` placeholders.

All complete elliptic integrals `ixK` and `ixE` use the parameter convention
$m = k^2$ (integrand radical $\sqrt{1 - m \sin^2 t}$). Companion Type-IX series
`(IX2)` and Conjecture 4.2 of `arXiv:2009.04379v4` lie outside the scope of this
work and are not addressed here.

## Compared Theorems (`Challenge.lean` / `Solution.lean` — 17 Theorems)

### Main Results (`8` of `17`)
1. `Arxiv2009_04379.sun_series_IX1` — Sun's Conjecture 4.1 `(IX1)`: `HasSum term (5390 / π)`.
2. `Arxiv2009_04379.ix_series_period` — Double-cosine period representation: `HasSum term (ixPeriod ixKernel / π^2)`.
3. `Arxiv2009_04379.ix_addition` — Elliptic spherical-mean law (antecedent: Hobson's coupling specialization; proved via the Legendre ODE and a Wronskian argument): `ixMean m s = 2 * ixK m * ixK s` (`0 < m`, `0 < s`, `m + s < 1`).
4. `Arxiv2009_04379.ix_rotate` — Double-Landen 3-parameter pencil rotation (`0 < r`, `2r < a`, `|q| < 1/4`).
5. `Arxiv2009_04379.ix_response` — Tangent-vector period evaluation: `ixPeriod ixKernel = 5390 * ixMixed`.
6. `Arxiv2009_04379.ix_complement_K` — Singular-modulus-15 first-kind relation: `ixK (1 - ixM) = √15 * ixK ixM`.
7. `Arxiv2009_04379.ix_complement_E` — Singular-modulus-15 second-kind relation: `ixE (1 - ixM) = √15 * ixE ixM - (√5 + 1) * ixK ixM`.
8. `Arxiv2009_04379.ix_legendre` — Legendre's relation for all `0 < m < 1`.

### Supporting Structural Theorems (`9` of `17`)
9. `Arxiv2009_04379.T_eq_sum` — Explicit binomial-sum expansion of `T_k(b, c)`.
10. `Arxiv2009_04379.T_17_16_eq_sum_sq` — Squared-binomial identity `T_k(17, 16) = ∑_{i=0}^k C(k,i)^2 16^i`.
11. `Arxiv2009_04379.ix_cos_moment` — Cosine-moment identity `∫_0^π (b + 2r cos x)^k dx = π * T_k(b, r^2)` (natural `k`, integers `b, r`).
12. `Arxiv2009_04379.ix_dK` — First derivative `HasDerivAt ixK (ixG m) m` (`m < 1`).
13. `Arxiv2009_04379.ix_dG` — Second derivative `HasDerivAt ixG (ixJ m) m` (`m < 1`).
14. `Arxiv2009_04379.ix_K_ode` — Legendre ODE `m(1-m) K''(m) + (1-2m) K'(m) = K(m)/4` (`m < 1`).
15. `Arxiv2009_04379.ix_landen` — Unified Landen / phase-shift integral transformation.
16. `Arxiv2009_04379.ix_product` — `K · K` factorization `ixPencil a r 0 = 2 * ixK m * ixK s` of the `q = 0` slice (`0 < r`, `2r < a`, `0 < m`, `0 < s`, `m + s < 1`, `m + s - 2ms = 1 - a^2 + r^2/2`, `2√(m(1-m)s(1-s)) = r^2/2`).
17. `Arxiv2009_04379.ix_transport` — General differential transport lifting any `ixPull m n r b c` witness with `m < 1` and `n < 1` (accepting arbitrary real functions satisfying the endpoint and derivative conditions, with no rationality requirement in `ixPull`) to exact `ixK` and `ixE` relations; the concrete degree-3 and degree-5 rational-map construction (`ix_maps`) and its transport instances (`ix_cubic`, `ix_quintic`) are in `SunSeriesIX1/Proof.lean`.

## Build & Verify

```sh
lake build Challenge SunSeriesIX1 Solution SunSeriesIX1.Sanity
lake env lean SunSeriesIX1/Verify.lean
lake env lean SunSeriesIX1/Sanity.lean
```

## Prior Work and Antecedents

- **Zhi-Wei Sun (2023)**, *"Some new series for 1/π motivated by congruences"* (`https://arxiv.org/abs/2009.04379`, `arXiv:2009.04379v4`, Conjecture 4.1 Eq. `(IX1)`) — Poses the Type-IX series `(IX1)` proved here; companion series `(IX2)` and Conjecture 4.2 are not addressed here.
- **Zhi-Wei Sun (2014)**, *"List of conjectural series for powers of π and other constants"* (`https://arxiv.org/abs/1102.5649`, `arXiv:1102.5649v47`) — Introduces Types I–VII generalized central trinomial series for `1/π`.
- **Zhi-Wei Sun (2026)**, *"Various conjectural series identities"* (`https://arxiv.org/abs/2603.29973`, `arXiv:2603.29973`) — Recalls the Type I–IX chronology without recording a proof of `(IX1)`.
- **Yajun Zhou (2013)**, *"Legendre Functions, Spherical Rotations, and Multiple Elliptic Integrals"* (`https://arxiv.org/abs/1301.1735`, `arXiv:1301.1735v4`, Lemma 1.2, Eqs. (11)–(12), Remark (1)) — Exact antecedent for the spherical-mean elliptic addition identity `ix_addition` as the elliptic specialization of Hobson's coupling formula (tracing the addition expansion to Hobson, §226).
- **W. Zudilin (2013)**, *"Lost in translation"*, *Advances in Combinatorics*, Springer, 2013, 287–293 (`https://arxiv.org/abs/1210.0269`, `arXiv:1210.0269v1`) — Algebraic translation methods for Ramanujan-type `1/π` series.
- **M. Rogers and A. Straub (2013)**, *"A solution of Sun's $520 challenge concerning 520/π"*, *Int. J. Number Theory* **9** (2013), 1273–1288 (`https://arxiv.org/abs/1210.2373`, `arXiv:1210.2373v1`) — Modular parametrization proof of an earlier Sun `1/π` series.
- **W. Zudilin (2014)**, *"A generating function of the squares of Legendre polynomials"*, *Bull. Aust. Math. Soc.* **89** (2014), 125–131 (`https://arxiv.org/abs/1210.2493`, `arXiv:1210.2493v2`) — Radial generating functions and modular methods for Legendre/trinomial series.
- **J. G. Wan (2014)**, *"Series for 1/π using Legendre's relation"*, *Integral Transforms Spec. Funct.* **25** (2014), 1–14 (`https://arxiv.org/abs/1302.5984`, `arXiv:1302.5984v1`) — Classical Legendre-relation evaluations of `1/π` series.
- **S. Cooper, J. G. Wan, and W. Zudilin (2017)**, *"Holonomic alchemy and series for 1/π"*, *Springer Proc. Math. Stat.* **221** (2017), 179–205 (`https://arxiv.org/abs/1512.04608`, `arXiv:1512.04608v2`) — Holonomic methods for `1/π` series.
- **M. van Hoeij, W.-L. Tsai, and D. Ye (2024)**, *"The modularity of Z.-W. Sun's conjectural formulas for 1/π"* (`https://arxiv.org/abs/2410.19289`, `arXiv:2410.19289v2`) — Modular parametrizations for related Sun conjectural `1/π` series.
- **Zhi-Wei Sun**, *"On sums related to central binomial and trinomial coefficients"* (`https://arxiv.org/abs/1101.0600`, arXiv:1101.0600v25; Springer Proc. Math. Stat. (2014)) — Studies the generalized central trinomial coefficients T_n(b,c) that occur in (IX1) and proposes 62 series for 1/pi built from them. It predates Type IX and does not state (IX1). Abstract read.
- **Zhi-Wei Sun**, *"New series for powers of pi and related congruences"* (`https://arxiv.org/abs/1911.05456`, Electron. Res. Arch. 28 (2020); arXiv:1911.05456v10) — Poses conjectural series for powers of pi with products of generalized central trinomial coefficients, one of them with T_k(14,1), the first trinomial factor of (IX1). It predates Type IX and does not state (IX1). Abstract read.
- **Liuquan Wang and Yifan Yang**, *"Ramanujan-type 1/pi-series from bimodular forms"* (`https://arxiv.org/abs/2003.02572`, Ramanujan J. 59 (2022); arXiv:2003.02572) — Background method: proves 2-variable series for 1/pi from bimodular forms for the sequences of Zagier. The arXiv text contains neither (IX1) nor its constants; its method is not used here.

## Disclosure & License

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Licensed under Apache-2.0.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
