#!/usr/bin/env python3
"""Generate publication-quality 300-DPI figures for Sun Series (IX1).

Produces three clean vector-crisp Matplotlib figures matching the hughes-article
palette (navy #1b365d, teal #0f766e, coral #c2410c, gold #b45309, slate #475569):
1. figures/hero_graphic.png   — 3-panel hero graphical abstract:
   (a) Geometric convergence of S_N -> 5390/pi overlaid with the exact endpoint
       Laplace tail asymptotic (89375/8) * pi^(-3/2) * N^(-1/2) * (25/49)^N,
   (b) 3-parameter rotated pencil even symmetry I(1/2, 1/8, q) = I(1/2, 1/8, -q),
   (c) Analytic rational pullback chain m_0 -> s_0 -> 1 - m_0 -> Legendre pi -> 5390/pi.
2. figures/architecture.png   — 5-pillar proof dependency architecture DAG.
3. figures/isogeny_lifts.png  — Explicit monotone angle lifts f_5(x), f_3(x)
   and their vanishing coboundaries g_5(x), g_3(x) on [0, pi/2].
"""

from __future__ import annotations

# Standard Library
from decimal import Decimal, getcontext
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = Path(__file__).resolve().parent / 'figures'
OUT_DIR.mkdir(parents=True, exist_ok=True)

NAVY = '#1b365d'
TEAL = '#0f766e'
CORAL = '#c2410c'
GOLD = '#b45309'
SLATE = '#475569'
LIGHT_BG = '#f8fafc'
BORDER = '#cbd5e1'

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'mathtext.fontset': 'stixsans',
    'axes.edgecolor': BORDER,
    'axes.linewidth': 0.8,
    'grid.color': '#e2e8f0',
    'grid.linewidth': 0.6,
})


def trinomial_seq(kmax: int, b: int, c: int) -> list[int]:
    out = [1, b]
    disc = b * b - 4 * c
    for n in range(1, kmax):
        out.append(((2 * n + 1) * b * out[n] - n * disc * out[n - 1]) // (n + 1))
    return out


def decimal_pi(prec: int = 70) -> Decimal:
    getcontext().prec = prec

    def atan_inv(inv_x: int) -> Decimal:
        sq = inv_x * inv_x
        t = Decimal(1) / Decimal(inv_x)
        tot = t
        k = 1
        eps = Decimal(10) ** (-(prec - 10))
        while True:
            t = -t / Decimal(sq)
            add = t / Decimal(2 * k + 1)
            if abs(add) < eps:
                break
            tot += add
            k += 1
        return tot

    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


def pencil_val(a: float, r: float, q: float, n: int = 72) -> float:
    hx = math.pi / n
    cx = np.cos((np.arange(n) + 0.5) * hx)[:, None]
    cy = np.cos((np.arange(n) + 0.5) * hx)[None, :]
    wx = (1.0 - cx) / 2.0
    z = 4.0 * (a - r * cy + q * (a * cy - r)) + (
        (1.0 - a) ** 2 + (r + q) ** 2 + 2.0 * (r + q) * (1.0 - a) * cy
    ) * wx
    return float(np.sum(1.0 / np.sqrt(z)) * hx * hx)


def eval_pullback_curves(xs: np.ndarray):
    u = math.sqrt(3.0)
    v = math.sqrt(5.0)
    uv = u * v
    m0 = (16.0 - 7.0 * u - uv) / 32.0
    s0 = (16.0 + 7.0 * u - uv) / 32.0
    t = np.sin(xs) ** 2

    # Degree-5: m0 -> s0
    z0 = (36.0 - 20.0 * u - 11.0 * v + 6.0 * uv) / 16.0
    r5 = (5.0 - v) / 2.0
    P5 = r5 + ((-10.0 + 10.0 * u + 2.0 * v - 3.0 * uv) / 4.0) * t + z0 * t * t
    Q5 = 1.0 + ((-21.0 + 10.0 * u + 5.0 * v - 2.0 * uv) / 8.0) * t + z0 * t * t
    D5_1 = (5.0 + 10.0 * u - 5.0 * v - 2.0 * uv) / 8.0
    D5_2 = (10.0 - v - 2.0 * uv) / 16.0
    D5 = 1.0 + D5_1 * t + D5_2 * t * t
    dD5 = D5_1 + 2.0 * D5_2 * t
    f5 = 2.0 * np.arctan2(np.sin(xs) * P5, D5 + np.cos(xs) * Q5)
    g5 = (2.0 / r5) * np.sin(xs) * np.cos(xs) * np.sqrt(1.0 - m0 * t) * (dD5 / D5)

    # Degree-3: s0 -> 1 - m0
    a0 = (11.0 - 2.0 * u + 3.0 * v - 2.0 * uv) / 8.0
    r3 = (u + uv) / 2.0
    P3 = r3 + a0 * t
    Q3 = 1.0 - a0 * t
    D3_1 = (3.0 + 2.0 * u + 3.0 * v + 2.0 * uv) / 8.0
    D3 = 1.0 + D3_1 * t
    f3 = 2.0 * np.arctan2(np.sin(xs) * P3, D3 + np.cos(xs) * Q3)
    g3 = (2.0 / r3) * np.sin(xs) * np.cos(xs) * np.sqrt(1.0 - s0 * t) * (D3_1 / D3)
    return f5, g5, f3, g3


def make_hero() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.8, 2.95), dpi=300)
    fig.patch.set_facecolor('white')

    # --- Panel (a): Geometric convergence + exact Laplace tail asymptotic ---
    ax = axes[0]
    kmax = 120
    t14 = trinomial_seq(kmax, 14, 1)
    t17 = trinomial_seq(kmax, 17, 16)
    pi_d = decimal_pi(70)
    target = Decimal(5390) / pi_d
    ks = list(range(kmax + 1))
    log_errs = []
    partial = Decimal(0)
    pow3136 = 1
    for k in ks:
        partial += Decimal((4290 * k + 367) * math.comb(2 * k, k) * t14[k] * t17[k]) / Decimal(pow3136)
        err = abs(target - partial)
        log_errs.append(float(err.ln() / Decimal(10).ln()))
        pow3136 *= 3136

    ks_pos = ks[1:]
    c_tail = (89375.0 / 8.0) * (math.pi ** -1.5)
    laplace_env = [
        math.log10(c_tail) - 0.5 * math.log10(k) + k * math.log10(25.0 / 49.0)
        for k in ks_pos
    ]
    ax.plot(ks, log_errs, color=NAVY, lw=2.2, label=r'$|S_N - 5390/\pi|$')
    ax.plot(
        ks_pos,
        laplace_env,
        color=CORAL,
        lw=1.4,
        ls='--',
        label=r'Laplace tail $R_N^{\mathrm{asy}}$',
    )
    ax.scatter(
        [0, 40, 80, 120],
        [log_errs[0], log_errs[40], log_errs[80], log_errs[120]],
        color=TEAL,
        s=22,
        zorder=5,
    )
    ax.set_title('(a) Convergence & Laplace tail', fontsize=9.2, fontweight='bold', color=NAVY, pad=6)
    ax.set_xlabel('Partial sum index $N$', fontsize=8.2, color=SLATE)
    ax.set_ylabel(r'$\log_{10}|S_N - 5390/\pi|$', fontsize=8.2, color=SLATE)
    ax.set_xlim(-2, 124)
    ax.set_ylim(-36, 5)
    ax.grid(True, alpha=0.7)
    ax.legend(frameon=True, facecolor='white', edgecolor=BORDER, fontsize=7.2, loc='upper right')
    ax.tick_params(labelsize=7.6)

    # --- Panel (b): 3-parameter pencil q-evenness ---
    ax = axes[1]
    qs = np.linspace(-0.22, 0.22, 45)
    vals = [pencil_val(0.5, 0.125, float(q), n=56) for q in qs]
    v0 = pencil_val(0.5, 0.125, 0.0, n=56)
    ax.plot(qs, vals, color=TEAL, lw=2.1, label=r'$\mathcal{I}(\frac{1}{2},\frac{1}{8},q)$')
    ax.axvline(0.0, color=SLATE, lw=0.9, ls=':')
    ax.scatter([0.0], [v0], color=CORAL, s=36, zorder=5)
    ax.annotate(
        r'$q=0$ stationary' + '\n' + r'$\partial_q \mathcal{I}=0$',
        xy=(0.0, v0),
        xytext=(0.0, v0 + (max(vals) - min(vals)) * 0.42),
        ha='center',
        va='bottom',
        fontsize=7.3,
        color=CORAL,
        fontweight='bold',
        bbox={'boxstyle': 'round,pad=0.18', 'facecolor': 'white', 'edgecolor': 'none', 'alpha': 0.88},
        arrowprops={'arrowstyle': '->', 'color': CORAL, 'lw': 1.0},
    )
    ax.set_title('(b) Even transverse slice in $q$', fontsize=9.2, fontweight='bold', color=NAVY, pad=6)
    ax.set_xlabel('Transverse parameter $q$', fontsize=8.2, color=SLATE)
    ax.set_ylabel(r'Pencil value $\mathcal{I}(1/2, 1/8, q)$', fontsize=8.2, color=SLATE)
    ax.grid(True, alpha=0.7)
    ax.tick_params(labelsize=7.6)
    ax.legend(frameon=True, facecolor='white', edgecolor=BORDER, fontsize=7.4, loc='upper center')

    # --- Panel (c): Rational pullback chain & Legendre closure ---
    ax = axes[2]
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.axis('off')
    ax.set_title('(c) Degree-5 & degree-3 pullback chain', fontsize=9.2, fontweight='bold', color=NAVY, pad=6)

    def node(x, y, w, h, title, sub, fc, ec):
        box = patches.FancyBboxPatch(
            (x - w / 2, y - h / 2), w, h,
            boxstyle='round,pad=0.22,rounding_size=0.35',
            facecolor=fc, edgecolor=ec, lw=1.2,
        )
        ax.add_patch(box)
        ax.text(x, y + 0.42, title, ha='center', va='center', fontsize=8.0, fontweight='bold', color=ec)
        ax.text(x, y - 0.46, sub, ha='center', va='center', fontsize=7.3, color=SLATE)

    node(2.05, 7.8, 3.65, 2.0, r'$m_0 = \frac{16-7\sqrt{3}-\sqrt{15}}{32}$', r'$\approx 8.32\times 10^{-5}$', '#eff6ff', NAVY)
    node(7.95, 7.8, 3.65, 2.0, r'$s_0 = \frac{16+7\sqrt{3}-\sqrt{15}}{32}$', r'$\approx 0.7579$', '#f0fdfa', TEAL)
    node(7.95, 4.1, 3.65, 1.9, r'$1 - m_0$', r'$K(1\!-\!m_0)=\sqrt{15}\,K(m_0)$', '#fff7ed', CORAL)
    node(2.05, 4.1, 3.65, 1.9, r'Legendre $\pi/2$', r'Period $= 5390\pi$', '#fefce8', GOLD)
    node(5.0, 0.95, 5.2, 1.3, r'Series (IX1) $= 5390/\pi$', r'Period $/\pi^2$', '#eff6ff', NAVY)

    ax.annotate('', xy=(5.82, 7.8), xytext=(4.18, 7.8),
                arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.4})
    ax.text(5.0, 8.55, 'deg 5', ha='center', va='center', fontsize=7.6, fontweight='bold', color=NAVY)
    ax.annotate('', xy=(7.95, 5.28), xytext=(7.95, 6.58),
                arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.4})
    ax.text(8.98, 5.95, 'deg 3', ha='center', va='center', fontsize=7.6, fontweight='bold', color=TEAL)
    ax.annotate('', xy=(4.18, 4.1), xytext=(5.82, 4.1),
                arrowprops={'arrowstyle': '->', 'color': CORAL, 'lw': 1.4})
    ax.text(5.0, 4.78, r'$K,E$', ha='center', va='center', fontsize=7.4, fontweight='bold', color=CORAL)
    ax.annotate('', xy=(3.35, 1.85), xytext=(2.05, 2.92),
                arrowprops={'arrowstyle': '->', 'color': GOLD, 'lw': 1.4})
    ax.text(1.65, 2.22, r'$/\pi^2$', ha='center', va='center', fontsize=7.6, fontweight='bold', color=GOLD)

    fig.tight_layout(pad=0.9)
    fig.savefig(OUT_DIR / 'hero_graphic.png', dpi=300, bbox_inches='tight')
    plt.close(fig)


def make_architecture() -> None:
    fig, ax = plt.subplots(figsize=(10.8, 2.50), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_xlim(0, 15.2)
    ax.set_ylim(-0.32, 4.45)
    ax.axis('off')

    def card(x, y, w, h, title, lines, fc, ec, tsize=8.2, bsize=7.2):
        box = patches.FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.08,rounding_size=0.18',
            facecolor=fc, edgecolor=ec, lw=1.25,
        )
        ax.add_patch(box)
        ax.text(x + w / 2, y + h - 0.30, title, ha='center', va='center',
                fontsize=tsize, fontweight='bold', color=ec)
        ax.text(x + w / 2, y + (h - 0.44) / 2, '\n'.join(lines),
                ha='center', va='center', fontsize=bsize, color='#1e293b', linespacing=1.22)

    # Column 1: three independent foundational pillars
    card(0.15, 2.75, 4.35, 1.08, '1. Cosine Moments',
         [r'$T_k(b,r^2)=\frac{1}{\pi}\!\int_0^\pi(b+2r\cos x)^k\,dx$',
          r'Series $= \mathcal{P}(\mathcal{K})/\pi^2$'], '#eff6ff', NAVY)
    card(0.15, 1.48, 4.35, 1.08, '2. Elliptic Mean Law',
         [r'Legendre ODE on $K(m)$',
          r'Wronskian $\Rightarrow M(m,s)=2K(m)K(s)$'], '#f0fdfa', TEAL)
    card(0.15, 0.20, 4.35, 1.08, '4. Analytic Pullbacks (deg 5 & 3)',
         [r'Polys over $\mathbb{Q}(\sqrt{3},\sqrt{5})[t]$',
          r'$K(1\!-\!m_0)=\sqrt{15}K(m_0),\;E(1\!-\!m_0)=\dots$'], '#fefce8', GOLD)

    # Column 2: rotated pencil (depends on 1, 2, deg-5 of 4) and independent Legendre flux
    card(5.30, 2.15, 5.15, 1.42, '3. Rotated Pencil & Tangent',
         [r'Double Landen $\Rightarrow \mathcal{I}(a,r,q)$ even in $q$',
          r'Zero $\partial_q$ + $q=0$ slice $\Rightarrow D\mathcal{W}(p_0)(v_0)=5390\,\mathrm{ixMixed}$'],
         '#fff7ed', CORAL)
    card(5.30, 0.46, 5.15, 1.24, '5. Legendre Flux Relation',
         [r'$\Phi_m(x,y)+\Phi_{1-m}(y,x)$ eliminates $\arctan$',
          r'$K(m)E(1\!-\!m)+E(m)K(1\!-\!m)-K(m)K(1\!-\!m)=\frac{\pi}{2}$'],
         '#f8fafc', SLATE)

    # Column 3: Theorem 1 combining 1, 3, 4, and 5 (explicitly spaced lines)
    tx, ty, tw, th = 11.20, 1.02, 3.85, 2.02
    ax.add_patch(patches.FancyBboxPatch(
        (tx, ty), tw, th,
        boxstyle='round,pad=0.08,rounding_size=0.18',
        facecolor='#eff6ff', edgecolor=NAVY, lw=1.35,
    ))
    ax.text(tx + tw / 2, ty + th - 0.34, 'Theorem 1 (Sun IX1)',
            ha='center', va='center', fontsize=8.5, fontweight='bold', color=NAVY)
    ax.text(tx + tw / 2, ty + 1.15,
            r'$\sum\,\frac{4290k+367}{3136^k}\binom{2k}{k}\,T_k(14,1)\,T_k(17,16)$',
            ha='center', va='center', fontsize=7.0, color='#1e293b')
    ax.text(tx + tw / 2, ty + 0.68,
            r'$= 5390 / \pi$   ($k \geq 0$)',
            ha='center', va='center', fontsize=7.6, fontweight='bold', color=NAVY)
    ax.text(tx + tw / 2, ty + 0.28,
            '17/17 pure-kernel Lean 4',
            ha='center', va='center', fontsize=7.1, color=TEAL, fontweight='bold')

    arr = {'arrowstyle': '->', 'color': SLATE, 'lw': 1.25}
    # 1 -> 3 (kernel) and 1 -> Thm 1 (top arc well above Box 3)
    ax.annotate('', xy=(5.20, 3.16), xytext=(4.60, 3.22), arrowprops=arr)
    ax.annotate('', xy=(12.90, 3.16), xytext=(4.60, 3.74),
                arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.1, 'connectionstyle': 'arc3,rad=-0.13'})
    # 2 -> 3
    ax.annotate('', xy=(5.20, 2.82), xytext=(4.60, 2.02), arrowprops=arr)
    # 4 -> 3 (dashed deg 5) and 4 -> Thm 1 (bottom arc well below Box 5)
    ax.annotate('', xy=(5.20, 2.46), xytext=(4.60, 1.00),
                arrowprops={'arrowstyle': '->', 'color': GOLD, 'lw': 1.15, 'ls': '--'})
    ax.annotate('', xy=(12.90, 0.90), xytext=(4.60, 0.28),
                arrowprops={'arrowstyle': '->', 'color': GOLD, 'lw': 1.1, 'connectionstyle': 'arc3,rad=0.13'})
    # 3 -> Thm 1 and 5 -> Thm 1
    ax.annotate('', xy=(11.10, 2.42), xytext=(10.55, 2.82), arrowprops=arr)
    ax.annotate('', xy=(11.10, 1.60), xytext=(10.55, 1.08), arrowprops=arr)

    fig.tight_layout(pad=0.18)
    fig.savefig(OUT_DIR / 'architecture.png', dpi=300, bbox_inches='tight')
    plt.close(fig)


def make_isogeny_lifts() -> None:
    xs = np.linspace(0.0, math.pi / 2.0, 400)
    f5, g5, f3, g3 = eval_pullback_curves(xs)

    fig, axes = plt.subplots(1, 2, figsize=(8.4, 2.15), dpi=300)
    fig.patch.set_facecolor('white')

    ax = axes[0]
    ax.plot(xs / (math.pi / 2), f5 / (math.pi / 2), color=NAVY, lw=2.0, label=r'$f_5(x)$ (deg 5: $m_0\to s_0$)')
    ax.plot(xs / (math.pi / 2), f3 / (math.pi / 2), color=TEAL, lw=2.0, label=r'$f_3(x)$ (deg 3: $s_0\to 1-m_0$)')
    ax.plot([0, 1], [0, 1], color=BORDER, lw=1.0, ls=':', label='identity')
    ax.set_title('(a) Monotone pullback lifts $f_5, f_3$', fontsize=8.8, fontweight='bold', color=NAVY)
    ax.set_xlabel(r'$x / (\pi/2)$', fontsize=8.0, color=SLATE)
    ax.set_ylabel(r'$f(x) / (\pi/2)$', fontsize=8.0, color=SLATE)
    ax.grid(True, alpha=0.7)
    ax.legend(fontsize=7.1, frameon=True, facecolor='white', edgecolor=BORDER)
    ax.tick_params(labelsize=7.5)

    ax = axes[1]
    ax.plot(xs / (math.pi / 2), g5, color=NAVY, lw=2.0, ls='-', label=r'Coboundary $g_5(x)$ (deg 5)')
    ax.plot(xs / (math.pi / 2), g3, color=CORAL, lw=2.0, ls='--', label=r'Coboundary $g_3(x)$ (deg 3)')
    ax.axhline(0.0, color=SLATE, lw=0.8, ls=':')
    ax.set_title('(b) Vanishing second-kind coboundaries', fontsize=8.8, fontweight='bold', color=NAVY)
    ax.set_xlabel(r'$x / (\pi/2)$', fontsize=8.0, color=SLATE)
    ax.set_ylabel(r'Exact coboundary $g(x)$', fontsize=8.0, color=SLATE)
    ax.grid(True, alpha=0.7)
    ax.legend(fontsize=7.4, frameon=True, facecolor='white', edgecolor=BORDER)
    ax.tick_params(labelsize=7.5)

    fig.tight_layout(pad=0.8)
    fig.savefig(OUT_DIR / 'isogeny_lifts.png', dpi=300, bbox_inches='tight')
    plt.close(fig)


if __name__ == '__main__':
    make_hero()
    make_architecture()
    make_isogeny_lifts()
    print('Wrote hero_graphic.png, architecture.png, isogeny_lifts.png')
