"""
Generate 3 publication-grade figures (PDF + PNG) for
"Exact-Slope and Zero-Gap Quantitative Resolution of Complex Polydisc Slicing Resilience in l_p^n(C)".

Reads verified exact-Q certificate JSON directly for Panel 3B.
Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
"""

from __future__ import annotations

import json
import os
import numpy as np
from scipy import special
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def make_gamma_p(p: float, n_pts: int = 180):
    if np.isinf(p):
        def eval_g(s):
            s = np.asarray(s, dtype=float)
            out = np.ones_like(s)
            nz = s > 1e-10
            out[nz] = 2.0 * special.j1(s[nz]) / s[nz]
            return out
        return eval_g
    R_max = 40.0 ** (1.0 / p)
    x1, w1 = np.polynomial.legendre.leggauss(n_pts // 2)
    r1, wt1 = 0.5 * (x1 + 1.0), 0.5 * w1
    x2, w2 = np.polynomial.legendre.leggauss(n_pts // 2)
    r2, wt2 = 1.0 + 0.5 * (R_max - 1.0) * (x2 + 1.0), 0.5 * (R_max - 1.0) * w2
    r = np.concatenate([r1, r2])
    wt = np.concatenate([wt1, wt2])
    pref = 2.0 / special.gamma(1.0 + 2.0 / p)
    dens = pref * wt * r * np.exp(-(r ** p))
    return lambda s: special.j0(np.outer(np.asarray(s, dtype=float), r)) @ dens


def parse_iv_hi(s: str) -> float:
    # Format "[lo, hi]"
    inner = s.strip().strip("[]")
    parts = [p.strip() for p in inner.split(",")]
    return float(parts[1])


def make_fig1(cert: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # --- Panel A: Global (n, p) Phase Diagram ---
    ns_cert = []
    p0_mid = []
    for b in cert["module_5_p0_brackets"]:
        n = b["n"]
        lo_n, lo_d = map(int, b["p_lo"].split("/"))
        hi_n, hi_d = map(int, b["p_hi"].split("/"))
        if n <= 30:
            ns_cert.append(n)
            p0_mid.append(0.5 * (lo_n / lo_d + hi_n / hi_d))
    ns_cert = np.array(ns_cert, dtype=float)
    p0_mid = np.array(p0_mid, dtype=float)

    n_grid = np.linspace(2.0, 30.0, 400)
    c_slope = 6.0 * np.log(2.0)
    c_shift = np.log(2.0) + (np.pi ** 2) / (3.0 * np.log(2.0))
    p_asym = c_slope * n_grid - c_shift
    p_res_bound = np.maximum(20.0, c_slope * n_grid)
    # Include n <= 6 for ALL p >= 20 (exact smallest integer exponent above p_0(6) = 19.7082!)
    p_res_bound = np.where(n_grid <= 6.0, 20.0, p_res_bound)
    p_nonres_bound = c_slope * np.maximum(0.0, n_grid - 6.0)

    # Shaded regions
    ax1.fill_between(n_grid, p_res_bound, 130.0, color="#1b9e77", alpha=0.18,
                     label=r"Certified Resilient ($p \geq 20,\; n \leq \max(6, \lfloor\frac{p}{6\ln 2}\rfloor)$)")
    ax1.fill_between(n_grid, 2.0, np.minimum(p_nonres_bound, 130.0), color="#d95f02", alpha=0.15,
                     label=r"Certified Non-Resilient ($n \geq \frac{p}{6\ln 2}+6$)")

    ax1.plot(n_grid, p_asym, color="#1f4e79", lw=2.0, ls="--",
             label=r"Asymptotic $p_0(n) = (6\ln 2)n - (\ln 2 + \frac{\pi^2}{3\ln 2})$")
    ax1.scatter(ns_cert, p0_mid, color="#1f4e79", s=34, zorder=5,
                label=r"Exact-$\mathbb{Q}$ certified $p_0(n)$")
    ax1.plot(n_grid, n_grid, color="#7570b3", lw=1.4, ls=":", label=r"Jakimiuk–König (2025) $n \geq p$ ($p\geq 140$)")
    ax1.plot(n_grid, 0.4 * n_grid, color="#e7298a", lw=1.2, ls="-.", label=r"Jakimiuk–König (2025) $n \geq \frac{5}{2}p$ ($p\geq 9$)")

    ax1.annotate("Prior resilience record:\n$p > 10^{56},\\; n < p/1520$\n(off-scale by 55 orders)",
                 xy=(2.8, 122), xytext=(6.0, 108),
                 bbox=dict(boxstyle="round,pad=0.35", fc="#fff8dc", ec="#b8860b", lw=0.8),
                 fontsize=7.8)

    ax1.set_xlim(2, 30)
    ax1.set_ylim(2, 130)
    ax1.set_xlabel(r"Complex dimension $n$")
    ax1.set_ylabel(r"Exponent $p$")
    ax1.set_title(r"(A) Global $(n, p)$ Phase Diagram of Complex Polydisc Slicing")
    ax1.legend(loc="lower right", framealpha=0.92)

    # --- Panel B: Vanishing O(n^-2) Law ---
    x, w = np.polynomial.legendre.leggauss(160)
    panels = [(0.0, 4.0), (4.0, 12.0), (12.0, 40.0)]
    ug = np.concatenate([0.5 * (b - a) * x + 0.5 * (a + b) for a, b in panels])
    wg = np.concatenate([0.5 * (b - a) * w for a, b in panels])
    g_inf = make_gamma_p(np.inf)(ug)

    ns_b = np.array([4, 6, 8, 10, 14, 20, 30, 50, 70, 100])
    errs = []
    for n in ns_b:
        An_half = 0.25 * n * np.sum(wg * ug * (g_inf ** n))
        errs.append(abs(An_half - (1.0 - 1.0 / (3.0 * n))))
    errs = np.array(errs)

    n_line = np.logspace(np.log10(3.5), np.log10(110), 200)
    ax2.loglog(ns_b, errs, "o-", color="#1b9e77", lw=1.6, ms=5.5,
               label=r"$\left|\frac{1}{2}A_{n,\infty}(a^{(n)}) - \left(1 - \frac{1}{3n}\right)\right|$")
    ax2.loglog(n_line, (1.0 / 45.0) * (n_line ** -3), "--", color="#d95f02", lw=1.8,
               label=r"Exact leading residual $\frac{1}{45} n^{-3}$ ($O(n^{-2})$ vanishes!)")
    ax2.loglog(n_line, 0.25 * (n_line ** -2), ":", color="#777777", lw=1.2,
               label=r"Reference $O(n^{-2})$ slope (absent)")
    ax2.set_xlabel(r"Dimension $n$ (log scale)")
    ax2.set_ylabel(r"Residual from $1 - \frac{1}{3n}$ (log scale)")
    ax2.set_title(r"(B) Vanishing $O(n^{-2})$ Law ($\frac{4!}{72} - \frac{3!}{18} = 0$)")
    ax2.legend(loc="lower left", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig1_phase_diagram.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig1_phase_diagram.png"), dpi=220)
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    x, w = np.polynomial.legendre.leggauss(120)
    panels = [(0.0, 4.0), (4.0, 12.0), (12.0, 32.0)]
    ug = np.concatenate([0.5 * (b - a) * x + 0.5 * (a + b) for a, b in panels])
    wg = np.concatenate([0.5 * (b - a) * w for a, b in panels])

    # --- Panel A: g_p(t) vs Concave Majorant Q_u(t) and Tangent Line ---
    ts_full = np.linspace(0.015, 0.40, 120)
    ts_q = np.linspace(0.0, 0.14, 100)
    colors = {20.0: "#d95f02", 50.0: "#1b9e77", np.inf: "#1f4e79"}
    labels = {20.0: "$p = 20$", 50.0: "$p = 50$", np.inf: r"$p = \infty$ ($u=0$)"}

    for p in [20.0, 50.0, np.inf]:
        u = 0.0 if np.isinf(p) else 1.0 / p
        g = make_gamma_p(p)
        ag = np.abs(g(ug))
        pref = 0.5 * (1.0 if u == 0 else special.gamma(1.0 + 2.0 * u))
        target = 2.0 * (2.0 ** (-2.0 * u))
        if u == 0.0:
            c2, c4, Gp = 1.0 / 8.0, 1.0 / 384.0, 2.0
        else:
            g2, g4, g6 = special.gamma(1 + 2 * u), special.gamma(1 + 4 * u), special.gamma(1 + 6 * u)
            c2 = (g4 / g2) / 8.0
            c4 = 0.5 * c2 * c2 - (g6 / g2) / 192.0
            Gp = 2.0 * g2 * g2 / g4
        lam_c = c4 / (c2 * c2)
        A = np.log(Gp / target)
        B = 2.0 * lam_c
        C = 10.65 * (lam_c ** 2)
        if u == 0.0:
            t_star, slope = 0.0, 0.0
        else:
            t_star = (B - np.sqrt(B * B - 4.0 * A * C)) / (2.0 * C)
            slope = -t_star * np.sqrt(B * B - 4.0 * A * C)

        gp_vals = [t * np.log(pref * (1.0 / t) * np.sum(wg * ug * (ag ** (1.0 / t))) / target) for t in ts_full]
        lin_vals = slope * (ts_full - t_star)
        c = colors[p]
        ax1.plot(ts_full, gp_vals, color=c, lw=1.8, label=rf"$g_p(t)$, {labels[p]}")
        ax1.plot(ts_full, lin_vals, color=c, lw=1.2, ls="--", alpha=0.85)
        if u > 0:
            ax1.scatter([t_star], [0.0], color=c, s=28, zorder=5)

    ax1.axhline(0.0, color="black", lw=0.8, alpha=0.6)
    ax1.axvline(0.40, color="#555555", lw=1.0, ls=":")
    ax1.set_xlim(0.0, 0.41)
    ax1.set_ylim(-0.042, 0.014)
    ax1.set_xlabel(r"Squared coordinate weight $t = a_j^2 \in [0, 2/5]$")
    ax1.set_ylabel(r"$g_p(t)$ and Jensen tangent $\alpha_*(u)(t - t_*(u))$")
    ax1.set_title(r"(A) Regime III: Strict Tangent Domination $g_p(t) \leq \alpha_*(u)(t - t_*(u))$")
    ax1.legend(loc="lower left", framealpha=0.92)

    # --- Panel B: Zero-Gap Overlap Window a_ker(p) < sqrt(2/5) < a_tan(p) < 2^(1/p - 1/2) ---
    u_pts = np.linspace(0.0, 0.050, 22)
    a_proj = 2.0 ** (u_pts - 0.5)
    u_eval = np.linspace(0.0, 0.050, 13)
    a_ker_vals = []
    a_tan_vals = []
    for u in u_eval:
        p = np.inf if u == 0 else 1.0 / u
        g = make_gamma_p(p)
        ag = np.abs(g(ug))
        pref = 0.5 * (1.0 if u == 0 else special.gamma(1.0 + 2.0 * u))
        target = 2.0 * (2.0 ** (-2.0 * u))
        if u == 0.0:
            c2, c4, Gp = 1.0 / 8.0, 1.0 / 384.0, 2.0
        else:
            g2, g4, g6 = special.gamma(1 + 2 * u), special.gamma(1 + 4 * u), special.gamma(1 + 6 * u)
            c2 = (g4 / g2) / 8.0
            c4 = 0.5 * c2 * c2 - (g6 / g2) / 192.0
            Gp = 2.0 * g2 * g2 / g4
        lam_c = c4 / (c2 * c2)
        A = np.log(Gp / target)
        B = 2.0 * lam_c
        C = 10.65 * (lam_c ** 2)
        t_star = 0.0 if u == 0 else (B - np.sqrt(B * B - 4.0 * A * C)) / (2.0 * C)
        slope = 0.0 if u == 0 else -t_star * np.sqrt(B * B - 4.0 * A * C)
        # Find where g_p(t) crosses lin(t) above t = 0.40
        ts_hi = np.linspace(0.40, 0.50, 41)
        t_tan = 0.50
        for t in ts_hi:
            gp = t * np.log(pref * (1.0 / t) * np.sum(wg * ug * (ag ** (1.0 / t))) / target)
            if gp > slope * (t - t_star):
                t_tan = t
                break
        a_tan_vals.append(np.sqrt(t_tan))
        # Find smallest a1 where Gaussian cap <= target
        s_g = 0.5 * 22.0 * (x + 1.0)
        w_g = 0.5 * 22.0 * w
        a_k = 0.632
        for a1 in np.linspace(0.44, 0.635, 80):
            val = pref * np.sum(w_g * s_g * np.abs(g(a1 * s_g)) * np.exp(-c2 * (1.0 - a1 * a1) * (s_g ** 2)))
            if val <= target:
                a_k = a1
                break
        a_ker_vals.append(a_k)

    ax2.fill_between(u_eval, a_ker_vals, a_tan_vals, color="#1b9e77", alpha=0.18,
                     label=r"Zero-gap overlap window $[a_{\mathrm{ker}}(p),\, a_{\mathrm{tan}}(p)]$")
    ax2.plot(u_pts, a_proj, color="#7570b3", lw=1.8, label=r"Regime I cutoff $a_{\mathrm{proj}} = 2^{u - 1/2}$")
    ax2.plot(u_eval, a_tan_vals, "o-", color="#1f4e79", lw=1.6, ms=3.5, label=r"Regime III upper edge $a_{\mathrm{tan}}(p)$")
    ax2.plot(u_eval, a_ker_vals, "s-", color="#d95f02", lw=1.6, ms=3.5, label=r"Regime II lower edge $a_{\mathrm{ker}}(p)$")
    ax2.axhline(np.sqrt(0.4), color="black", lw=1.6, ls="--",
                label=r"Uniform rational split $a_{\mathrm{split}} = \sqrt{2/5} \approx 0.6325$")
    ax2.set_xlim(0.0, 0.050)
    ax2.set_ylim(0.43, 0.75)
    ax2.set_xlabel(r"Inverse exponent $u = 1/p \in [0, 1/20]$")
    ax2.set_ylabel(r"Maximal coordinate amplitude $a_1 = \|a\|_\infty$")
    ax2.set_title(r"(B) Uniform Zero-Gap Overlap Across All $p \in [20, \infty]$")
    ax2.legend(loc="lower right", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig2_jensen_overlap.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig2_jensen_overlap.png"), dpi=220)
    plt.close(fig)


def make_fig3(cert: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # --- Panel A: Smooth Corner Upper Bound U(delta, rho) at p = 20 and p = inf ---
    x, w = np.polynomial.legendre.leggauss(100)
    S0 = 5.0
    s0 = 0.5 * S0 * (x + 1.0)
    w0 = 0.5 * S0 * w
    deltas = np.linspace(-0.08, 0.075, 45)
    for p, col, ls_base in [(20.0, "#d95f02", "-"), (np.inf, "#1f4e79", "-")]:
        g = make_gamma_p(p)
        u = 0.0 if np.isinf(p) else 1.0 / p
        pref = 0.5 * (1.0 if u == 0 else special.gamma(1.0 + 2.0 * u))
        target = 2.0 * (2.0 ** (-2.0 * u))
        def Phi2(W):
            sw = 0.5 * W * (x + 1.0)
            ww = 0.5 * W * w
            return 0.5 * target - pref * np.sum(ww * sw * (g(sw) ** 2))
        for rho, lstyle in [(0.0, "-"), (0.04, "--"), (0.10, ":")]:
            r = 1.0 + rho
            vals = []
            for d in deltas:
                a1 = np.sqrt(0.5 * (1.0 + d))
                a2 = np.sqrt(0.5 * (1.0 - d) / r)
                H = pref * np.sum(w0 * s0 * g(a1 * s0) * (g(a2 * s0) ** r))
                T = (0.175 ** rho) / (a1 * a2) * np.sqrt(Phi2(a1 * S0) * Phi2(a2 * S0))
                vals.append(H + T - target)
            p_lbl = r"\infty" if np.isinf(p) else "20"
            ax1.plot(deltas, np.array(vals) * 1e3, color=col, ls=lstyle, lw=1.6,
                     label=rf"$p={p_lbl},\; \rho={rho:.2f}$")

    ax1.axhline(0.0, color="black", lw=0.8, alpha=0.6)
    ax1.scatter([0.0], [0.0], color="black", s=30, zorder=6)
    ax1.set_xlabel(r"Asymmetry parameter $\delta = 2 a_1^2 - 1 \in [-0.08, 0.075]$")
    ax1.set_ylabel(r"Smooth corner envelope $10^3 \cdot U_p(\delta, \rho)$")
    ax1.set_title(r"(A) Regime II Wide Smooth Corner ($S_0=5,\; M_{\mathrm{tail}}=0.175$)")
    ax1.legend(loc="lower center", ncol=2, framealpha=0.92)

    # --- Panel B: Certified Exact-Q Negative Margins Across All 52 Slabs ---
    m123 = cert["modules_1_2_3"]
    m4 = cert["module_4_regime_ii"]
    u_mids = []
    tan_m = []
    ext_m = []
    ray_m = []
    dr_m = []
    for r123, r4 in zip(m123, m4):
        lo_n, lo_d = map(int, r123["u_lo"].split("/"))
        hi_n, hi_d = map(int, r123["u_hi"].split("/"))
        u_mids.append(0.5 * (lo_n / lo_d + hi_n / hi_d))
        tan_m.append(-parse_iv_hi(r123["max_g_minus_lin"]))
        ext_m.append(-parse_iv_hi(r4["max_ext_ex"]))
        ray_m.append(-parse_iv_hi(r4["max_ray_ex"]))
        dr_m.append(-parse_iv_hi(r4["max_dU_drho"]))

    ax2.semilogy(u_mids, tan_m, color="#1f4e79", lw=1.7, label=r"Regime III tangent margin $-\max(g_p - \ell_u)$")
    ax2.semilogy(u_mids, ext_m, color="#d95f02", lw=1.7, label=r"Regime II exterior margin $-\max(K_p^{\mathbb{C}} - 2^{1-2u})$")
    ax2.semilogy(u_mids, ray_m, color="#1b9e77", lw=1.7, label=r"Regime II $r\geq 6$ ray margin")
    ax2.semilogy(u_mids, dr_m, color="#7570b3", lw=1.5, ls="--", label=r"Corner radial slope $-\max\,\partial_\rho U_p$")
    ax2.set_xlim(0.0, 0.050)
    ax2.set_xlabel(r"Inverse exponent $u = 1/p \in [0, 1/20]$ (50 contiguous slabs)")
    ax2.set_ylabel(r"Certified strict safety margin ($> 0$, log scale)")
    ax2.set_title(r"(B) Exact-$\mathbb{Q}$ Certified Margins Across All 50 Slabs")
    ax2.legend(loc="lower right", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig3_kernel_and_margins.pdf"))
    fig.savefig(os.path.join(FIG_DIR, "fig3_kernel_and_margins.png"), dpi=220)
    plt.close(fig)


def main() -> None:
    cert_path = os.path.join(ROOT, "certificates", "complex_polydisc_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    make_fig1(cert)
    make_fig2()
    make_fig3(cert)
    print("Generated 3 publication figures in", FIG_DIR, flush=True)


if __name__ == "__main__":
    main()
