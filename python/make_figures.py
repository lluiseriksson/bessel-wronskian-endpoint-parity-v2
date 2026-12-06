"""Generate publication-quality vector PDF figures for ARR-2026-3FHSR0Q6W49X38F6 (v2)."""

from __future__ import annotations

import pathlib
import numpy as np
import mpmath as mp
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def configure_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9.5,
            "axes.titlesize": 10,
            "axes.labelsize": 9.5,
            "legend.fontsize": 8.2,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.linewidth": 0.8,
            "lines.linewidth": 1.6,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )


def compute_exact_ratios(betas: list[float]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    mp.mp.dps = 120
    log_ratios = []
    log_c3_over_rho = []
    for bv in betas:
        b = mp.mpf(bv)
        m_max = max(120, int(4.0 * bv) + 120)
        iv = [mp.besseli(m, b) for m in range(m_max + 2)]
        c3 = mp.mpf(0)
        c3_abs = mp.mpf(0)
        bpi = mp.mpf(0)
        bpi_abs = mp.mpf(0)
        for m in range(1, m_max):
            sgn = mp.mpf(1) if (m % 2 == 1) else mp.mpf(-1)
            im2 = iv[m] ** 2
            imp1_2 = iv[m + 1] ** 2
            tc = mp.mpf(m * (m + 1) * (2 * m + 1)) * im2 * imp1_2
            c3 += sgn * tc
            c3_abs += tc
            tb = mp.mpf(m * m) * (im2**2)
            bpi += sgn * tb
            bpi_abs += tb
        c3 /= 6
        c3_abs /= 6
        a1 = iv[1] ** 2 * (2 * iv[2] ** 2)
        a2 = iv[2] ** 2 * (iv[1] ** 2 + 3 * iv[3] ** 2)
        a3 = iv[3] ** 2 * (2 * iv[2] ** 2 + 4 * iv[4] ** 2)
        b1 = iv[1] ** 4
        b2 = 2 * iv[2] ** 4
        b3 = 3 * iv[3] ** 4
        d12 = a2 / b2 - a1 / b1
        d23 = a3 / b3 - a2 / b2
        rho = min(a1 / 4, a2 / 2, d12 / (2 * (2 / b1 + 1 / b2)), b2 * d23 / 2)
        ratio = abs(c3 * bpi) / (c3_abs * bpi_abs)
        log_ratios.append(float(mp.log(ratio)))
        log_c3_over_rho.append(float(mp.log(c3 / rho)))
    return np.array(betas), np.array(log_ratios), np.array(log_c3_over_rho)


def make_figure1(out_path: pathlib.Path) -> None:
    betas = [4, 8, 12, 16, 24, 32, 48, 64]
    b_arr, log_r, log_cr = compute_exact_ratios(betas)
    rate_exact = 8.0 - 4.0 * np.sqrt(2.0)
    half_rate = 4.0 - 2.0 * np.sqrt(2.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), constrained_layout=True)

    # Panel (a): Log cancellation ratio and log(c_3 / rho)
    ax1.plot(b_arr, -log_r, "o-", color="#1b4f72", label=r"$-\log\!\left(|c_3 B_\pi|/(c_3^{\mathrm{abs}} B_\pi^{\mathrm{abs}})\right)$")
    b_line = np.linspace(4, 66, 200)
    offset_r = -log_r[-1] - rate_exact * b_arr[-1]
    ax1.plot(b_line, rate_exact * b_line + offset_r, "--", color="#1b4f72", alpha=0.65,
             label=rf"Slope $8 - 4\sqrt{{2}} \approx {rate_exact:.4f}$")

    ax1.plot(b_arr, -log_cr, "s-", color="#922b21", label=r"$-\log(c_3(\beta)/\rho(\beta))$")
    offset_c = -log_cr[-1] - half_rate * b_arr[-1]
    ax1.plot(b_line, half_rate * b_line + offset_c, ":", color="#922b21", alpha=0.75,
             label=rf"Slope $4 - 2\sqrt{{2}} \approx {half_rate:.4f}$")

    ax1.set_xlabel(r"Coupling parameter $\beta$")
    ax1.set_ylabel("Exponential cancellation (nats)")
    ax1.set_title("(a) Exponential parity loss vs. admissibility gap")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(frameon=True, facecolor="white", framealpha=0.92, loc="upper left")

    # Panel (b): Finite-difference slope convergence
    b_mid = 0.5 * (b_arr[:-1] + b_arr[1:])
    slopes = -(log_r[1:] - log_r[:-1]) / (b_arr[1:] - b_arr[:-1])
    slopes_cr = -(log_cr[1:] - log_cr[:-1]) / (b_arr[1:] - b_arr[:-1])

    ax2.plot(b_mid, slopes, "o-", color="#1b4f72", label="Secant rate of endpoint ratio")
    ax2.axhline(rate_exact, color="#1b4f72", linestyle="--", alpha=0.7,
                label=rf"Exact limit $8 - 4\sqrt{{2}} \approx {rate_exact:.6f}$")
    ax2.plot(b_mid, slopes_cr, "s-", color="#922b21", label=r"Secant rate of $c_3/\rho$")
    ax2.axhline(half_rate, color="#922b21", linestyle=":", alpha=0.8,
                label=rf"Exact limit $4 - 2\sqrt{{2}} \approx {half_rate:.6f}$")

    ax2.set_xlabel(r"Midpoint coupling $\bar{\beta}$")
    ax2.set_ylabel("Local exponential decay rate")
    ax2.set_title("(b) Convergence of secant rates to exact exponents")
    ax2.set_ylim(0.5, 2.65)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(frameon=True, facecolor="white", framealpha=0.92, loc="center right")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_figure2(out_path: pathlib.Path) -> None:
    mp.mp.dps = 60
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), constrained_layout=True)

    # Panel (a): Signed two-term integrand J_tilde vs Bessel-reduced pointwise-positive integrand at beta = 4
    beta_val = mp.mpf(4)
    u_grid = np.linspace(0.002, np.pi / 2 - 0.002, 400)
    j_tilde_vals = []
    pos_vals = []
    for uv in u_grid:
        u = mp.mpf(uv)
        y = 2 * beta_val * mp.sin(u)
        z = 2 * beta_val * mp.cos(u)
        f_y = mp.besseli(1, y) / 2
        f_z = mp.besseli(1, z) / 2
        # f'(y) = (I_0(y) + I_2(y)) / 4
        fp_y = (mp.besseli(0, y) + mp.besseli(2, y)) / 4
        jt = (y**2 * z**3 / (2 * beta_val**2)) * fp_y * f_z - y * z * f_y * f_z
        # Positive integrand for 6*pi*c_3: 4 beta^3 sin^2 u cos^3 u I_2(y) I_1(z)
        jp = 4 * (beta_val**3) * (mp.sin(u) ** 2) * (mp.cos(u) ** 3) * mp.besseli(2, y) * mp.besseli(1, z)
        j_tilde_vals.append(float(jt))
        pos_vals.append(float(jp))

    j_tilde_arr = np.array(j_tilde_vals)
    pos_arr = np.array(pos_vals)
    scale = np.max(pos_arr)
    j_tilde_norm = j_tilde_arr / scale
    pos_norm = pos_arr / scale

    ax1.axhline(0.0, color="black", linewidth=0.7)
    ax1.plot(u_grid, pos_norm, color="#196f3d", label=r"Bessel-reduced $P_{c_3}(u,\beta)$ ($>0$ everywhere)")
    ax1.plot(u_grid, j_tilde_norm, "--", color="#1b4f72", label=r"Pre-Bessel $\widetilde{J}(u,\beta)$ (signed near $\pi/2$)")
    ax1.fill_between(u_grid, j_tilde_norm, 0.0, where=(j_tilde_norm < 0), color="#c0392b", alpha=0.35,
                     label=r"Negative lobe of $\widetilde{J}$")
    ax1.axvline(np.pi / 4, color="#555555", linestyle=":", linewidth=1.0)
    ax1.text(np.pi / 4 + 0.03, 0.88, r"Saddle $u_0 = \pi/4$", fontsize=8.2, color="#333333")
    ax1.set_xticks([0, np.pi / 8, np.pi / 4, 3 * np.pi / 8, np.pi / 2])
    ax1.set_xticklabels([r"$0$", r"$\pi/8$", r"$\pi/4$", r"$3\pi/8$", r"$\pi/2$"])
    ax1.set_xlabel(r"Half-angle $u \in [0, \pi/2]$")
    ax1.set_ylabel("Normalized integrand (peak = 1)")
    ax1.set_title(r"(a) Endpoint integrands at $\beta = 4$ (same integral $6\pi c_3$)")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(frameon=True, facecolor="white", framealpha=0.92, loc="upper left")

    # Panel (b): Flat-at-0 bump psi_{R,sigma}(beta) showing sigma-uniform envelope psi_{R,1} and sign-flip
    R = 8.0
    b_grid = np.linspace(0.2, 16.0, 500)

    def psi(b_arr: np.ndarray, sigma: float) -> np.ndarray:
        expo = -1.0 / (b_arr**2) + 1.0 / (R**2) - 2.0 * (b_arr - R) / (R**3) - ((b_arr - R) ** 2) / (sigma**2)
        return np.exp(np.clip(expo, -700.0, 0.0))

    p_env = psi(b_grid, 1.0)
    p_sharp = psi(b_grid, 0.35)
    # Scaled perturbation h_+/rho and h_-/rho illustrated at amplitude q/rho(R) = 0.45
    ax2.axhspan(-1.0, 1.0, color="#d4efdf", alpha=0.38, label=r"Admissible band $|h| < \rho$")
    ax2.plot(b_grid, 0.45 * p_env, "--", color="#5d6d7e", label=r"$\sigma$-uniform envelope $\pm q\,\psi_{R,1}(\beta)/\rho(R)$")
    ax2.plot(b_grid, -0.45 * p_env, "--", color="#5d6d7e")
    ax2.plot(b_grid, 0.45 * p_sharp, color="#196f3d", label=r"$\tilde{c}_3^+(R)=+\varepsilon$ ($\sigma=0.35$)")
    ax2.plot(b_grid, -0.45 * p_sharp, color="#922b21", label=r"$\tilde{c}_3^-(R)=-\varepsilon$ ($\sigma=0.35$)")
    ax2.axhline(0.0, color="black", linewidth=0.7)
    ax2.axvline(R, color="#555555", linestyle=":", linewidth=1.0)
    ax2.text(R + 0.25, 0.78, rf"Center $\beta_* = R$", fontsize=8.2, color="#333333")
    ax2.set_xlabel(r"Coupling parameter $\beta$")
    ax2.set_ylabel(r"Normalized perturbation $h_\pm(\beta)/\rho(R)$")
    ax2.set_title(r"(b) Flat-at-$0$ bump and $\sigma$-uniform tail envelope")
    ax2.set_ylim(-1.15, 1.15)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(frameon=True, facecolor="white", framealpha=0.92, loc="lower left")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    configure_style()
    root = pathlib.Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_figure1(fig_dir / "fig1_parity_loss.pdf")
    make_figure2(fig_dir / "fig2_integrands_and_bump.pdf")
    print("Generated figures/fig1_parity_loss.pdf and figures/fig2_integrands_and_bump.pdf")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
