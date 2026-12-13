"""Render the four Paper 2 vector figures from the compact, offline archive."""
from __future__ import annotations

import csv
import json
from pathlib import Path

import matplotlib as mpl
import mpmath as mp
import numpy as np

mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import NullFormatter, StrMethodFormatter

ROOT = Path(__file__).resolve().parents[1]
DATA, FIGS = ROOT / "data", ROOT / "paper" / "figures"
BLUE, RED, TEAL, GOLD, INK = "#2B4B8C", "#B0303A", "#1F7A6E", "#B87A14", "#1A1A1A"
GREY = "#626C79"
STYLE = {
    "font.size": 8.5, "axes.titlesize": 9, "axes.titlepad": 7,
    "axes.linewidth": .6, "axes.edgecolor": INK, "axes.labelcolor": INK,
    "axes.grid": True, "axes.axisbelow": True, "grid.alpha": .25,
    "grid.linewidth": .5, "figure.dpi": 150, "savefig.bbox": "tight",
    "savefig.pad_inches": .065, "pdf.fonttype": 42, "text.color": INK,
    "xtick.labelsize": 7.5, "ytick.labelsize": 7.5,
    "xtick.major.width": .6, "ytick.major.width": .6,
    "legend.fontsize": 7, "legend.framealpha": .96, "legend.edgecolor": "#D6DBE3",
    "legend.handletextpad": .55, "legend.borderpad": .55, "legend.columnspacing": 1,
    "lines.linewidth": 1.1, "lines.markersize": 3.5,
}


def read_json(name):
    return json.loads((DATA / f"{name}.json").read_text())


def rows(name):
    with (DATA / f"{name}.csv").open(newline="") as f:
        return list(csv.DictReader(f))


def col(items, key):
    return np.array([float(row[key]) for row in items])


def panels(left, right):
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.55, 3.13))
    fig.subplots_adjust(left=.075, right=.985, bottom=.16, top=.88, wspace=.29)
    a.set_title("(a) " + left)
    b.set_title("(b) " + right)
    return fig, a, b


def save(fig, stem):
    path = FIGS / (stem + ".pdf")
    fig.savefig(path, metadata={"CreationDate": None, "Title": stem.replace("_", " ")})
    plt.close(fig)
    print(path.relative_to(ROOT))


def inset(ax, bounds, xlabel, ylabel):
    sub = ax.inset_axes(bounds)
    sub.tick_params(which="both", labelsize=6.3, pad=2, length=2)
    sub.set_xlabel(xlabel, fontsize=7, labelpad=1)
    sub.set_ylabel(ylabel, fontsize=7, labelpad=2)
    for s in sub.spines.values():
        s.set_linewidth(.5)
    return sub


def numeric_ticks(axis, ticks):
    axis.set_ticks(ticks)
    axis.set_major_formatter(StrMethodFormatter("{x:g}"))
    axis.set_minor_formatter(NullFormatter())


def entanglement(c):
    fig, a, b = panels("Bosonic area law", "Squarefree growth and fixed species")
    tab = rows("entanglement")
    k, bos = col(tab, "k"), col(tab, "bos")
    a.set(xscale="log", xlim=(1.65, 1.6e5), ylim=(-.12, 3.88),
          xlabel=r"Leaf count $k$", ylabel=r"Entropy $S_{\mathrm{bos}}(k)$  (nats)")
    # Thin only the markers on the densely sampled square-size grid.
    marks = np.flatnonzero((k <= 5) | np.isin(k, 2**np.arange(3, 16)) | (k == 100000))
    a.plot(k, bos, "o-", color=BLUE, ms=3.2, markevery=marks)
    a.axhline(c["B"], ls="--", lw=1, color=RED)
    a.text(2.4, 3.52, rf"$B={c['B']:.4f}$", color=RED, fontsize=8)
    a.set_xticks(10.**np.arange(1, 6))
    ax = inset(a, [.485, .185, .47, .405], r"$k$", r"$\sqrt{k}\,(B-S_{\mathrm{bos}})$")
    use = k >= 16
    ax.semilogx(k[use], np.sqrt(k[use])*(c["B"]-bos[use]), "o-", ms=2.4,
                markevery=np.flatnonzero(np.isin(k[use], k[marks])), lw=.85, color=BLUE)
    ax.axhline(c["bos_deficit"], ls="--", color=RED, lw=.85)
    ax.text(25, 5.383, r"$3\sqrt{\pi}=5.3174$", color=RED, fontsize=6.5)
    ax.set(ylim=(4.58, 5.54), yticks=[4.7, 5, 5.3], xticks=[1e2, 1e4])
    ax.minorticks_off()

    tab = rows("fixed_species")[1:]
    k = col(tab, "k")
    b.set(yscale="log", xlabel=r"Leaf count $k$", ylabel=r"Root-cut entropy (nats)",
          xlim=(0, 133), ylim=(.85, 30), xticks=np.arange(0, 129, 32))
    numeric_ticks(b.yaxis, [1, 2, 3, 4, 6, 10, 20])
    sf, = b.plot(k, col(tab, "squarefree"), "o", ms=3.9, mfc="white", color=RED,
                 label="Squarefree")
    x = np.linspace(4, 128, 250)
    asym, = b.plot(x, np.sqrt(np.pi*x)+c["C_sf"]+c["sf_subleading"]/np.sqrt(x),
                   "--", lw=1, color=INK, label=r"$\sqrt{\pi k}+C_{\rm sf}-\frac{11\sqrt{\pi}}{8\sqrt{k}}$")
    legend = b.legend(handles=[sf, asym], loc="upper left", fontsize=7, handlelength=1.6)
    b.add_artist(legend)
    for field, color, marker, label in [
        ("bos", BLUE, "o", r"$2^k$"),
        ("one_marked", GOLD, "s", r"$2^{k-1}\cdot3$"),
        ("balanced", TEAL, "^", r"$2^m3^m,\ k=2m$"),
    ]:
        b.plot(k, col(tab, field), marker+"-", markevery=(int(field == "one_marked"), 3), color=color, ms=3,
               label=label, mfc="white" if field == "one_marked" else color)
    b.legend(handles=b.lines[-3:], loc="lower right", ncol=3, handlelength=1.25)
    save(fig, "fig1_entanglement")


def fiber_dynamics(c):
    fig, a, b = panels("Fiber gaps and IPL bounds", "Effective exponents and bush spectrum")
    raw, bush = rows("spectral_gaps"), rows("bush_gaps")
    a.set(xscale="log", yscale="log", xlim=(3.72, 24), ylim=(.175, 3.2),
          xlabel=r"Leaf count $k$", ylabel=r"Spectral gap $\Delta_\lambda(k)$")
    numeric_ticks(a.xaxis, [4, 5, 6, 8, 10, 14, 18, 22])
    numeric_ticks(a.yaxis, [.2, .3, .5, 1, 2, 3])
    b.set(xlabel=r"Leaf count $k$", ylabel=r"Effective exponent $z_{\mathrm{dyn,eff}}(k)$",
          xlim=(4.25, 22.75), ylim=(.46, 1.56), xticks=[5, 8, 11, 14, 17, 20, 22],
          yticks=[.5, .75, 1, 1.25, 1.5])
    b.axhspan(.5, 1, color=TEAL, alpha=.085, lw=0)
    for y in (.5, 1):
        b.axhline(y, color=TEAL, lw=.65, alpha=.75, ls="--")
    b.text(.045, .295, "Limiting range", color=TEAL, transform=b.transAxes, fontsize=7)
    b.text(.048, .205, r"$1/2\leq z_{\mathrm{dyn}}\leq 1$", color=TEAL, transform=b.transAxes, fontsize=8)
    series = []
    for lam, color, marker, label in [(0, BLUE, "o", r"$L_\alpha$"),
                                      (1, RED, "s", r"$H_1$"),
                                      (None, TEAL, "^", r"$H_\infty$")]:
        tab = bush if lam is None else [r for r in raw if float(r["lambda"]) == lam]
        k, d = col(tab, "k"), col(tab, "gap")
        style = dict(color=color, label=label, marker=marker, ms=3.6, mew=.85,
                     mfc="white" if lam == 1 else color)
        series.append(a.plot(k, d, **style)[0])
        b.plot(k[1:], -np.diff(np.log(d))/np.diff(np.log(k)), **style)
    a.add_artist(a.legend(handles=series, loc="lower left", handlelength=1.6))
    bound, = a.plot(k, col(bush, "R_ipl"), color=GOLD, lw=1.2, label=r"Finite $\mathcal{R}(\mathrm{IPL})$")
    limit, = a.plot(k, c["C_IPL"]/np.sqrt(k), "--", color=GOLD, lw=1,
                    label=r"Asymptotic $2.3110\,k^{-1/2}$")
    a.legend(handles=[bound, limit], loc="upper right", fontsize=6.8)
    a.plot([4.2, 9.5], [2.35/4.2, 2.35/9.5], ":", lw=1.1, color=GREY)
    a.text(7.1, .393, r"$k^{-1}$", color=GREY, fontsize=7.6)
    a.text(21.7, .193, r"$W_{22}=1\,563\,372$", color=TEAL, fontsize=7, ha="right")
    ax = inset(b, [.49, .163, .47, .26], r"$k$", r"$E_2/E_1$")
    ratio = col(bush[1:], "E2")/d[1:]
    ax.axhline(1.681, color=GREY, ls="--", lw=.75)
    ax.plot(k[1:], ratio, "^-", ms=2, lw=.85, color=TEAL)
    ax.set(xticks=[5, 10, 15, 22], yticks=[1.4, 1.6], ylim=(1.36, 1.8))
    ax.text(20.9, 1.45, f"{ratio[-1]:.3f}", color=TEAL, ha="right", fontsize=6.6)
    save(fig, "fig2_fiber_dynamics")


def branch_cuts(a):
    a.set(xlim=(.2, 2.7), ylim=(0, 30), xlabel=r"$\operatorname{Re}\,s$",
          ylabel=r"$\operatorname{Im}\,s$", xticks=[.25, .5, 1, 1.5, 2, 2.5],
          xticklabels=[r"$1/4$", r"$1/2$", "1", "1.5", "2", "2.5"])
    a.grid(axis="x", visible=False)
    for re in (.25, .5, 1):
        a.axvline(re, color=GREY, lw=.7, ls=(0, (4, 3)), alpha=.8)
    poles = rows("laguerre_poles")
    names = [r"$\sigma^*$", r"$s_1^{(>1)}$", r"$s_1^{\mathrm{crit}}$",
             r"$s_2^{(>1)}$", r"$s_2^{\mathrm{crit}}$", r"$s_3^{(>1)}$"]
    sizes = {2: (RED, "s", 3.8), 5: (GOLD, "D", 3.2), 10: (TEAL, "^", 3.2),
             20: (BLUE, "o", 2.8), 40: (INK, "o", 1.8)}
    for i, curve in enumerate(read_json("branch_cuts")):
        sample = np.array(curve["samples"])[:, 1:]
        end = np.array(curve["endpoint"], dtype=float)
        x_s, y_s = sample.T
        x_all, y_all = np.vstack((sample, end)).T
        common = dict(clip_on=False)
        proved_end = curve["arb"] or (i == 0)
        if curve["arb"]:
            a.plot(x_all, y_all, lw=5.5, color=TEAL, alpha=.22, zorder=2, **common)
            a.plot(x_all, y_all, lw=1.25, color=TEAL, zorder=3, **common)
        elif i == 0:
            a.plot(x_all, y_all, lw=1.25, color=BLUE, zorder=3, **common)
        else:
            a.plot(x_s, y_s, lw=1.25, color=BLUE, zorder=3, **common)
            a.plot([x_s[-1], end[0]], [y_s[-1], end[1]], lw=1.1, ls="--", color=BLUE, zorder=3, **common)
        a.plot(x_all[0], y_all[0], "o", color=BLUE, ms=4.8, mew=.65, mec="white", zorder=10, **common)
        if proved_end:
            a.plot(end[0], end[1], "D", color=RED, ms=4, mew=.65, mec="white", zorder=10, **common)
        else:
            a.plot(end[0], end[1], "D", mfc="white", mec=RED, ms=4, mew=.95, zorder=10, **common)
        offset = [(-3, 6), (5, -2), (4, -3), (5, -1), (6, -3), (5, -2)][i]
        a.annotate(names[i], (x_all[0], y_all[0]), xytext=offset, textcoords="offset points",
                   ha="right" if i == 0 else "left", color=BLUE, fontsize=7.4)
        for j, (n, (color, marker, size)) in enumerate(sizes.items()):
            if "numerical_poles" in curve:
                points = curve["numerical_poles"].get(str(n), [])
            else:
                points = [p for p in poles if p["germ"] == curve["germ"] and int(p["N"]) == n]
            a.plot(col(points, "re"), col(points, "im"), marker, ms=size, color=color,
                   mec="white", mew=.25, zorder=9-j, **common)
    zeros = [float(mp.zetazero(i).imag) for i in range(1, 4)]
    a.plot([.5]*3, zeros, "x", color=RED, ms=5.3, mew=1.1)
    for i, y in enumerate(zeros, 1):
        a.annotate(rf"$\rho_{i}$", (.5, y), xytext=(5, 1 if i == 3 else -2), textcoords="offset points",
                   color=RED, fontsize=7)
    a.text(.29, 5.35, r"$\rho_1/2$", color=RED, fontsize=7)
    a.text(.29, 11.45, r"$\rho_2/2$", color=RED, fontsize=7)
    a.text(.29, 14.95, r"$\rho_5/2$", color=RED, fontsize=6.6)
    a.text(.29, 22.15, r"$\rho_9/2$", color=RED, fontsize=6.6)
    a.text(.29, 26.35, r"$\rho_{12}/2$", color=RED, fontsize=6.6)
    a.text(1.66, 13.2, "Arb-certified lifts", color=TEAL, fontsize=7.0)
    a.plot([1.30, 1.59], [13.58]*2, color=TEAL, lw=5.5, alpha=.22)
    a.plot([1.30, 1.59], [13.58]*2, color=TEAL, lw=1.25)
    keys = [Line2D([], [], marker=marker, ls="", color=color, ms=size+.55, label=str(n))
            for n, (color, marker, size) in sizes.items()]
    a.legend(handles=keys, title=r"Laguerre poles by $N$", title_fontsize=7,
             loc="center", bbox_to_anchor=(.615, .124), ncol=5, handlelength=.65,
             columnspacing=.8, handletextpad=.3, fontsize=6.7, borderpad=.42)


def poles_and_density(c):
    fig, a, b = panels("Branch cuts and Laguerre poles", "Vertical pole density")
    branch_cuts(a)
    tab = rows("bessel_density")
    s = col(tab, "sigma")
    b.set(xlabel=r"Abscissa $\sigma$", ylabel=r"$10^3\,D_N(\sigma)/(N-1)$",
          xlim=(1.275, 2.385), ylim=(-.6, 23.8), xticks=np.arange(1.3, 2.4, .2))
    for j, (n, symbol, color) in enumerate([(10, "o", BLUE), (20, "s", TEAL), (100, "^", GOLD)]):
        b.plot(s, 1000*col(tab, f"D{n}_normalized"), marker=symbol, lw=.85, color=color,
               markevery=(j, 3), ms=3.7, mfc="white", label=rf"$N={n}$")
    b.plot(s, 1000*col(tab, "kappa"), "--", lw=1.15, color=RED, label=r"Limit $10^3\kappa(\sigma)$")
    b.legend(loc="lower left", frameon=True, fontsize=7)
    tab = rows("onset")
    ax = inset(b, [.56, .56, .395, .375], r"$\sigma$", r"$N_c(\sigma)$")
    p = col(tab, "P")
    ax.set(yscale="log", xticks=[1.4, 1.9, 2.4], ylim=(1.5, 1500))
    numeric_ticks(ax.yaxis, [2, 10, 100, 1000])
    ax.minorticks_off()
    ax.step(col(tab, "sigma"), col(tab, "N_c"), where="post", color=BLUE, lw=1)
    ax.plot(col(tab, "sigma")[-20:], (c["laguerre_c_23"]/(p[-20:]-.25))**1.5,
            "--", lw=.85, color=RED)
    save(fig, "fig3_branch_cuts_poles")


def airy_unification(c):
    fig, a, b = panels("Collapse onto the Airy profile",
                       r"Angular displacement at $s_1^{\mathrm{crit}}$  ($\phi=-79.33^\circ$)")
    raw = read_json("airy")
    tab = raw["collapse"]
    x = np.linspace(-2.04, 3.1, 320)
    a.plot(x, [-float(mp.airyai(t, 1)/mp.airyai(t)) for t in x], color=INK, lw=1.15,
           label=r"$-\mathrm{Ai}'(X)/\mathrm{Ai}(X)$")
    a.plot(col(tab, "X"), col(tab, "U_redshift"), "o", color=BLUE, mfc="white", ms=5,
           label=r"$G,\ z=10^{-4}$")
    a.plot(col(tab, "X"), col(tab, "U_loop"), "+", color=RED, ms=4.6,
           label=r"$Z_N,\ N=200$")
    a.set(xlabel=r"Scaled displacement $X$", ylabel=r"$(1/2-G)/\alpha$  or  $(1/2-Z_N)/\eta$",
          xlim=(-2.18, 3.24), ylim=(-3.18, 2.2), xticks=np.arange(-2, 4))
    a.legend(loc="lower left", bbox_to_anchor=(.065, .04), fontsize=6.9)
    ax = inset(a, [.574, .175, .393, .39], r"$\alpha$ or $\eta$", r"Offset at $X=0$")
    sweep, loop = raw["real_sweep"], raw["loop_fold"]
    eps = (c["q_star"]*col(sweep, "z"))**(1/3)
    eta = (16*col(loop, "N"))**(-1/3)
    h = np.geomspace(.008, .32)
    ax.loglog(h, c["minus_U1"]*h, "--", color=BLUE, lw=.9, label=r"$0.48963\,\alpha$")
    ax.loglog(h, c["loop_correction"]*h*h, "-", color=RED, lw=.9, label=r"$\frac{4}{5}\eta^2$")
    ax.plot(eps, col(sweep, "ratio")-c["c_A"], "o", ms=2.3, color=BLUE)
    ax.plot(eta, col(loop, "scaled")-c["c_A"], "+", ms=3.1, color=RED)
    ax.set(ylim=(2e-5, 2.5), xticks=[.01, .1], yticks=[1e-4, .01, 1])
    ax.minorticks_off()
    ax.legend(loc="upper left", handlelength=1.3, borderaxespad=.1, labelspacing=.05,
              frameon=False, fontsize=6.2)

    stokes, front = rows("stokes_rays"), raw["front"]
    b.set(xlabel=r"Scaled radius $|X|=|q_0|^{1/3}|s-s_0|/z^{2/3}$",
          ylabel=r"$|G(s,z)|$  at $z=0.005$", xlim=(-.035, 2.69), ylim=(.35, 28), yscale="log")
    numeric_ticks(b.yaxis, [.5, 1, 2, 5, 10, 20])
    b.plot(col(stokes, "abs_X"), col(stokes, "redshift_abs_G"), color=BLUE, lw=1.45,
           label=r"Redshift ray $\pi-\phi/3$")
    b.plot(col(stokes, "abs_X"), col(stokes, "laguerre_abs_G"), "--", color=RED, lw=1.3,
           label=r"Laguerre ray $\pi-\phi$")
    q = complex(c["q_crit_re"], c["q_crit_im"])
    for pt in raw["stokes"]["points"]:
        color = RED if "loop" in pt["label"] else BLUE
        b.plot(pt["abs_ds"]/raw["stokes_z"]**(2/3)*abs(q)**(1/3),
               pt["abs_G"], "o", color=color, ms=4, mfc="white", mew=1)
    b.axvline(-c["a1"], color=GREY, lw=.8, ls=":")
    b.text(2.285, 17, r"$|a_1|$", ha="right", color=GREY, fontsize=7.5)
    b.legend(loc="center left", bbox_to_anchor=(.06, .325))
    ax = inset(b, [.227, .625, .468, .30], r"$z$", r"$x(G=1)/x_1$")
    ax.axhline(1, color=RED, lw=.85, ls="--")
    ax.semilogx(col(front, "z"), col(front, "ratio"), "o-", color=TEAL, ms=2.6, lw=.9)
    ax.set(yticks=[.8, .9, 1], ylim=(.73, 1.04), xticks=[.001, .01])
    ax.minorticks_off()
    ax.text(.00039, .783, r"$x_1=a_1 q_*^{-1/3}z^{2/3}$", color=TEAL, fontsize=6.4)
    save(fig, "fig4_airy_unification")


def main():
    FIGS.mkdir(exist_ok=True, parents=True)
    c = {name: float(value) for name, value in read_json("constants").items()}
    with mpl.rc_context(STYLE):
        entanglement(c)
        fiber_dynamics(c)
        poles_and_density(c)
        airy_unification(c)


if __name__ == "__main__":
    main()
