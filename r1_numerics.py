"""Reproduce illustrative model curves; no empirical data or fitted parameters."""
from pathlib import Path
import csv
import json
import math
import platform

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.integrate import quad

import matplotlib as mpl
mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Arial", "Helvetica", "Liberation Sans"],
    "font.size": 8,
    "axes.titlesize": 8,
    "axes.labelsize": 8,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
    "legend.fontsize": 8,
    "figure.titlesize": 9,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.6,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "legend.frameon": False,
})
CATEGORICAL = ["#2166AC", "#B2182B", "#1B7837", "#F1A340", "#762A83", "#666666"]
CATEGORICAL_EXTENDED = [
    "#2166AC", "#B2182B", "#1B7837", "#F1A340", "#762A83", "#666666",
    "#4393C3", "#D6604D", "#5AAE61", "#B35806", "#9970AB", "#999999",
]
DIVERGING   = ["#2166AC", "#F7F7F7", "#B2182B"]
SEQUENTIAL  = ["#F7FBFF", "#6BAED6", "#08306B"]
ACCENT_RED  = "#B2182B"
GREY        = "#999999"
BLACK       = "#222222"
mpl.rcParams.update({
    "pdf.fonttype": 42,         # TrueType font embedding
    "svg.fonttype": "none",     # editable text in SVG
    "savefig.bbox": "tight",    # trim whitespace
    "savefig.dpi": 300,
})

def save_cns_figure(fig, filename):
    """Vector master for reading and 1200 dpi print artwork for the TeX submission."""
    fig.savefig(f"{filename}.pdf", bbox_inches="tight", dpi=300)
    fig.savefig(f"{filename}.png", bbox_inches="tight", dpi=300)
    fig.savefig(ROOT / ("Fig2.png" if str(filename).endswith("Normalised") else "Fig1.png"),
                bbox_inches="tight", facecolor="white", dpi=1200)

ROOT = Path(__file__).resolve().parent
P = dict(T=40.0, Tj=8.0, tau=4.0, nu=1.0, a=0.5, b=2.0,
         theta0=0.2, theta1=0.7, LG=8.0, K=24.0, eta=0.6,
         lam=1.0, rho=-0.5)


def experience(c, chi=0.0):
    q0 = 1 - (1 - chi) * P["theta0"]
    q1 = 1 - (1 - chi) * P["theta1"]
    if c <= -P["Tj"]:
        return q0 * P["Tj"]
    if c >= 0:
        return q1 * P["Tj"]
    return q1 * P["Tj"] - (q0 - q1) * c


def capacity(e, smooth=False):
    if smooth:
        return e ** P["a"] * min((e / P["tau"]) ** P["b"], 1.0)
    return e ** P["a"] if e >= P["tau"] else 0.0


def primitive(e, smooth=False):
    a, b, tau = P["a"], P["b"], P["tau"]
    if not smooth:
        return (max(e, tau) ** (a + 1) - tau ** (a + 1)) / (a + 1)
    if e <= tau:
        return e ** (a + b + 1) / (tau ** b * (a + b + 1))
    return tau ** (a + 1) / (a + b + 1) + (
        e ** (a + 1) - tau ** (a + 1)
    ) / (a + 1)


def stock(t, smooth=False, chi=0.0):
    """Analytic integration over pre-step, straddling and post-step cohorts."""
    if t < 0:
        raise ValueError("This implementation uses t >= 0")
    lo, hi = t - P["T"], t - P["Tj"]
    e0, e1 = experience(-P["Tj"], chi), experience(0, chi)
    pre = max(0.0, min(hi, -P["Tj"]) - lo) * capacity(e0, smooth)
    post = max(0.0, hi - max(lo, 0.0)) * capacity(e1, smooth)
    left, right = max(lo, -P["Tj"]), min(hi, 0.0)
    middle = 0.0
    if right > left:
        slope = (1 - chi) * (P["theta1"] - P["theta0"])
        if slope == 0:
            middle = (right - left) * capacity(e0, smooth)
        else:
            middle = (primitive(experience(left, chi), smooth)
                      - primitive(experience(right, chi), smooth)) / slope
    return P["nu"] * (pre + middle + post)


def quadrature_stock(t, smooth=False, chi=0.0):
    lo, hi = t - P["T"], t - P["Tj"]
    slope = (1 - chi) * (P["theta1"] - P["theta0"])
    candidates = [-P["Tj"], 0.0]
    if slope:
        candidates.append((experience(0, chi) - P["tau"]) / slope)
    points = sorted(set(x for x in candidates if lo < x < hi))
    result, _ = quad(lambda c: P["nu"] * capacity(experience(c, chi), smooth),
                     lo, hi, points=points, epsabs=1e-9, epsrel=1e-11)
    return result


def wage_ratio(g, v, rho=None, lam=None):
    if v <= 0:
        return math.nan
    rho = P["rho"] if rho is None else rho
    lam = P["lam"] if lam is None else lam
    return (1 - P["eta"]) / P["eta"] * lam ** rho * (g / v) ** (1 - rho)


def ces(g, v, rho):
    if rho == 0:
        return g ** P["eta"] * (P["lam"] * v) ** (1 - P["eta"])
    return (P["eta"] * g ** rho
            + (1 - P["eta"]) * (P["lam"] * v) ** rho) ** (1 / rho)


def exposure_equilibrium(zeta, r=0.03, theta_bar=None, theta_L=None):
    """Stationary learning-workflow share under rigid pay (exposure-choice proposition)."""
    theta_bar = P["theta1"] if theta_bar is None else theta_bar
    theta_L = 1 - P["tau"] / P["Tj"] if theta_L is None else theta_L

    def gen(theta):
        return (1 - theta) * P["LG"] + theta * P["K"]

    e_l = (1 - theta_L) * P["Tj"]
    v_l = P["nu"] * (P["T"] - P["Tj"]) * e_l ** P["a"]
    d_g = gen(theta_bar) - gen(theta_L)
    lam_j = (1 - math.exp(-r * P["Tj"])) / r
    lam_s = (math.exp(-r * P["Tj"]) - math.exp(-r * P["T"])) / r
    r_hat = d_g * lam_j / (P["nu"] * P["Tj"] * e_l ** P["a"] * lam_s)
    a_rho = (1 - P["eta"]) / P["eta"] * P["lam"] ** P["rho"]
    sigma = 1 / (1 - P["rho"])
    if zeta <= 0:
        return dict(r_hat=r_hat, share=0.0, ratio=None, v_over_g=0.0)
    if zeta * wage_ratio(gen(theta_L), v_l) >= r_hat:
        share = 1.0
    else:
        share = gen(theta_bar) / (d_g + v_l * (r_hat / (zeta * a_rho)) ** sigma)
    g, v = gen(theta_bar) - share * d_g, share * v_l
    return dict(r_hat=r_hat, share=share, ratio=wage_ratio(g, v), v_over_g=v / g)


def validate():
    theta_star = 1 - P["tau"] / P["Tj"]
    c_star = P["Tj"] * (P["theta1"] - theta_star) / (
        P["theta1"] - P["theta0"])
    extinction = P["T"] - c_star
    assert math.isclose(c_star, 3.2) and math.isclose(extinction, 36.8)
    max_error = 0.0
    for smooth, chi in [(False, 0.0), (True, 0.0), (False, 0.4),
                        (True, 0.2), (False, 1.0)]:
        for t in np.linspace(0, 42, 81):
            expected = quadrature_stock(float(t), smooth, chi)
            actual = stock(float(t), smooth, chi)
            max_error = max(max_error, abs(actual - expected))
            assert math.isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-8)
        steady = (P["T"] - P["Tj"]) * P["nu"] * capacity(
            experience(0, chi), smooth)
        assert math.isclose(stock(P["T"], smooth, chi), steady, abs_tol=1e-9)
    assert stock(extinction - 1e-6) > 0
    assert stock(extinction) < 1e-10 and stock(extinction + 1) == 0
    assert stock(32) > 0
    assert stock(40, True) > 0 and stock(40, False, 0.4) > 0
    assert math.isclose(theta_star / (1 - 0.4), 5 / 6)
    # Direct production derivatives independently check the wage and income ratios.
    for rho in [-2.0, -0.5, 0.0, 0.5, 0.9]:
        g, v, eps = 13.0, 7.0, 1e-4
        wg = (ces(g + eps, v, rho) - ces(g - eps, v, rho)) / (2 * eps)
        wv = (ces(g, v + eps, rho) - ces(g, v - eps, rho)) / (2 * eps)
        r = wage_ratio(g, v, rho)
        assert math.isclose(wv / wg, r, rel_tol=1e-7)
        income = (1 - P["eta"]) / P["eta"] * P["lam"] ** rho * (g / v) ** -rho
        assert math.isclose(wv * v / (wg * g), income, rel_tol=1e-7)
    # Exposure-choice equilibrium: values reported in the capture-share table.
    bench = exposure_equilibrium(1.0)
    assert math.isclose(bench["r_hat"], 0.0879, abs_tol=5e-5)
    exposure = {}
    for zeta, share, rel in [(1.0, 0.971, 1.0), (0.5, 0.650, 0.630),
                             (0.25, 0.427, 0.397), (0.1, 0.240, 0.215)]:
        row = exposure_equilibrium(zeta)
        assert math.isclose(row["share"], share, abs_tol=6e-4)
        assert math.isclose(zeta * row["ratio"], row["r_hat"], rel_tol=1e-10)
        relative = row["v_over_g"] / bench["v_over_g"]
        assert math.isclose(relative, rel, abs_tol=6e-4)
        assert math.isclose(relative, zeta ** (1 / (1 - P["rho"])), rel_tol=1e-10)
        exposure[str(zeta)] = row
    assert exposure_equilibrium(0.0)["share"] == 0.0
    # Table 5: redistribute the same drafting hours uniformly across entrants.
    m = exposure["0.5"]["share"]
    mean_ai = m * theta_star + (1 - m) * P["theta1"]
    uniform_practice = (1 - mean_ai) * P["Tj"]
    assert round(100 * mean_ai) == 57 and round(uniform_practice, 2) == 3.44
    assert capacity(uniform_practice) == 0
    assert capacity((1 - theta_star) * P["Tj"]) > 0
    assert capacity((1 - P["theta1"]) * P["Tj"]) == 0
    return dict(theta_star=theta_star, c_star=c_star, retirement=32.0,
                half_capture_assignment=dict(mean_ai=mean_ai, mixed_qualified=m,
                    uniform_practice=uniform_practice, uniform_qualified=0.0),
                extinction=extinction, straddling_delay=4.8,
                quadrature_comparisons=405, max_abs_stock_error=max_error,
                finite_difference_regimes=5, exposure=exposure, status="passed")


def main():
    checks = validate()
    # Figure 1: deterministic cohort paths, all grid points. The left axis uses
    # each scenario's own pre-change stock. The right uses the actual ratio of
    # marginal products in the fixed units of the illustration. The supplemental
    # plot divides that ratio by its own pre-change level.
    from scipy.optimize import brentq
    from matplotlib.ticker import NullLocator, FixedLocator, FuncFormatter
    g0 = (1-P["theta0"])*P["LG"] + P["theta0"]*P["K"]
    g1 = (1-P["theta1"])*P["LG"] + P["theta1"]*P["K"]
    root = brentq(lambda t: wage_ratio(g1, stock(t))-1, 0, checks["retirement"])
    assert abs(wage_ratio(g1, quadrature_stock(root))-1)<1e-9
    assert 30.525 < root < 30.526
    checks["hard_pay_parity_year"] = root
    time = np.unique(np.r_[np.linspace(0,42,841), root, 32, 36.8,
                           36.8 - np.geomspace(1e-3,1.0,80)])
    scenarios = [
        ("Hard promotion", False, 0.0, CATEGORICAL[0], "-"),
        ("Graded promotion", True, 0.0, CATEGORICAL[1], (0,(4,1.6))),
        ("Hard + AI learning", False, 0.4, CATEGORICAL[2], (0,(4,1.3,1,1.3))),
    ]
    data, paths = [], []
    for label, smooth, chi, color, style in scenarios:
        v = np.array([stock(float(t),smooth,chi) for t in time])
        if not smooth and chi==0:
            v[time>=checks["extinction"]]=0.0
        init=v[0]
        r0=wage_ratio(g0,init)
        R=np.array([wage_ratio(g1,amt) for amt in v])
        if smooth or chi>0:
            assert np.max(R)<1
        else:
            assert np.all(R[time<root]<1)
            assert np.all(R[(time>root)&(v>0)]>1)
        assert np.array_equal(np.isfinite(R),v>0)
        paths.append((label,color,style,v/init,R,R/r0))
        for t,amt,pay in zip(time,v,R):
            data.append([label,chi,t,amt,amt/init,pay/r0 if amt>0 else "",
                         pay if amt>0 else "", r0])

    # Figure 1 compares the two quantities. Figure 2 uses the same complete
    # positive-stock rows and each scenario's own pre-change denominator.
    for scaled in (False, True):
        if scaled:
            fig, right = plt.subplots(figsize=(5.25, 2.95))
            fig.subplots_adjust(left=.14, right=.98, bottom=.16, top=.80)
            axes = [right]
        else:
            fig, axes = plt.subplots(1, 2, figsize=(5.25, 3.48))
            fig.subplots_adjust(left=.10, right=.982, bottom=.14, top=.756, wspace=.35)
            left, right = axes
            for ax, title in zip(axes, ["a   Review capacity", "b   Wage ratio"]):
                ax.set_title(title, loc="left", fontweight="bold", fontsize=9, pad=8)
        for ax in axes:
            ax.set(xlim=(0,42),xticks=[0,10,20,30,40],xlabel="Years since the change")
            ax.grid(axis="y",linewidth=.45,color="#DFE3E6")
            ax.set_axisbelow(True)
            for t in (32,36.8):
                ax.axvline(t,color=GREY,lw=.7,ls=(0,(2,2)),zorder=1)
            ax.tick_params(length=2.7)
        for label,color,style,v,pay,rel in paths:
            if not scaled:
                left.plot(time,v,ls=style,color=color,lw=1.65,label=label)
            right.plot(time,rel if scaled else pay,ls=style,color=color,lw=1.65,label=label)
        right.set_yscale("log")
        right.yaxis.set_minor_locator(NullLocator())
        if scaled:
            right.set_ylabel("Multiple of initial wage ratio (log)")
            right.set_ylim(.85,4e7)
            right.set_yticks([1,10,100,1000,10000,100000,1000000,10000000])
            right.annotate("Year 32    45.3×",xy=(32,paths[0][-1][np.where(time==32)[0][0]]),xytext=(16,950),
                           arrowprops=dict(arrowstyle="-",lw=.7,color=BLACK),color=BLACK)
            right.annotate("At the change    2.24×",xy=(0,paths[0][-1][0]),xytext=(1,55),
                           arrowprops=dict(arrowstyle="-",lw=.7,color=BLACK),color=BLACK)
            right.annotate("Last exit    Year 36.8",xy=(36.8,3e6),xytext=(12.5,1.4e6),
                           arrowprops=dict(arrowstyle="-",lw=.7,color=BLACK),color=BLACK)
            fig.legend(*right.get_legend_handles_labels(),frameon=False,loc="upper center",
                       ncol=3,bbox_to_anchor=(.53,1.0),handlelength=2.1,columnspacing=1.25,fontsize=8)
        else:
            left.plot(time,np.maximum(1-time/32,0),ls=":",color="#545454",lw=1.3,label="Original reviewers")
            left.set_ylim(-.02,1.07)
            left.set_yticks([0,.25,.5,.75,1],["0","25","50","75","100"])
            left.set_ylabel("Share of initial capacity (%)")
            right.set_ylabel("Review pay / drafting pay (log)")
            right.set_ylim(.045,1.4e6)
            right.set_yticks([.1,1,10,100,1000,10000,100000,1000000],
                             ["0.1","1","10",r"$10^2$",r"$10^3$",r"$10^4$",r"$10^5$",r"$10^6$"])
            right.axhline(1,color=BLACK,lw=.85,ls=(0,(5,2)),zorder=1.8)
            right.scatter([root],[1],s=23,facecolor="white",edgecolor=CATEGORICAL[0],lw=1.15,zorder=6)
            right.annotate("Equal pay\nYear %.2f" % root, xy=(root,1),xytext=(3.3,32),
                           fontsize=8,color=BLACK,ha="left",va="center",
                           arrowprops=dict(arrowstyle="-",color=BLACK,lw=.7,shrinkB=4))
            right.annotate("Last exit\nYear 36.8",xy=(36.8,1.3e5),xytext=(3.3,6.2e4),
                           fontsize=8, color=BLACK,va="center",arrowprops=dict(arrowstyle="-",lw=.7,color=BLACK))
            fig.legend(*left.get_legend_handles_labels(),frameon=False,loc="upper center",ncol=2,
                       bbox_to_anchor=(.5,1.01),handlelength=2.4,columnspacing=2,fontsize=8.4)
        save_cns_figure(fig,ROOT/("Revision_Normalised" if scaled else "Revision_Transition"))
        plt.close(fig)
    with (ROOT / "Revision_Transition.csv").open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle)
        writer.writerow(["scenario", "chi", "t", "V", "V_over_initial",
                         "R_over_initial_positive_stock_only", "R_positive_stock_only", "R_initial"])
        writer.writerows(data)
    checks["parameters"] = P
    checks["versions"] = dict(python=platform.python_version(),
                             numpy=np.__version__, scipy=scipy.__version__,
                             matplotlib=matplotlib.__version__)
    checks["statistics"] = {
        "kind": "deterministic model evaluation",
        "empirical_sample": None, "error_bars": None, "hypothesis_tests": None,
        "uncertainty": "Parameters are illustrative, not estimated.",
        "figure_support": "These checks do not replace the analytical proofs.",
    }
    report_dir = ROOT
    (report_dir / "Revision_NUMERICAL_CHECKS.json").write_text(
        json.dumps(checks, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(checks))


if __name__ == "__main__":
    main()
