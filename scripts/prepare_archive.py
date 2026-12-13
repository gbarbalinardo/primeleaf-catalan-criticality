"""Curate selected original numerical runs. Only this importer needs sources_*.

The compact archive is sufficient to run the figures, tests and independent
checks. Keep decimal strings for multiprecision numbers and exact fractions.
"""
from __future__ import annotations

import csv
import json
import math
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
ASTRA = ROOT / "sources_astra"
NEON = ROOT / "sources_neon"
GERMS = ("sigma_star", "s1_Re_gt_1", "s1_crit_strip")


def neon(name):
    return json.loads((NEON / (name + "_data.json")).read_text())


def read_csv(name):
    with (ASTRA / name).open(newline="") as f:
        return list(csv.DictReader(f))


def table(name, rows):
    rows = list(rows)
    with (DATA / (name + ".csv")).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"{name}.csv  {len(rows)} rows")


def save(name, obj):
    (DATA / (name + ".json")).write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n")
    print(f"{name}.json")


def fixed_species(k):
    """Entropy chain rule for one marked leaf and for balanced binary colors."""
    c = [0] + [math.comb(2*j-2, j-1)//j for j in range(1, k+1)]
    weights = [c[j]*c[k-j]/c[k] for j in range(1, k)]
    bos = math.fsum(-w*math.log(w) for w in weights)
    sf = bos + math.fsum(w*math.log(math.comb(k, j)) for j, w in enumerate(weights, 1))

    def mixed(m):
        correction = []
        for j, w in enumerate(weights, 1):
            denom = math.comb(k, j)
            for i in range(max(0, j-k+m), min(j, m)+1):
                p = math.comb(m, i)*math.comb(k-m, j-i)/denom
                correction.append(-w*p*math.log(p))
        return bos + math.fsum(correction)

    return dict(k=k, bos=bos, squarefree=sf, one_marked=mixed(1), balanced=mixed(k//2))


def entanglement():
    raw = neon("pillar2")
    rows = {int(r["k"]): r for r in read_csv("entropy.csv")}
    for r in raw["rows"]:
        k = r["k"]
        row = rows.setdefault(k, dict(k=k, bos=r["S_bos"], squarefree=r["S_sf"]))
        for a, b in (("bos", "S_bos"), ("squarefree", "S_sf")):
            assert mp.almosteq(mp.mpf(row[a]), mp.mpf(r[b]), rel_eps=mp.mpf("1e-28"))
    table("entanglement", (rows[k] for k in sorted(rows)))
    sizes = list(range(2, 34, 2)) + list(range(36, 65, 4)) + list(range(72, 129, 8))
    table("fixed_species", (fixed_species(k) for k in sizes))
    _, b, c = (ASTRA / "entropy.log").read_text().splitlines()[3].split()
    assert abs(mp.mpf(b) + 2*mp.mpf(raw["C_inner"]) - mp.mpf(c)) < 1e-37
    return dict(B=b, C_sf=c, C_inner=raw["C_inner"], bos_deficit=raw["c1_bos_3sqrtpi"],
                sf_subleading=mp.nstr(-11*mp.sqrt(mp.pi)/8, 40))


def ipl(max_k):
    """Exact Catalan totals of depth, squared depth and Dirichlet energy."""
    c, first, second, energy = [0, 1], [0, 0], [0, 0], [0, 0]
    for k in range(2, max_k+1):
        # IPL at the root is the sum of both subtree IPLs plus k.
        c.append(sum(c[a]*c[k-a] for a in range(1, k)))
        total = 2*sum(first[a]*c[k-a] for a in range(1, k))
        first.append(total + k*c[k])
        second.append(k*k*c[k] + 2*k*total + 2*sum(
            second[a]*c[k-a] + first[a]*first[k-a] for a in range(1, k)))
        # Each root edge ((a,b),d) <-> (a,(b,d)) is counted once.
        root = sum(c[a]*c[k-a-d]*c[d]*(a-d)**2
                   for a in range(1, k-1) for d in range(1, k-a))
        energy.append(root + 2*sum(energy[a]*c[k-a] for a in range(1, k)))
        if k >= 4:
            yield energy[k]*c[k]/(c[k]*second[k]-first[k]**2)


def spectra():
    raw = neon("pillar1")["spectra"]
    deep = neon("pillar1_deep")
    for lam, row in deep["k14"].items():
        raw[lam]["14"] = row
    gaps, certs = [], []
    for lam, spectra_at_lam in raw.items():
        certificates = read_csv(f"isolated_{float(lam):g}.csv")
        certs.extend(certificates)
        even = {r["k"]: r for r in certificates if r["parity"] == "1"}
        for k, row in sorted(spectra_at_lam.items(), key=lambda item: int(item[0])):
            if int(k) < 4:
                continue
            gap = row["evals"][0]
            if k in even:
                assert abs(gap-float(even[k]["gap"])) < 1e-12
            gaps.append({"k": k, "lambda": lam, "dim": row["N"], "gap": gap,
                         "E2": row["evals"][1], "res_max": row["res_max"]})
    table("spectral_gaps", gaps)
    table("schur_certificates", certs)
    independent = {r["k"]: r for r in read_csv("quotient.csv")}
    rayleigh = dict(zip(range(4, 23), ipl(22)))
    for r in deep["ipl_rayleigh"]:
        assert abs(rayleigh[r["k"]]-r["R_ipl"]) < 1e-11
    bush = []
    for k, row in deep["bush_H_inf_to_k22"].items():
        gap = row["evals"][0]
        if k in independent:
            assert abs(gap-float(independent[k]["gap"])) < 1e-12
        bush.append(dict(k=k, dim=row["W"], gap=gap,
                         E2=row["evals"][1] if len(row["evals"]) > 1 else "",
                         res_max=row["res_max"], R_ipl=rayleigh[int(k)]))
    table("bush_gaps", bush)


def continuation():
    curves = []
    for name, trace in neon("pillar3")["traces"].items():
        _, re, im, _ = trace["curve_end"]["nearest_singularity"]
        numerical = trace["curve_sample"]
        # Neon records the final mesh point a second time at termination.
        if numerical[-1] == numerical[-2]:
            numerical = numerical[:-1]
        samples = numerical
        arb = name in GERMS[1:]
        if arb:
            i = GERMS.index(name)
            samples = [[float(r[key]) for key in ("target", "re", "im")]
                       for r in read_csv(f"arc{i}.csv")]
        endpoint = 0 if not im else int(trace["curve_end"]["nearest_singularity"][0][4:].split("/")[0])
        arc = dict(germ=name, arb=arb, rho_index=endpoint, endpoint=[re, im],
                   samples=samples, trace_end=trace["curve_end"])
        if arb:
            arc["independent_trace"] = numerical
        if name not in GERMS:
            arc["numerical_poles"] = trace["pole_families"]
        curves.append(arc)
    save("branch_cuts", curves)
    for name, prefix, indices in (("arb_covers", "cover", (1, 2)),
                                  ("laguerre_poles", "poles", (0, 1, 2)),
                                  ("airy_scaling", "airy", (0, 1, 2))):
        table(name, (dict(germ=GERMS[i], **r) for i in indices
                     for r in read_csv(f"{prefix}{i}.csv")))

    # Keep both Bessel grids so the numerical truncation check can be repeated.
    rows = []
    for line in (ASTRA / "density.log").read_text().splitlines():
        s, radius, cutoff, order, *rest = line.split()
        values = rest[5:10]
        assert rest[4] == "vertical" and rest[10] == "limit"
        rows.append(dict(sigma=s, radius=radius, cutoff=cutoff, order=order, real_arc=rest[3],
                         **{f"D{n}_normalized": d for n, d in zip((10, 20, 40, 100, 1000), values)},
                         kappa=rest[11], d_quarter=rest[13]))
    table("bessel_reference", rows)


def main():
    mp.mp.dps = 60
    DATA.mkdir(exist_ok=True)
    constants = entanglement()
    spectra()
    continuation()
    shift, loop = neon("pillar4"), neon("stokes_and_laguerre")
    constants.update(sigma_star=shift["sigma_star"], q_star=shift["A_star"],
                     q_crit_re="0.05381587243124256629886308330626683517",
                     q_crit_im="-0.2855722845248971324493076206916007515",
                     c_A=shift["c_airy"], a1=mp.nstr(mp.airyaizero(1), 36),
                     minus_U1=shift["U1_0_exact"].lstrip("-"), loop_correction="0.8",
                     C_IPL=loop["C_IPL"], laguerre_c_23=loop["laguerre_c_23"],
                     laguerre_c_43=loop["laguerre_c_43"])
    save("constants", constants)
    loop_fold = [dict(N=int(n), scaled=u, correction=c)
                 for key, n, u, c, *_ in (line.split() for line in
                 (ASTRA / "diagnostics.log").read_text().splitlines() if line.startswith("loop "))]
    save("airy", dict(z=1e-4, N=200, collapse=shift["universal_collapse"], loop_fold=loop_fold,
                      real_sweep=shift["real_z_sweep"], front=shift["blowup_front"],
                      stokes_z=.005, stokes=loop["stokes_rotation_s1_crit"],
                      laguerre_edge=loop["laguerre_edge_check"]))


if __name__ == "__main__":
    main()
