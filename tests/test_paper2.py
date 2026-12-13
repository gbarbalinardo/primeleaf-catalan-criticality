"""Fast, offline numerical checks. Full proof replays live in scripts/verify_*.py."""
import csv
import json
import math
import re
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
GERMS = ("sigma_star", "s1_Re_gt_1", "s1_crit_strip")


def read_csv(name):
    with (DATA / (name + ".csv")).open(newline="") as f:
        return list(csv.DictReader(f))


def read_json(name):
    return json.loads((DATA / (name + ".json")).read_text())


C = read_json("constants")
AIRY = read_json("airy")


def test_entropy_asymptotics_from_unfitted_data():
    """Extrapolate independently without fixing any leading coefficient."""
    with mp.workdps(75):
        data = {int(r["k"]): r for r in read_csv("entanglement")}
        assert max(data) == 100000
        sizes = range(34, 65, 2)
        matrix = mp.matrix([[mp.mpf(k)**(-i) for i in range(16)] for k in sizes])
        bos = mp.lu_solve(matrix, mp.matrix([mp.mpf(data[k*k]["bos"]) for k in sizes]))
        sf = mp.lu_solve(matrix, mp.matrix([mp.mpf(data[k*k]["squarefree"])/k for k in sizes]))
        b, c = mp.mpf(C["B"]), mp.mpf(C["C_sf"])
        assert abs(b+2*mp.mpf(C["C_inner"])-c) < 1e-37
        assert abs(b-bos[0]) < 1e-25 and abs(c-sf[1]) < 1e-22
        assert abs(sf[0]-mp.sqrt(mp.pi)) < 1e-25
        assert abs(bos[1]+3*mp.sqrt(mp.pi)) < 1e-22
        assert abs(sf[2]+11*mp.sqrt(mp.pi)/8) < 1e-20
        assert abs(mp.mpf(C["bos_deficit"])+bos[1]) < 1e-22
        assert abs(mp.mpf(C["sf_subleading"])-sf[2]) < 1e-20


def test_fixed_species_chain_rule():
    for r in read_csv("fixed_species"):
        k = int(r["k"])
        catalan = [0]+[math.comb(2*i-2, i-1)//i for i in range(1, k+1)]
        p = [catalan[j]*catalan[k-j]/catalan[k] for j in range(1, k)]
        assert math.fsum(p) == pytest.approx(1, abs=2e-15)
        bos = -math.fsum(q*math.log(q) for q in p)
        marked = bos-2*math.fsum(q*(j/k)*math.log(j/k) for j, q in enumerate(p, 1))
        sf = bos+math.fsum(q*math.log(math.comb(k, j)) for j, q in enumerate(p, 1))
        assert float(r["bos"]) == pytest.approx(bos, abs=1e-13)
        assert float(r["one_marked"]) == pytest.approx(marked, abs=1e-13)
        assert float(r["squarefree"]) == pytest.approx(sf, abs=1e-13)
        assert marked-1e-14 <= float(r["balanced"]) <= sf+1e-14
        if k == 4:
            # Split masses 2/5, 1/5, 2/5. Middle split has weights 1:4:1.
            expected = bos+.8*math.log(2)+.2*(math.log(6)-2/3*math.log(4))
            assert abs(float(r["balanced"])-expected) < 1e-14


def test_fiber_bounds_and_dimensions():
    with mp.workdps(40):
        bound = mp.sqrt(mp.pi)/4 / (mp.mpf(10)/3-mp.pi)
        assert abs(mp.mpf(C["C_IPL"])-bound) < 1e-23
        assert round(float(bound), 8) == 2.31100392
    bush = {int(r["k"]): r for r in read_csv("bush_gaps")}
    assert sorted(bush) == list(range(4, 23))
    counts = [0, 1]
    for k in range(2, 23):
        pairs = sum(counts[i]*counts[k-i] for i in range(1, k))
        counts.append((pairs + (0 if k%2 else counts[k//2]))//2)
        if k >= 4:
            assert counts[k] == int(bush[k]["dim"])
            assert float(bush[k]["gap"]) <= float(bush[k]["R_ipl"])+1e-13
            assert float(bush[k]["res_max"]) < 1e-9
    assert counts[22] == 1563372
    assert float(bush[22]["E2"])/float(bush[22]["gap"]) == pytest.approx(1.681, abs=.0005)
    gaps = {(int(r["k"]), float(r["lambda"])): r for r in read_csv("spectral_gaps")}
    for k in range(4, 15):
        pure, full = (float(gaps[k, lam]["gap"]) for lam in (0, 1))
        delta = float(bush[k]["gap"])
        assert max(pure, delta/(3+delta/2)) <= full <= delta
    for (k, lam), row in gaps.items():
        assert int(row["dim"]) == math.comb(2*k-2, k-1)//k
        assert float(row["res_max"]) < 1e-9
    assert int(gaps[14, 1]["dim"]) == 742900


@pytest.mark.parametrize("lam", ["0.0", "0.1", "0.5", "1.0", "2.0", "5.0"])
def test_schur_isolators(lam):
    """Audit the induction and exact fractions. verify_schur.py rebuilds the witnesses."""
    certs = [r for r in read_csv("schur_certificates") if r["lambda"] == lam]
    gaps = {int(r["k"]): float(r["gap"]) for r in read_csv("spectral_gaps") if r["lambda"] == lam}
    pure = Fraction(lam) == 0
    previous = 2000*(1+Fraction(lam))
    tol = Fraction(1, 10**35)
    assert len(certs) == (18 if pure else 9)
    for k in range(4, 13):
        cert = [r for r in certs if int(r["k"]) == k]
        assert {int(r["parity"]) for r in cert} == ({1, -1} if pure else {1})
        centers = []
        for r in cert:
            a = Fraction(int(r["numer"]), int(r["denom"]))
            t = int(r["threshold_milli"])
            assert int(r["prev_lower_milli"]) == previous > t
            assert tol < a and a+tol < Fraction(t, 1000)
            assert 0 <= Fraction(r["residual"]) < tol
            assert abs(Fraction(r["gap"])-a) < Fraction(1, 10**39)
            assert int(r["positive"]) == k-3-int(pure)
            assert int(r["QR_squared_bound"]) > 0
            assert abs(float(a)-gaps[k]) < 1e-12
            centers.append(a)
        assert max(centers)-min(centers) < 2*tol
        previous = min(previous, math.floor(1000*(min(centers)-tol)))


def test_branch_endpoints_and_cover_geometry():
    curves = read_json("branch_cuts")
    assert sorted(r["rho_index"] for r in curves) == [0, 1, 2, 5, 9, 12]
    covers = read_csv("arb_covers")
    assert len(covers) == 1769
    for arc in curves:
        n = arc["rho_index"]
        p, x, y = np.array(arc["samples"]).T
        assert p[0] == .25 and np.all(np.diff(p) > 0)
        end = complex(*arc["endpoint"])
        assert abs(complex(x[-1], y[-1])-end) < .004
        if n:
            assert x[0] > .5 > x[-1] and end.real == .25
            assert abs(mp.zeta(2*end)) < 1e-12
        else:
            assert end == 1 and np.all(y == 0)
        assert arc["arb"] == (n in (1, 2))
        if not arc["arb"]:
            continue
        selected = [r for r in covers if r["germ"] == arc["germ"]]
        assert len(selected) == {1: 1388, 2: 381}[n]
        l, r, center, radius, lower = np.array([
            [float(row[key]) for key in ("left", "right", "center_y", "radius_y", "min_real_deriv")]
            for row in selected]).T
        assert (l < r).all() and (radius > 0).all()
        assert (r[:-1] == l[1:]).all()
        assert (abs(np.diff(center)) < radius[:-1]+radius[1:]).all()
        assert min(lower) > {1: .0473, 2: .1561}[n]
        for point in (end, complex(x[0], y[0])):
            assert np.any((l < point.real) & (point.real < r) & (abs(center-point.imag) < radius))


def jacobi_targets(n):
    j = np.arange(1, n, dtype=float)
    off = np.diag(np.sqrt(j[:-1]*j[1:]), 1)
    return n/np.linalg.eigvalsh(np.diag(2*j)+off+off.T)[::-1]


def test_all_222_laguerre_poles():
    rows = read_csv("laguerre_poles")
    assert len(rows) == 222 and max(float(r["resid"]) for r in rows) < 8e-30
    for n in (2, 3, 5, 10, 20, 40):
        targets = jacobi_targets(n)
        for germ in GERMS:
            family = [r for r in rows if r["germ"] == germ and int(r["N"]) == n]
            assert [int(r["j_from_edge"]) for r in family] == list(range(1, n))
            np.testing.assert_allclose([float(r["P"]) for r in family], targets, rtol=1e-12)
            assert all(Fraction(r["offset_re"]) > 0 for r in family)
    assert min(Fraction(r["offset_re"]) for r in rows) < Fraction(1, 10**378)


@pytest.mark.parametrize("sigma,limit", [(1.3, .0221909766644953), (1.6, .01263337138998034),
                                         (2., .0040890213782262), (2.3, .00065553163220225)])
def test_vertical_bessel_convergence(sigma, limit):
    pair = [r for r in read_csv("bessel_reference") if float(r["sigma"]) == sigma]
    assert len(pair) == 2 and abs(float(pair[0]["kappa"])-limit) < 2.1e-11
    grid = next(r for r in read_csv("bessel_density") if float(r["sigma"]) == sigma)
    assert abs(float(grid["kappa"])-limit) < 1e-14
    estimates = []
    for n in (10, 20, 40, 100, 1000):
        key = f"D{n}_normalized"
        assert abs(float(grid[key])-float(pair[1][key])) < 1e-14
        estimates.append(float(grid[key]))
    assert 0 <= estimates[0] and np.all(np.diff(estimates+[limit]) > 0)
    assert limit-estimates[-1] < 1.5e-5


def test_onset_brackets():
    grid = read_csv("onset")
    assert int(grid[-1]["N_c"]) == 888
    for row in grid:
        n, p = int(row["N_c"]), float(row["P"])
        assert float(row["P_min"]) < p
        if n > 2:
            assert p <= float(row["P_previous"])
        if n <= 20:
            assert jacobi_targets(n)[0] < p
            assert n == 2 or jacobi_targets(n-1)[0] >= p


def test_airy_constants_by_quadrature():
    with mp.workdps(30):
        ca = -mp.root(3, 3)*mp.gamma(mp.mpf(2)/3)/mp.gamma(mp.mpf(1)/3)
        assert abs(ca-mp.mpf(C["c_A"])) < 1e-28
        assert abs(mp.airyai(mp.mpf(C["a1"]))) < 1e-28
    nodes, weights = np.polynomial.legendre.leggauss(64)
    t = (nodes+1)*6
    ai = np.array([float(mp.airyai(v)) for v in t])
    u = -np.array([float(mp.airyai(v, 1)) for v in t])/ai
    measure = 6*weights*(ai/float(mp.airyai(0)))**2
    shift = np.sum(measure*(.5+u*(u*u-t)))
    loop = 4*np.sum(measure*t*t)
    assert abs(shift-float(C["minus_U1"])) < 1e-13
    assert abs(shift*float(C["q_star"])**(1/3)-.3000150984403855) < 1e-13
    assert abs(loop-4/5) < 1e-13 and Fraction(C["loop_correction"]) == Fraction(4, 5)


def test_airy_collapse_and_corrections():
    assert AIRY["N"] == 200 and AIRY["z"] == 1e-4
    for r in AIRY["collapse"]:
        x = r["X"]
        u = -float(mp.airyai(x, 1)/mp.airyai(x))
        assert abs(r["U_airy"]-u) < 1e-13
        assert abs(r["U_redshift"]-u) < .035
        assert abs(r["U_loop"]-u) < .087
    loop = AIRY["loop_fold"]
    corrections = [float(r["correction"]) for r in loop]
    assert np.all(np.diff(corrections+[.8]) > 0) and corrections[-1] > .79989
    tab = read_csv("airy_scaling")
    assert len(tab) == 144
    for germ in GERMS:
        seq = [r for r in tab if r["germ"] == germ and r["t"] == "0"]
        assert len(seq) == 16 and float(seq[-1]["bound_tail_diam"]) < 1.3e-34
        errors = [abs(complex(float(r["scaled_re"]), float(r["scaled_im"]))-float(C["c_A"]))
                  for r in seq]
        assert np.all(np.diff(errors) < 0)
    assert max(float(r["taylor_point_err"]) for r in tab) < 1e-36


def test_stokes_rotation_and_front():
    s = AIRY["stokes"]
    q = complex(float(C["q_crit_re"]), float(C["q_crit_im"]))
    phi = math.degrees(np.angle(q))
    assert abs(phi-s["phi_deg"]) < 1e-7
    assert abs(s["redshift_angle_deg"]-s["loop_angle_deg"]-2*phi/3) < 1e-7
    rays = {float(r["abs_X"]): r for r in read_csv("stokes_rays")}
    for point in s["points"]:
        radius = point["abs_ds"]*abs(q)**(1/3)/AIRY["stokes_z"]**(2/3)
        field = "laguerre_abs_G" if "loop" in point["label"] else "redshift_abs_G"
        assert float(rays[round(radius, 2)][field]) == pytest.approx(point["abs_G"], rel=2e-9)
    assert float(rays[2.6]["redshift_abs_G"]) > 20 and float(rays[2.6]["laguerre_abs_G"]) < .54
    for r in AIRY["front"]:
        pred = float(C["a1"])*float(C["q_star"])**(-1/3)*r["z"]**(2/3)
        assert abs(r["x_cross_G1"]/pred-r["ratio"]) < 1e-14
    ratios = [r["ratio"] for r in AIRY["front"]]
    assert np.all(np.diff(ratios+[1]) > 0) and ratios[-1] > .986


@pytest.mark.parametrize("stem", ["fig1_entanglement", "fig2_fiber_dynamics",
                                  "fig3_branch_cuts_poles", "fig4_airy_unification"])
def test_single_page_vector_figure(stem):
    pdf = (ROOT / "paper" / "figures" / (stem+".pdf")).read_bytes()
    assert pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF")
    assert len(re.findall(rb"/Type\s*/Page\b", pdf)) == 1
    assert b"/FontFile2" in pdf and b"/Subtype /Image" not in pdf


def test_recompute_bessel_inversion_without_scipy():
    """Angular averages for J0,J1 and a short independent quadrature at sigma=1.3."""
    sigma = 1.3
    nodes, weights = np.polynomial.legendre.leggauss(10)
    u = (np.arange(2, 120, 4)[:, None]+2*nodes).ravel()
    w = np.tile(2*weights, 30)
    t = np.cos(np.pi*(np.arange(96)+.5)/96)
    prod, deriv = np.ones_like(u), np.zeros_like(u)
    variance = float(mp.primezeta(2*sigma))
    log_moment = -float(mp.diff(mp.primezeta, 2*sigma))
    for p in range(2, 250):
        if any(p % i == 0 for i in range(2, math.isqrt(p)+1)):
            continue
        b = p**(-sigma)
        variance -= b*b
        log_moment -= np.log(p)*b*b
        x = b*u[:, None]*t
        j0 = np.cos(x).mean(axis=1)
        j1 = (t*np.sin(x)).mean(axis=1)
        deriv = deriv*j0 + np.log(p)*b*j1*prod
        prod *= j0
    kernel = (deriv+prod*log_moment*u/2)*np.exp(-variance*u*u/4)*w/(2*np.pi)

    def density(targets):
        return np.array([np.sum(np.cos(u[:, None]*t*y).mean(axis=1)*kernel) for y in targets])

    p_max = float(mp.primezeta(sigma))
    m = np.sqrt(p_max-.25)
    x, weights = np.polynomial.legendre.leggauss(48)
    r = (x+1)*m/2
    p = .25+r*r
    limit = np.sum(weights*m*r*r/(np.pi*p*p)*density(p))
    ref = read_csv("bessel_density")[0]
    assert abs(limit-float(ref["kappa"])) < 2e-10
    for n in (10, 20, 40):
        nodes = jacobi_targets(n)
        estimate = density(nodes[nodes < p_max]).sum()/(n-1)
        assert abs(estimate-float(ref[f"D{n}_normalized"])) < 2e-10


def test_recompute_both_airy_profiles():
    """Direct backward iteration and the two Laguerre recurrences on the figure grid."""
    fold, q = float(C["sigma_star"]), float(C["q_star"])
    assert abs(float(mp.primezeta(fold))-.25) < 1e-14
    assert abs(float(mp.diff(mp.primezeta, fold))+q) < 1e-14
    z, n = AIRY["z"], AIRY["N"]
    eps, eta = (q*z)**(1/3), (16*n)**(-1/3)
    grid = AIRY["collapse"]
    x = np.array([r["X"] for r in grid])

    def prime_zeta(dx):
        return np.array([float(mp.primezeta(fold+d)) for d in dx])

    poly = np.polynomial.Chebyshev.interpolate(prime_zeta, 12, domain=[-.05, .18])
    g = np.zeros_like(x)
    for p in poly(x*eps**2/q + np.arange(1500, -1, -1)[:, None]*z):
        g = g*g+p
    p = poly(x*eta**2/q)

    def laguerre(alpha):
        before, current = 0, 1
        for j in range(1, n):
            before, current = current, ((2*j-1+alpha-n/p)*current-(j-1+alpha)*before)/j
        return current

    loop = p*laguerre(0)/laguerre(1)
    np.testing.assert_allclose((.5-g)/eps, [r["U_redshift"] for r in grid], rtol=0, atol=1e-10)
    np.testing.assert_allclose((.5-loop)/eta, [r["U_loop"] for r in grid], rtol=0, atol=1e-10)


def test_q_log_jp1_constant():
    """Verify sum_{j>=1} q_j log(j+1) = 0.8007011217749438... via Hurwitz subtraction and exact integral."""
    with mp.workdps(35):
        c = mp.mpf(1) / (4 * mp.sqrt(mp.pi))
        M = 1000
        q = mp.mpf(1) / 4
        s_main = mp.mpf(0)
        for j in range(1, M + 1):
            if j > 1:
                q *= mp.mpf(2 * j - 3) / (2 * j)
            jm = mp.mpf(j)
            # q_j = c * j^{-3/2} * (1 + 3/(8j) + 25/(128 j^2) + O(j^{-3}))
            # log(j+1) = log j + 1/j - 1/(2 j^2) + O(j^{-3})
            asym = c * (
                jm**(-mp.mpf(3)/2) * mp.log(jm)
                + mp.mpf(3)/8 * jm**(-mp.mpf(5)/2) * mp.log(jm)
                + jm**(-mp.mpf(5)/2)
                + mp.mpf(25)/128 * jm**(-mp.mpf(7)/2) * mp.log(jm)
                - mp.mpf(1)/8 * jm**(-mp.mpf(7)/2)
            )
            s_main += q * mp.log(jm + 1) - asym
        exact = (
            s_main
            - c * mp.diff(mp.zeta, mp.mpf(3)/2)
            - mp.mpf(3)/8 * c * mp.diff(mp.zeta, mp.mpf(5)/2)
            + c * mp.zeta(mp.mpf(5)/2)
            - mp.mpf(25)/128 * c * mp.diff(mp.zeta, mp.mpf(7)/2)
            - mp.mpf(1)/8 * c * mp.zeta(mp.mpf(7)/2)
        )
        assert abs(exact - mp.mpf("0.8007011217749438")) < mp.mpf("2e-12")
        # Independent exact integral identity:
        # sum_{j>=1} q_j log(j+1) = int_0^inf exp(-u^2) * sqrt(1 - exp(-u^2)) / u du
        integral_val = mp.quad(
            lambda u: mp.exp(-u * u) * mp.sqrt(-mp.expm1(-u * u)) / u,
            [0, 1, 8],
        )
        assert abs(integral_val - mp.mpf("0.80070112177494380697")) < mp.mpf("1e-18")
        assert abs(exact - integral_val) < mp.mpf("2e-12")


def test_k5_lambda2_accidental_degeneracy():
    """Verify mirror-odd parity and exact rational nullity 2 of H_2 - 8I at k=5."""
    from fractions import Fraction

    def gen_trees(k):
        if k == 1:
            return [None]
        return [(a, b) for i in range(1, k) for a in gen_trees(i) for b in gen_trees(k - i)]

    def rotations(t):
        if t is None:
            return []
        a, b = t
        out = []
        if a is not None:
            out.append((a[0], (a[1], b)))
        if b is not None:
            out.append(((a, b[0]), b[1]))
        out.extend((u, b) for u in rotations(a))
        out.extend((a, v) for v in rotations(b))
        return out

    def swaps(t):
        if t is None:
            return []
        a, b = t
        return [(b, a)] + [(u, b) for u in swaps(a)] + [(a, v) for v in swaps(b)]

    def mirror(t):
        if t is None:
            return None
        return (mirror(t[1]), mirror(t[0]))

    trees = gen_trees(5)
    assert len(trees) == 14
    idx = {t: i for i, t in enumerate(trees)}
    H = np.zeros((14, 14), dtype=int)
    M = np.zeros((14, 14), dtype=int)
    for i, t in enumerate(trees):
        M[i, idx[mirror(t)]] = 1
        for u in rotations(t):
            H[i, i] += 1
            H[i, idx[u]] -= 1
        for u in swaps(t):
            H[i, i] += 2
            H[i, idx[u]] -= 2
    v1 = np.array([0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0])
    v2 = np.array([1, 0, -2, 2, 0, -1, -1, 1, 1, 0, -2, 2, 0, -1])
    assert np.array_equal(H @ v1, 8 * v1)
    assert np.array_equal(H @ v2, 8 * v2)
    assert np.array_equal(M @ v1, -v1)
    assert np.array_equal(M @ v2, -v2)
    # Exact rational Gaussian elimination on H - 8I confirms rank 12 (nullity 2)
    A = [[Fraction(int(H[r, c] - (8 if r == c else 0))) for c in range(14)] for r in range(14)]
    rank = 0
    for col in range(14):
        piv = next((r for r in range(rank, 14) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        for r in range(rank + 1, 14):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, 14):
                    A[r][c] -= fac * A[rank][c]
        rank += 1
    assert rank == 12


def test_laguerre_first_poles_and_diagnostics():
    """Verify archived leading-pole grid, direct P(s) checks, mixed species, and 1/K + BST fits."""
    first_rows = list(csv.DictReader((DATA / "laguerre_first_poles.csv").open()))
    assert [int(r["N"]) for r in first_rows] == list(range(2, 41)) + [1000000]
    by_n = {int(r["N"]): r for r in first_rows}
    assert abs(float(by_n[30]["real_re"]) - 2.42653557) < 1e-8
    assert abs(float(by_n[1000000]["real_re"]) - 2.59722506) < 1e-8
    for r in first_rows:
        assert float(r["real_resid"]) < 1e-34
        assert float(r["s1_gt1_resid"]) < 1e-34
        assert float(r["s1_crit_resid"]) < 1e-34
    # Direct mpmath.primezeta verification on representative real-lift rows (no flint needed)
    with mp.workdps(45):
        for n_chk in (2, 10, 30, 40, 1000000):
            s_val = mp.mpf(by_n[n_chk]["real_re"])
            p_val = mp.mpf(by_n[n_chk]["P_first"])
            assert abs(mp.primezeta(s_val) - p_val) < mp.mpf("1e-34")
        # Cross-check all 18 overlapping leading poles against data/laguerre_poles.csv
        old_rows = list(csv.DictReader((DATA / "laguerre_poles.csv").open()))
        gmap = {"sigma_star": "real", "s1_Re_gt_1": "s1_gt1", "s1_crit_strip": "s1_crit"}
        overlap_checked = 0
        for orow in old_rows:
            if int(orow["j_from_edge"]) != 1:
                continue
            b = gmap[orow["germ"]]
            nrow = by_n[int(orow["N"])]
            s_old = mp.mpc(orow["re"], orow["im"])
            s_new = mp.mpc(nrow[f"{b}_re"], "0" if b == "real" else nrow[f"{b}_im"])
            assert abs(s_old - s_new) < mp.mpf("1e-28")
            overlap_checked += 1
        assert overlap_checked == 18

    mix_rows = list(csv.DictReader((DATA / "mixed_species_diagnostics.csv").open()))
    assert len(mix_rows) == 4
    imp = [r for r in mix_rows if r["family"] == "single_impurity"][0]
    assert int(imp["k"]) == 10000 and abs(float(imp["sqrt_k_excess"]) - 1.75708413) < 1e-8
    bal = {int(r["k"]): r for r in mix_rows if r["family"] == "balanced_two_species"}
    assert abs(float(bal[8]["excess"]) - 0.828772) < 1e-6
    assert abs(float(bal[256]["excess"]) - 1.177804) < 1e-6
    assert abs(float(bal[512]["excess"]) - 1.207172) < 1e-6

    # Verify geometric midpoint 1/K fits (K = sqrt(k(k-1))) on L_alpha
    sg = list(csv.DictReader((DATA / "spectral_gaps.csv").open()))
    lam0 = {int(r["k"]): float(r["gap"]) for r in sg if float(r["lambda"]) == 0.0}
    ks = list(range(8, 13))
    xs = [1.0 / math.sqrt(k * (k - 1)) for k in ks]
    ys = [-math.log(lam0[k] / lam0[k - 1]) / math.log(k / (k - 1)) for k in ks]
    lin = (xs[-2] * ys[-1] - xs[-1] * ys[-2]) / (xs[-2] - xs[-1])
    quad = float(np.polyfit(xs, ys, 2)[2])
    assert abs(lin - 1.135355872) < 1e-6
    assert abs(quad - 1.069555411) < 1e-6

    # Verify exact finite Bulirsch-Stoer (BST) estimates reported in Section 3.3
    def bst_extrap(xs_in, ys_in, omega):
        n = len(xs_in)
        T = [list(ys_in)]
        prev = [0.0] * n
        for m in range(1, n):
            cur = []
            for i in range(n - m):
                ratio = (xs_in[i] / xs_in[i + m]) ** omega
                num = T[m - 1][i + 1] - T[m - 1][i]
                den = ratio * (1.0 - num / (T[m - 1][i + 1] - prev[i + 1])) - 1.0
                cur.append(T[m - 1][i + 1] + num / den)
            prev = T[m - 1]
            T.append(cur)
        return T[-1][0]

    bg = list(csv.DictReader((DATA / "bush_gaps.csv").open()))
    bush = {int(r["k"]): float(r["gap"]) for r in bg}
    omegas = [0.5, 0.75, 1.0, 1.25, 1.5]
    exp_l0 = [0.954, 1.001, 1.040, 1.073, 1.109]
    exp_bh = [0.819, 0.824, 0.836, 0.848, 0.861]
    ks_l0 = list(range(10, 15))
    ys_l0 = [-math.log(lam0[k] / lam0[k - 1]) / math.log(k / (k - 1)) for k in ks_l0]
    ks_bh = list(range(16, 23))
    ys_bh = [-math.log(bush[k] / bush[k - 1]) / math.log(k / (k - 1)) for k in ks_bh]
    for w, ref0, refb in zip(omegas, exp_l0, exp_bh):
        assert abs(bst_extrap([1.0 / k for k in ks_l0], ys_l0, w) - ref0) < 1e-3
        assert abs(bst_extrap([1.0 / k for k in ks_bh], ys_bh, w) - refb) < 1e-3


def test_lean_library_clean_and_audited():
    """Verify Lean 4 source files have zero sorry/admit/axiom and match the 254-theorem ledger."""
    lean_root = ROOT / "lean" / "PrimeLeaf2Lean"
    pub_count = 0
    for path in sorted(lean_root.glob("*.lean")):
        src = path.read_text()
        assert not re.search(r"\b(sorry|axiom|admit)\b", src), path.name
        pub_count += len(re.findall(r"^theorem\s+", src, re.M))
    assert pub_count == 254
    ledger = (ROOT / "lean" / "LEDGER.md").read_text()
    assert "**254**" in ledger and "9 private helper" in ledger
