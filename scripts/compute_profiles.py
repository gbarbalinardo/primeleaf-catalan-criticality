"""Recompute the Bessel, onset and complex-ray grids without any raw run files.

Requires scipy and python-flint in addition to the plotting dependencies.
These are numerical quadratures and backward iterations, not interval proofs.
"""
from __future__ import annotations

import csv
from functools import lru_cache
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import j0, j1, roots_legendre

DATA = Path(__file__).resolve().parents[1] / "data"
ORDERS = (10, 20, 40, 100, 1000)


def write_rows(name, rows):
    rows = list(rows)
    with (DATA / name).open("w", newline="") as f:
        out = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        out.writeheader()
        out.writerows(rows)
    print(f"{name}  {len(rows)} rows", flush=True)


@lru_cache(None)
def targets(n, edge_only=False):
    k = np.arange(1, n, dtype=float)
    select = dict(select="i", select_range=(n-2, n-2)) if edge_only else {}
    roots = eigh_tridiagonal(2*k, np.sqrt(k[1:]*k[:-1]), eigvals_only=True, **select)
    return n / roots[::-1]


def onset():
    """Smallest N >= 2 with a target strictly below P(sigma)."""
    n = 2
    for sigma in sorted(set(range(130, 241, 2)) | set(range(241, 259))):
        p = float(mp.primezeta(sigma/100))
        while targets(n, True)[0] >= p:
            n += 1
        yield dict(sigma=sigma/100, P=p, N_c=n,
                   P_previous=targets(n-1, True)[0] if n > 2 else "",
                   P_min=targets(n, True)[0])


def primes_up_to(x):
    mask = np.ones(x+1, dtype=bool)
    mask[:2] = False
    for p in range(2, int(x**.5)+1):
        if mask[p]:
            mask[p*p::p] = False
    return np.flatnonzero(mask).astype(float)


def bessel(sigma, radius=2200, cutoff=16000, order=14):
    """Composite Gauss-Legendre inversion, with a variance-matched prime tail."""
    primes = primes_up_to(cutoff)
    with mp.workdps(30):
        s = mp.mpf(str(sigma))
        p = float(mp.primezeta(s))
        moment = float(mp.primezeta(2*s))
        log_moment = -float(mp.diff(mp.primezeta, 2*s))
    weights = primes**(-sigma)
    squares = weights.astype(np.longdouble)**2
    v = float(moment - squares.sum())
    ell = float(log_moment - (squares*np.log(primes)).sum())

    nodes, w = roots_legendre(order)
    u = (np.arange(2, radius, 4)[:, None] + 2*nodes).ravel()
    product, deriv = np.ones_like(u), np.zeros_like(u)
    for prime, b in zip(primes, weights):
        factor = j0(b*u)
        deriv = deriv*factor + np.log(prime)*b*j1(b*u)*product
        product *= factor
    kernel = ((deriv + product*ell*u/2) * np.exp(-v*u*u/4)
              * np.tile(2*w, radius//4) / (2*np.pi))

    def density(t):
        return (j0(np.outer(t, u))*kernel).sum(axis=1)

    row = dict(sigma=sigma, P=p)
    for n in ORDERS:
        t = targets(n)
        row[f"D{n}_normalized"] = density(t[t < p]).sum() / (n-1)
    # p' = 1/4 + r^2 removes the Marchenko-Pastur edge singularity.
    nodes, w = roots_legendre(320)
    m = np.sqrt(p-.25)
    r = (nodes+1)*m/2
    t = .25 + r*r
    row["kappa"] = np.sum(w*m*r*r/(np.pi*t*t)*density(t))
    row["d_quarter"] = density([.25])[0]
    return row


def stokes():
    """Sample P by the Möbius formula on a circle and iterate G on two rays."""
    from flint import acb, ctx, fmpz

    ctx.dps = 32
    mobius = [(k, int(fmpz(k).moebius_mu())) for k in range(1, 140)]
    s0 = .75387614326377683 + 7.766682055872105j
    z = .005

    def prime(s):
        return complex(sum((acb(s)*k).zeta().log()*mu/k for k, mu in mobius if mu))

    # At these heights the principal logs continue the germ from the right.
    # Cauchy coefficients avoid a separate zeta evaluation at every mesh site.
    center, radius = s0+.30, .54
    phases = np.exp(2j*np.pi*np.arange(192)/192)
    samples = [prime(center+radius*u) for u in phases]
    coef = (np.fft.fft(samples)/len(samples))[:96]
    poly = np.polynomial.Polynomial(coef)
    q = -poly.deriv()(-.30/radius)/radius
    assert abs(q-(.053815872431242566-.28557228452489713j)) < 2e-13
    phi = np.angle(q)
    grid = np.arange(0, 261)/100
    shifts = grid[:, None] * z**(2/3) / abs(q)**(1/3) * np.exp(
        1j*(np.pi-phi/np.array([3., 1.])))
    values = np.zeros_like(shifts)
    for j in range(120, -1, -1):
        p = poly((shifts+j*z-.30)/radius)
        if j in (0, 60, 120):
            for i in (0, 215, 250, 260):
                for ray in (0, 1):
                    assert abs(p[i, ray]-prime(s0+shifts[i, ray]+j*z)) < 2e-14
        values = p + values**2
    for r, (red, loop) in zip(grid, values):
        yield dict(abs_X=r, z=z, redshift_abs_G=abs(red), laguerre_abs_G=abs(loop))


if __name__ == "__main__":
    DATA.mkdir(exist_ok=True)
    write_rows("stokes_rays.csv", stokes())
    write_rows("onset.csv", onset())
    write_rows("bessel_density.csv", (bessel(i/100) for i in range(130, 236, 5)))
