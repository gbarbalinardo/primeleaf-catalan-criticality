"""Replay the interval proofs on the archived rectangles with python-flint.

Centers and radii in the CSV are binary64 values serialized in decimal.
The small positive lower bounds in the file are diagnostics. All inequalities
are computed again, including the horizontal-ray tests and both endpoints.
"""
import csv
import math
from functools import lru_cache
from pathlib import Path

from flint import acb, acb_series, arb, ctx, fmpz

COVERS = Path(__file__).resolve().parents[1] / "data" / "arb_covers.csv"
GERMS = {
    "sigma_star": ("2.5973851271346716214634326775809710840522", "0", 0),
    "s1_Re_gt_1": ("1.54427014391788698969510555993111796521",
                   "10.01224616535833934030984645583129889994", 2),
    "s1_crit_strip": ("0.75387614326377682727757944570205317238",
                      "7.76668205587210463558184952837734096624", 1),
}


@lru_cache(None)
def mobius(n):
    return int(fmpz(n).moebius_mu())


def square(r):
    return acb(arb(0, r), arb(0, r))


def evaluate(s, regular=False, bits=30):
    """Enclose P,P' or F,F' with F = zeta(2s) exp(-2R), R omitting m=2."""
    cap = math.ceil((bits+1)/float(s.real.lower()))
    assert s.real > arb(".24") and cap*s.real > bits
    # Geometric bound for both omitted Möbius tails.
    r = dr = square(arb(24)*arb(2)**(-bits))
    for m in range(1, cap+1):
        mu = mobius(m)
        if not mu:
            continue
        w = m*s
        if w.real > 6 and bits == 30:
            # For a>=6 the first two zeta derivatives are bounded by 4*2^-a.
            center = w.mid()
            err = square(4*arb(2)**(-w.real.lower())*abs(w-center))
            f = acb_series([center, 1], prec=2).zeta()
            v, d = f[0]+err, f[1]+err
        else:
            f = acb_series([w, 1], prec=2).zeta()
            v, d = f[0], f[1]
        if regular and m == 2:
            zeta, dzeta = v, 2*d
            continue
        if not v.real > 0:
            return acb("nan"), acb("nan")
        r += mu*v.log()/m
        dr += mu*d/v
    if regular:
        factor = (-2*r).exp()
        return zeta*factor, (dzeta-2*dr*zeta)*factor
    return r, dr


def germ(re, im):
    ctx.dps = 55
    c, radius = acb(re, im), arb("1e-28")
    f, d = evaluate(c, bits=135)
    region = c+square(radius)
    _, derivative = evaluate(region, bits=135)
    assert abs(f-.25)+radius*abs(derivative-d) < radius*abs(d)
    assert derivative.real < 0
    return region


def ray(root, x=1., h=1.):
    f, d = evaluate(root+arb(x, h))
    if abs(f) < .25 or (f.conjugate()*d).real < 0:
        return 1
    assert h > 1e-7
    return ray(root, x-h/2, h/2) + ray(root, x+h/2, h/2)


def verify(name, root, index):
    ctx.dps = 23
    assert root.real + 2 > arb("2.60")
    ray_count = ray(root)
    ctx.dps = 26
    with COVERS.open(newline="") as f:
        rows = [r for r in csv.DictReader(f) if r["germ"] == name]
    previous = None
    ends = [root, acb.zeta_zero(index)/2]
    lower = math.inf
    for row in rows:
        l, r, y, b = (float(row[key]) for key in ("left", "right", "center_y", "radius_y"))
        assert l < r and b > 0
        x = (l+r)/2
        h = max(arb(x)-l, arb(r)-x).upper()
        center = acb(x, y)
        value, _ = evaluate(center, regular=True)
        _, d = evaluate(center+acb(arb(0, h), arb(0, b)), regular=True)
        assert d.real > 0 and abs(value.imag)+h*abs(d.imag) < d.real*arb(b)
        lower = min(lower, float(d.real.lower()))
        if previous:
            right, prev_y, prev_b = previous
            assert right == l and abs(arb(prev_y)-y) < arb(prev_b)+b
        previous = r, y, b
        ends = [e for e in ends if not (e.real > l and e.real < r and abs(e.imag-y) < b)]
    assert not ends
    print(f"{name}  {ray_count} ray boxes, {len(rows)} arc boxes, "
          f"minimum lower bound on Re F' = {lower:.10g}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all proof checks")
    ctx.cap = 4
    for name, (re, im, index) in GERMS.items():
        root = germ(re, im)
        if index:
            verify(name, root, index)
        else:
            print("Real fold isolated", flush=True)
