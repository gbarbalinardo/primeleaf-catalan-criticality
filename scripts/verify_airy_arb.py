#!/usr/bin/env python3
"""Independent 50-digit Arb ball-arithmetic replay of the M = 720,000 redshift check
in Appendix A.4 (Direct redshift check and extrapolation).

Requires python-flint (Arb). Run with assertions enabled:
    python scripts/verify_airy_arb.py
"""
import time
from flint import ctx, arb


def _outward_decimal_20(x_lo: arb, x_hi: arb) -> tuple[str, str]:
    """Return rigorously outward-rounded 20-decimal strings [lo_str, hi_str] enclosing [x_lo, x_hi]."""
    scale = 10**20
    # Compute integer floor/ceil of scaled Arb endpoints (enclosing ball endpoints)
    lo_scaled = x_lo.lower() * scale
    hi_scaled = x_hi.upper() * scale
    lo_int = int(lo_scaled.floor().str(30, radius=False).split(".")[0])
    hi_int = int(hi_scaled.ceil().str(30, radius=False).split(".")[0])
    while arb(lo_int) > lo_scaled:
        lo_int -= 1
    while arb(hi_int) < hi_scaled:
        hi_int += 1
    def fmt(n: int) -> str:
        s = f"{n:021d}"
        return f"{s[:-20]}.{s[-20:]}"
    lo_str, hi_str = fmt(lo_int), fmt(hi_int)
    assert arb(lo_str) <= x_lo.lower(), f"Lower outward check failed: {lo_str} vs {x_lo.lower()}"
    assert arb(hi_str) >= x_hi.upper(), f"Upper outward check failed: {hi_str} vs {x_hi.upper()}"
    return lo_str, hi_str


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run verify_airy_arb.py with Python assertions enabled (omit -O).")
    t0 = time.time()
    ctx.dps = 50

    M = 720_000
    M_arb = arb(M)
    z = arb(1) / (M_arb ** 3)
    steps = 30 * M  # 21,600,000 backward steps

    # Rigorous Arb enclosures from Appendix A.4:
    #   q_* = 0.2300548054741397904296393845 +/- 6e-29
    #   b   = P''(sigma^*)/2 = 0.1282447789673184 +/- 1e-14
    q_star = arb("0.2300548054741397904296393845", "6e-29")
    b = arb("0.1282447789673184", "1e-14")
    # Uniform remainder bound +/-(30 / M^2)^3 on x = j / M^3 <= 30 / M^2
    tail_rad = (arb(30) / (M_arb ** 2)) ** 3
    p0_rad = arb(0, tail_rad)
    quarter = arb("0.25")
    half = arb("0.5")

    # Initialize at j = 30 M with rigorous bracket G in [0, 1/2]
    g_lo = arb(0)
    g_hi = half

    # Tight loop: backward step G(s + j z) = P(s + j z) + G(s + (j+1) z)^2
    # Enclose P(sigma^* + x) via 1/4 - q_* x + b x^2 +/- tail_rad
    inv_M3 = z
    for j in range(steps - 1, -1, -1):
        x = j * inv_M3
        p_ball = quarter - q_star * x + b * (x * x) + p0_rad
        # Monotone on [0, 1/2]: lower uses lower endpoint, upper uses upper endpoint
        g_lo = p_ball + g_lo * g_lo
        g_hi = p_ball + g_hi * g_hi

    # Exact Airy constant c_A = Ai'(0) / Ai(0)
    c_A = arb.airy_ai(arb(0), 1) / arb.airy_ai(arb(0))
    alpha = q_star ** (arb(1) / arb(3)) / M_arb

    diag_lo = (g_lo - half - c_A * alpha) / (alpha * alpha)
    diag_hi = (g_hi - half - c_A * alpha) / (alpha * alpha)
    lo_str, hi_str = _outward_decimal_20(diag_lo, diag_hi)

    print(f"M = {M:,}, steps = {steps:,} completed in {time.time() - t0:.2f}s")
    print(f"Lower enclosure: {diag_lo}")
    print(f"Upper enclosure: {diag_hi}")
    print(f"Certified Arb bracket (outward 20-dp): [{lo_str}, {hi_str}]")

    assert diag_lo > arb("0.489628196735"), f"Lower bound failed: {diag_lo}"
    assert diag_hi < arb("0.489628196736"), f"Upper bound failed: {diag_hi}"
    print("PASS: 50-digit Arb M=720,000 redshift diagnostic certified in (0.489628196735, 0.489628196736).")


if __name__ == "__main__":
    main()
