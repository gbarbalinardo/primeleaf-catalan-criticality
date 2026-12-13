# Paper 2 numerical archive

Run these commands from the project root. The plotting script reads the local
archive and writes four single-page PDFs with embedded TrueType fonts. The tests
and plots work offline with no Paper 1 imports or original run directories.

```sh
python scripts/make_paper2_figures.py
python -m pytest -q tests/test_paper2.py
```

Tested with Python 3.9.6, NumPy 2.0.2, mpmath 1.4.1, Matplotlib 3.9.4 and
pytest 8.4.2. For the independent proof checks and extra numerical grids,
the tested optional packages are SciPy 1.13.1 and python-flint 0.6.0.

```sh
python scripts/verify_schur.py
python scripts/verify_arb.py
python scripts/verify_airy_arb.py
python scripts/compute_profiles.py
```

The first two commands read the archive and check all 54 rational gap intervals
and both complex connections, respectively. The third replays the 50-digit Arb
$M = 720{,}000$ redshift bracket in Appendix A.4. Run them with assertions enabled.
The fourth rewrites the density, onset and Stokes grids using the formulas below.
If the original runs are available, `python scripts/prepare_archive.py` reimports
the remaining tables from `sources_neon` and `sources_astra` (excluding the standalone
curated tables `laguerre_first_poles.csv` and `mixed_species_diagnostics.csv`;
`tests/test_paper2.py` performs selected offline checks on both tables, and
`scripts/verify_arb.py`'s `evaluate` helper supports full 120-point Arb pole regression). This
optional importer also evaluates the fixed-species sums and the finite IPL quotients.
It does not rerun the large Lanczos jobs.

## Reading the tables

Read high-precision decimal strings with arbitrary precision. CSV records use
a header row. Entropies are in nats, gaps are unnormalized and angles are in
degrees. `constants.json` records the analytic coefficients and numerical
fold parameters. A decimal expansion alone does not certify its final digits.

| File | Contents and provenance |
| --- | --- |
| `entanglement.csv` | Union of Neon pillar 2 sizes and Astra entropy rows through 100,000 leaves. Overlapping sizes retain Astra's higher precision. |
| `fixed_species.csv` | Even sizes through 128. The two mixed families add a conditional hypergeometric entropy to the Catalan split entropy. The minority count is 1 or half the leaf count. |
| `mixed_species_diagnostics.csv` | Diagnostics computed at 50-digit working precision (stored to 35 significant digits) for the single-impurity family $2^{k-1}\cdot 3$ at $k = 10{,}000$ and the balanced two-species family $2^m 3^m$ at $k \in \{8, 256, 512\}$. |
| `spectral_gaps.csv` | Neon planar Lanczos results for all available couplings. The pure and unit couplings reach 14 leaves. E2 includes multiplicities. |
| `bush_gaps.csv` | Neon quotient spectrum through 22 leaves, checked against Astra through 18. The two-state case has only one positive level. R_ipl uses exact Catalan moments before division. The coefficient 2.31100392 describes its large-size asymptotic. |
| `schur_certificates.csv` | Astra isolation rows. The center is numer/denom and the radius is 10⁻³⁵. Thresholds and previous lower bounds are in thousandths. Nine pure gaps have two parity witnesses. |
| `branch_cuts.json` | Six traces sampled as triples [P, Re s, Im s]. The real endpoint is 1. Positive rho_index denotes a proposed half-zero. For the two Arb arcs, samples use Astra's polished mesh and independent_trace retains Neon's mesh. The other three nonreal traces and their pole subsets are numerical. |
| `arb_covers.csv` | Astra's 381 and 1,388 rectangles. Read the first four numerical fields as round-tripped binary64. The final column is a diagnostic. |
| `laguerre_poles.csv` | All 74 targets at N = 2, 3, 5, 10, 20, 40 on each of the real and two certified nonreal lifts (222 records). Use offset_re and offset_im to resolve poles within 10⁻³⁷⁸ of an endpoint. Figure 3 omits N = 3. |
| `laguerre_first_poles.csv` | Complete leading-pole ($m = 1$) grid across all $39$ orders $2 \le N \le 40$ plus $N = 10^6$ (computed in exact Arb ball arithmetic, including the Arb ratio recurrence at $N = 10^6$, stored to 38 significant digits; exported-string Arb Möbius residuals $< 10^{-34}$ verified across all 120 entries). |
| `bessel_reference.csv` | Both Astra quadrature resolutions at four abscissae. Each D column already includes division by N−1. |
| `bessel_density.csv` | Recomputed radial Bessel inversion on 22 abscissae. Composite 14-node Gauss–Legendre quadrature to radius 2,200 uses primes through 16,000 and a variance-matched tail. The continuum integral uses 320 nodes. Values are numerical evaluations of the exact density formula. |
| `onset.csv` | First N with the leading Laguerre target strictly below P. No previous target exists at N = 2. The dashed guide in Figure 3 uses the leading Airy edge asymptotic. |
| `airy.json` | Neon Airy collapse, redshift sweep, front, Stokes samples and edge checks, with Astra loop corrections. The collapse uses (1/2−G)/ε and (1/2−Z)/η at displacements ε²X/q and η²X/q. The inset plots the positive deficits from −c_A at zero. |
| `airy_scaling.csv` | Astra backward iteration at three germs, 16 values of M and three offsets. Here z = M⁻³ and scaled_re and scaled_im give (G−1/2)/(qz)^(1/3), the opposite sign to the plotted deficit convention. |
| `stokes_rays.csv` | Numerical backward iteration at z = 0.005, sampled on the redshift and Laguerre directions using a local Cauchy expansion. Markers in Figure 4 are Neon's three independent measurements. |

The fast tests evaluate entropy extrapolants, check the induction metadata,
verify cover geometry, reconstruct the Laguerre targets and independently
evaluate the Airy profiles and a Bessel integral. The full Schur replay builds
new integer witnesses and checks residuals against the archived fractions.
The Arb replay checks the logarithm domains, germ isolation, ray conditions,
strict rectangle inequalities, overlaps and indexed endpoints.
