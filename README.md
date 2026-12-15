# Catalan Criticality in the Prime-Leaf Tree Gas

**Paper 2:** *Catalan Criticality in the Prime-Leaf Tree Gas: Entanglement Scaling, Quantum Bush Collapse, and Complex Airy Universality*  
**Preprint:** [`arXiv:2612.21123`](https://arxiv.org/abs/2612.21123) (`cond-mat.stat-mech`, submitted to *Journal of Statistical Physics*)  
**Author:** Giuseppe Barbalinardo (Da Vinci Labs, Berkeley, CA, USA · `giuseppe@dvnclabs.com` · ORCID [`0000-0002-7829-4403`](https://orcid.org/0000-0002-7829-4403))  
**Companion Paper 1:** *Prime-Leaf Tree Theory* (`v0.4.0`, Zenodo DOI [`10.5281/zenodo.25151661`](https://doi.org/10.5281/zenodo.25151661); concept DOI [`10.5281/zenodo.21252898`](https://doi.org/10.5281/zenodo.21252898); earlier preprint [`arXiv:2612.10941v1`](https://arxiv.org/abs/2612.10941v1))

---

## Overview

This repository contains the complete LaTeX manuscript (54 pages, 4 vector PDF figures, 8 tables), curated high-precision datasets, independent computer-assisted proof verifiers (Arb ball arithmetic & exact rational Schur congruence), offline `pytest` suite, and self-contained zero-`sorry` Lean 4 formalization (`PrimeLeaf2Lean`, Lean `v4.36.0`) for **Paper 2**.

Four asymptotic regimes of the prime-leaf tree gas $Z_{\mathcal{T}}(s) = P(s) + Z_{\mathcal{T}}(s)^2$ are analyzed around its Catalan square-root fold $P(\sigma^*) = \frac{1}{4}$:

1. **Root-cut entanglement scaling (§2):** Exact multiset hypergeometric chain rule; uniform area-law bound $S_{\mathrm{bos}}(k) \le B$ with $S_{\mathrm{bos}}(k) = B - 3\sqrt{\pi}\,k^{-1/2} + O(k^{-1})$ ($B = 3.360491\ldots$); exact multinomial-shifted limits for proportional fixed-species families; and sub-volume square-root scaling $S_{\mathrm{sf}}(k) = \sqrt{\pi k} + C_{\mathrm{sf}} - \frac{11}{8}\sqrt{\pi}\,k^{-1/2} + O(k^{-1})$ ($C_{\mathrm{sf}} = 0.264613\ldots$) for squarefree integers despite Schmidt rank $2^k - 2$.
2. **Quantum fiber dynamics & bush collapse (§3):** Mirror-odd gap $\ge 2\lambda$ for $H_\lambda = L_\alpha + \lambda L_\sigma$; exact $\lambda \to \infty$ projection onto half the Feynman-weighted NNI Laplacian $H_\infty$ on Wedderburn–Etherington bushes; two-sided gap equivalence $\Delta_\lambda(k) = \Theta_\lambda(\delta_k)$ for fixed $\lambda > 0$; external-path-length variational bound $\limsup_{k\to\infty} \sqrt{k}\,\delta_k \le 2.31100392\ldots$ confining any limiting dynamical exponent to $z_{\mathrm{dyn}}(\lambda) \in [\frac{1}{2}, 1]$; rational Schur gap isolation to $10^{-35}$ ($k \le 12$); and sparse Lanczos spectra up to $W_{22} = 1{,}563{,}372$ states.
3. **Complex Laguerre poles & Möbius-signed continuation (§4):** Self-contained Wronskian Laguerre soft-edge derivation; principal-branch vertical pole density $D_N(\sigma)/(N - 1) \to \kappa(\sigma)$ ($\operatorname{Re} s > \sigma > 1$) and strict onset $N_c(\sigma)$; Möbius-signed prohibition of finite $p \to +\infty$ endpoints on $\operatorname{Re} s = \frac{1}{2}$; and Arb interval proofs certifying $s_1^{(>1)} \to \rho_2/2$ and $s_1^{\mathrm{crit}} \to \rho_1/2$ on $\operatorname{Re} s = \frac{1}{4}$.
4. **Airy Riccati limits, subleading separation, & complex escape (§5):** Recessive $\mathrm{Ai}'/\mathrm{Ai}$ selection by backward contraction for $G(s, z) = P(s) + G(s + z, z)^2$ and by decay at $+\infty$ for the Laguerre ODE (matching on $\mathbb{R}$ under $q_* z = (16N)^{-1}$); first subleading separation ($c_{\mathrm{red}}(q_0 z)^{1/3}$ with $c_{\mathrm{red}} = 0.489627\ldots$ vs. $\frac{4}{5}\eta^2$); and first complex $G = 2$ escape level with double-exponential backward growth displaced by $+\frac{2}{3}\arg q_0$.

---

## Repository Layout

```text
prime-paper2/
├── paper/
│   ├── catalan-criticality-prime-trees.tex   # Master LaTeX manuscript (3,382 lines)
│   ├── catalan-criticality-prime-trees.pdf   # Compiled 54-page PDF (0 warnings, 0 float drift)
│   └── figures/                              # 4 publication-grade vector PDF figures
├── lean/
│   ├── lean-toolchain                        # leanprover/lean4:v4.36.0
│   ├── PrimeLeaf2Lean/                       # 4 modules: Basic, Entanglement, FiberDynamics, AiryLaguerre
│   ├── LEDGER.md                             # Verbatim #print axioms audit (254 public + 9 private)
│   └── README.md                             # Scope note and build instructions
├── data/                                     # Curated numerical & certificate archive (see data/README.md)
├── scripts/
│   ├── make_paper2_figures.py                # Reproduces all 4 vector PDF figures offline
│   ├── make_blog_visuals.py                  # Reproduces all 7 custom 300-DPI blog explainer PNGs
│   ├── verify_arb.py                         # Independent Arb proof check (1,769 boxes + 136 ray pieces)
│   ├── verify_airy_arb.py                    # Independent 50-digit Arb M=720,000 redshift bracket replay
│   ├── verify_schur.py                       # Independent exact rational Schur check (54 gaps + 63 witnesses)
│   └── compute_profiles.py                   # Recomputes Bessel density, onset, and angular grids
├── tests/
│   └── test_paper2.py                        # 29 offline pytest checks
├── blog/
│   ├── catalan-criticality-blog.md           # Plain-English visual companion blog post
│   ├── social-launch.md                      # LinkedIn post + 6-post X/Twitter thread + visual guide
│   └── images/                               # Editorial hero + 7 custom explainers + 4 paper PNGs
├── submission/
│   ├── primeleaf-paper2-arxiv-v1.tar.gz      # Standalone arXiv source bundle
│   ├── arxiv-metadata.md                     # arXiv categories, comments, and <1920-char abstract
│   ├── cover-letter-jsp.{tex,pdf}            # Journal of Statistical Physics cover letter
│   └── upload-checklist.md                   # Step-by-step arXiv & JSP upload guide
├── CITATION.cff
├── LICENSE
└── README.md
```

---

## Quick Verification

### 1. Offline Tests & Figure Regeneration
```sh
python -m pytest -q tests/test_paper2.py
python scripts/make_paper2_figures.py
```

### 2. Independent Computer-Assisted Proof Replays
Requires `python-flint 0.6.0` (Arb) and `scipy 1.13.1` (run with assertions enabled, omitting `-O`):
```sh
python scripts/verify_arb.py
python scripts/verify_airy_arb.py
python scripts/verify_schur.py
```

### 3. Lean 4 Formalization (`v4.36.0`, zero external dependencies)
```sh
cd lean
lake build
grep -rnE "\b(sorry|axiom|admit)\b" PrimeLeaf2Lean/ PrimeLeaf2Lean.lean
```

### 4. Manuscript Compilation
```sh
cd paper
pdflatex catalan-criticality-prime-trees.tex
pdflatex catalan-criticality-prime-trees.tex
pdflatex catalan-criticality-prime-trees.tex
```
