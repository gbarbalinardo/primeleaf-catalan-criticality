# Submission Upload Kit — arXiv & Journal of Statistical Physics (Paper 2)

Everything below is ready for immediate upload. All local files have been verified end-to-end (54-page PDF with 0 warnings/overfulls/float drift, standalone arXiv tarball tested in a fresh temp directory, abstract verified at 1,883 chars < 1,920, and JSP cover letter compiled cleanly to 2 pages).

**Public GitHub Repository (already live & pushed):**
`https://github.com/gbarbalinardo/primeleaf-catalan-criticality`

---

## Part 1 — arXiv Submission (`https://arxiv.org/submit`)

### Files to Upload
- **Source archive (upload this single file):**
  `/Users/giuseppe/Development/personal/prime-paper2/submission/primeleaf-paper2-arxiv-v1.tar.gz`
  *(Contains `catalan-criticality-prime-trees.tex` + `figures/fig1_entanglement.pdf` through `fig4_airy_unification.pdf`. Verified standalone 3-pass `pdflatex` compilation: 54 pages, 0 errors, 0 warnings.)*

### Metadata Fields (Copy–Paste Ready)
- **Primary Category:** `math-ph` (Mathematical Physics)
- **Cross-List Categories:** `cond-mat.stat-mech`, `math.NT`, `math.PR`
- **License:** `CC BY 4.0`
- **Title:**
  ```text
  Catalan Criticality in the Prime-Leaf Tree Gas: Entanglement Scaling, Quantum Bush Collapse, and Complex Airy Universality
  ```
- **Authors:**
  ```text
  Giuseppe Barbalinardo
  ```
- **Comments:**
  ```text
  54 pages, 4 figures, 8 tables; companion zero-sorry Lean 4 library (254 public theorems + 9 private helpers), Arb and rational Schur verification scripts, and curated datasets at https://github.com/gbarbalinardo/primeleaf-catalan-criticality
  ```
- **MSC classes (2020):**
  ```text
  82B26, 60C05, 11M41 (primary); 81P42, 60J10, 33C10, 05A16, 34E05 (secondary)
  ```
- **Abstract (verified 1,883 characters — strictly under arXiv's 1,920-char limit):**
  ```text
  Resolving integers into planar binary prime constructions over {log p} yields the cubic-tree partition function Z_T(s) = P(s) + Z_T(s)^2 with a Catalan square-root fold at P(sigma*) = 1/4 and split weights q_j = C_{j-1} 4^{-j} ~ (4 sqrt(pi))^{-1} j^{-3/2}. We analyze four asymptotic regimes organized by this fold. First, root-cut entanglement obeys a multiset hypergeometric chain rule: prime powers 2^k obey S_bos(k) = B - 3 sqrt(pi) k^{-1/2} + O(k^{-1}) (B = 3.360491...), proportional fixed-species families converge to multinomial-shifted constants (strictly above B for >= 2 positive proportions), and squarefree integers follow S_sf(k) = sqrt(pi k) + C_sf - (11/8) sqrt(pi) k^{-1/2} + O(k^{-1}) (C_sf = 0.264613...) at Schmidt rank 2^k - 2. Second, on H_{2^k} the Hamiltonian H_lambda = L_alpha + lambda L_sigma gaps mirror-odd modes by >= 2 lambda, projects as lambda -> infinity to half the Feynman-weighted NNI Laplacian H_infinity on Wedderburn-Etherington bushes, obeys Delta_lambda(k) = Theta_lambda(delta_k) for fixed lambda > 0, and satisfies limsup sqrt(k) delta_k <= 2.31100392..., confining any limiting exponent to z_dyn(lambda) in [1/2, 1]. Third, the h = -1/N Laguerre ladder Z_N(P(s)) has vanishing N^{-1} edge shift, principal-branch vertical pole density D_N(sigma)/(N-1) -> kappa(sigma) (Re s > sigma > 1), and Mobius continuation forbidding finite p -> +infinity limits on Re s = 1/2; Arb enclosures certify s_1^{(>1)} -> rho_2/2 and s_1^{crit} -> rho_1/2. Fourth, along admissible rays G(s,z) = P(s) + G(s+z,z)^2 and Z_N(P(s)) share the recessive Airy profile Ai'/Ai (matching on R at q* z = 1/(16N)), separate at subleading order (c_red (q_0 z)^{1/3} vs. (4/5) eta^2), and show a first complex G = 2 escape level displaced by +(2/3) arg(q_0). Proofs are backed by 10^{-35} Schur certificates, Lanczos spectra, Arb proofs, and a zero-sorry Lean 4 library.
  ```

---

## Part 2 — Journal Submission: *Journal of Statistical Physics* (Springer Nature)

*(Selected as primary venue: both independent referees concluded JSP is the strongest natural fit in random trees, combinatorics, and statistical mechanics.)*

- **Submission Portal:** `https://submission.springernature.com/new-submission/10955/3` (or via `https://link.springer.com/journal/10955` $\rightarrow$ *Submit manuscript*)
- **Article Type:** Original Research / Research Article

### Files to Upload
1. **Manuscript PDF (or LaTeX source bundle):**
   - Compiled PDF: `/Users/giuseppe/Development/personal/prime-paper2/paper/catalan-criticality-prime-trees.pdf`
   - LaTeX source + figures (if source upload requested): `/Users/giuseppe/Development/personal/prime-paper2/submission/primeleaf-paper2-arxiv-v1.tar.gz`
2. **Cover Letter PDF:**
   - `/Users/giuseppe/Development/personal/prime-paper2/submission/cover-letter-jsp.pdf`

### Author & Affiliation Fields
- **Author:** `Giuseppe Barbalinardo`
- **Affiliation:** `Da Vinci Labs, Berkeley, CA, USA`
- **Email:** `giuseppe@dvnclabs.com`
- **ORCID:** `0000-0002-7829-4403`

### Keywords
```text
Catalan criticality; entanglement scaling; quantum fiber dynamics; continuum random tree; Nearest-Neighbor Interchange; prime zeta function; Riemann zeros; Airy Riccati equation; Laguerre soft edge; Lean 4
```

### Data & Code Availability Statement (Copy–Paste)
```text
All curated datasets, figure-generation scripts, offline pytest tests (29 checks), independent Arb and rational Schur verification scripts, and the self-contained Lean 4 library (PrimeLeaf2Lean, 254 public theorems + 9 private helpers on Lean 4.36.0) are openly available at https://github.com/gbarbalinardo/primeleaf-catalan-criticality. The companion paper (Prime-Leaf Tree Theory, v0.4.0) is archived on Zenodo at https://doi.org/10.5281/zenodo.25151661.
```

### Suggested Referees (Optional — Relevant Experts Cited in the Manuscript)
1. **Prasad Tetali** (Carnegie Mellon University) — Markov-chain mixing on triangulations / transport flows (Alev–Frishberg–Sarantis–Tetali 2026)
2. **Matthias Winkel** (University of Oxford) — Continuum random trees and cladogram diffusions (Forman–Pal–Rizzolo–Winkel 2021)
3. **Thomas Prellberg** (Queen Mary University of London) — Airy scaling in area-weighted Dyck paths / Catalan recursions (Haug–Prellberg 2015)
4. **Svante Janson** (Uppsala University) — Brownian excursion area and analytic combinatorics of trees (Janson 2007)
5. **Fredrik Johansson** (INRIA Bordeaux) — Certified complex ball arithmetic (Arb / FLINT) for special functions and zeta continuation (Johansson 2017)

---

## Part 3 — Optional Zenodo Snapshot (Right After arXiv ID Issues)
Once arXiv assigns Paper 2's ID (e.g., `arXiv:2612.xxxxx`), we can:
1. Insert the arXiv ID into `README.md` and `CITATION.cff` and push a `v1.0.0` git tag.
2. Mint a Zenodo DOI automatically from `gbarbalinardo/primeleaf-catalan-criticality`.
