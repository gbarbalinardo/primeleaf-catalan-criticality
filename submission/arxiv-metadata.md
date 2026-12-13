# arXiv Submission Metadata — Paper 2

- **Title:** `Catalan Criticality in the Prime-Leaf Tree Gas: Entanglement Scaling, Quantum Bush Collapse, and Complex Airy Universality`
- **Author:** `Giuseppe Barbalinardo`
- **Affiliation:** `Da Vinci Labs, Berkeley, CA, USA`
- **Email:** `giuseppe@dvnclabs.com`
- **ORCID:** `0000-0002-7829-4403`
- **Primary Category:** `math-ph` (Mathematical Physics)
- **Cross-List Categories:** `cond-mat.stat-mech`, `math.NT`, `math.PR`
- **MSC 2020:** `82B26, 60C05, 11M41 (primary); 81P42, 60J10, 33C10, 05A16, 34E05 (secondary)`
- **Comments:** `54 pages, 4 figures, 8 tables; companion zero-sorry Lean 4 library (254 public theorems + 9 private helpers), Arb and rational Schur verification scripts, and curated datasets`
- **License:** `CC BY 4.0` (recommended)
- **Standalone Tarball:** `submission/primeleaf-paper2-arxiv-v1.tar.gz`

## Plain-Text Abstract (< 1920 characters)

Resolving integers into planar binary prime constructions over {log p} yields the cubic-tree partition function Z_T(s) = P(s) + Z_T(s)^2 with a Catalan square-root fold at P(sigma*) = 1/4 and split weights q_j = C_{j-1} 4^{-j} ~ (4 sqrt(pi))^{-1} j^{-3/2}. We analyze four asymptotic regimes organized by this fold. First, root-cut entanglement obeys a multiset hypergeometric chain rule: prime powers 2^k obey S_bos(k) = B - 3 sqrt(pi) k^{-1/2} + O(k^{-1}) (B = 3.360491...), proportional fixed-species families converge to multinomial-shifted constants (strictly above B for >= 2 positive proportions), and squarefree integers follow S_sf(k) = sqrt(pi k) + C_sf - (11/8) sqrt(pi) k^{-1/2} + O(k^{-1}) (C_sf = 0.264613...) at Schmidt rank 2^k - 2. Second, on H_{2^k} the Hamiltonian H_lambda = L_alpha + lambda L_sigma gaps mirror-odd modes by >= 2 lambda, projects as lambda -> infinity to half the Feynman-weighted NNI Laplacian H_infinity on Wedderburn-Etherington bushes, obeys Delta_lambda(k) = Theta_lambda(delta_k) for fixed lambda > 0, and satisfies limsup sqrt(k) delta_k <= 2.31100392..., confining any limiting exponent to z_dyn(lambda) in [1/2, 1]. Third, the h = -1/N Laguerre ladder Z_N(P(s)) has vanishing N^{-1} edge shift, principal-branch vertical pole density D_N(sigma)/(N-1) -> kappa(sigma) (Re s > sigma > 1), and Mobius continuation forbidding finite p -> +infinity limits on Re s = 1/2; Arb enclosures certify s_1^{(>1)} -> rho_2/2 and s_1^{crit} -> rho_1/2. Fourth, along admissible rays G(s,z) = P(s) + G(s+z,z)^2 and Z_N(P(s)) share the recessive Airy profile Ai'/Ai (matching on R at q* z = 1/(16N)), separate at subleading order (c_red (q_0 z)^{1/3} vs. (4/5) eta^2), and show a first complex G = 2 escape level displaced by +(2/3) arg(q_0). Proofs are backed by 10^{-35} Schur certificates, Lanczos spectra, Arb proofs, and a zero-sorry Lean 4 library.
