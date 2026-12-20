<!-- SUBSTACK METADATA (do not paste into body) -->
<!-- Title: Part 3: What Was the Last Multiplication That Made 16? -->
<!-- Subtitle: Four of the five ways to multiply four 2s end with a single 2 on one side. I counted how often this happens in larger trees. -->
<!-- Cover image: cover-card-catalan.jpg -->
<!-- Canonical / Interactive edition: https://giuseppe.barbalinardo.com/09-blog-catalan-criticality.html -->

# Part 3: What Was the Last Multiplication That Made 16?

*Original interactive slider and live math edition on [giuseppe.barbalinardo.com](https://giuseppe.barbalinardo.com/09-blog-catalan-criticality.html).*

![Five cards and scissors lie below hanging tree shapes.](images/00_hero_workshop.png)

I wrote the five ways of grouping four 2s on separate cards, keeping left and right distinct. We shuffle and draw one. You win if the last multiplication is 4 × 4. I win if it is 2 × 8 or 8 × 2.

![Four cards give me a win and one gives you a win.](images/01_five_card_bet.png)
*Figure 1. The five possible groupings of four 2s. Four cards end in 2 × 8 or 8 × 2; one ends in 4 × 4. At 100 leaves the left branch can have 1 through 99 leaves. Two sizes, 1 and 99, put a single leaf on one side, with combined probability 100/197. The other 97 sizes share 97/197.*

| Last multiplication | What you could have drawn | Cards |
|---|---|---:|
| 2 × 8 | 2 × ((2 × 2) × 2) or 2 × (2 × (2 × 2)) | 2 |
| 4 × 4 | (2 × 2) × (2 × 2) | 1 |
| 8 × 2 | ((2 × 2) × 2) × 2 or (2 × (2 × 2)) × 2 | 2 |

I win four times out of five. There are two ways to build the 8, and it can sit on either the left or the right, while there is only one way to build each 4.

In [Part 1](https://substack.barbalinardo.com/p/part-1-a-wine-riddle-riemanns-line) I drew each multiplication as a fork. [Part 2](https://substack.barbalinardo.com/p/part-2-from-prime-clocks-to-quantum) ended with two ways of joining the same strips. Here I keep the order and grouping of the factors. In [*Catalan Criticality in the Prime-Leaf Tree Gas* (arXiv:2612.21123)](https://arxiv.org/abs/2612.21123) I studied what a cut at the root tells us, how fast a random walk on trees relaxes, where complex branch cuts of the prime sum end, and how two deformations behave near the fold.

## 1. What you learn from one cut

Cut the two branches apart at the root. If the left product is 2, the right one must be 8. Either grouping of the three remaining 2s is possible.

Give all trees of a fixed product equal amplitude in a quantum superposition. At each left product the two subtree states factor. Different products give orthogonal states, so the root entanglement entropy equals the Shannon entropy of the left product.

I use natural logarithms, so entropy is measured in nats. On the five cards for 16, the left products 2, 4, and 8 have probabilities 2/5, 1/5, and 2/5. With 2, 3, 5, and 7 (product 210), each shape has 4! = 24 leaf orders. The split probabilities stay the same, but two leaves can now give six products (6, 10, 14, 15, 21, or 35) instead of only 4 (Figure 2).

![Root entropy for identical primes 16 versus distinct primes 210, alongside a 100-leaf bar chart.](images/02_root_cut_entanglement.png)
*Figure 2. For four leaves the entropy is 1.055 nats for 16 and 2.522 for 210. With 100 distinct primes it is 17.75 nats, about 74% below the uniform estimate.*

With k distinct primes there are 2ᵏ − 2 possible left products. Splits with at least a quarter of the leaves on each side have probability of order 1/√k. Naming the subset then takes order k nats. This explains the scale. Summing over all splits gives the leading term √(πk).

| What you write on k disks | Entanglement across the root, in nats |
|---|---|
| All 2s | Approaches B ≈ 3.3605 (strict area law) |
| A single 3 among the 2s | Approaches the same B with a smaller leading deficit |
| Half 2s and half 3s | Approaches ≈ 4.6428 (bounded) |
| A different prime on every disk | Grows as √(πk), even with 2ᵏ − 2 possible left products |

With 50 twos and 50 threes, a branch of 50 leaves has only 51 possible products. For any fixed number of prime species, the entanglement stays bounded as the tree grows, and whenever the species proportions stabilize, the entropy converges to a finite constant (Figure 3).

![At 12 identical leaves the 58,786 trees give 1.987 nats. The fixed-species curves approach constants. The distinct-prime curve grows like sqrt(pi k).](images/paper_fig1_entanglement.png)
*Figure 3 (Paper Fig. 1). At 12 identical leaves the 58,786 trees give 1.987 nats. The fixed-species curves approach constants (limit B ≈ 3.3605 for identical leaves). The distinct-prime curve grows like √(πk).*

> **The distribution of the left branch size**
>
> There are C_(k−1) ordered shapes on k leaves, where C_m = C(2m, m)/(m + 1) is a Catalan number. Counting the shapes on either side gives the left leaf count J the law Pr(J = j) = C_(j−1) C_(k−j−1) / C_(k−1) for 1 ≤ j ≤ k − 1.
>
> For k > 2, the probability of a single leaf on either side is 2 C_(k−2) / C_(k−1) = k / (2k − 3), or 100/197 for k = 100.
>
> For fixed j as k grows, the **left** probability tends to q_j = C_(j−1) / 4ʲ. These weights sum to 1/2. Counting both ends gives the smaller branch the limiting law 2 q_j ~ j^(−3/2) / (2√π), with infinite mean. For the entropy we keep track of which end was small, so B = −2 ∑_(j ≥ 1) q_j log q_j.
>
> Given J = j, deal j disks without replacement. The entropy of the left product equals the entropy of J plus the average conditional entropy of the prime counts in that deal, by the entropy chain rule with hypergeometric sampling.
>
> With two kinds of prime, a smaller branch of size j adds at most log(j + 1) nats, small enough to average against the j^(−3/2) tail. In the half-and-half limit, the extra term is 2 ∑_(j ≥ 1) q_j H(Bin(j, 1/2)) ≈ 1.282355 nats.
>
> For identical labels and for all distinct labels (a squarefree product), respectively, the expansions are S_bos(k) = B − 3√π/√k + O(k⁻¹) and S_sf(k) = √(πk) + C_sf − (11√π)/(8√k) + O(k⁻¹), with C_sf = 0.2646135….

## 2. Swapping and regrouping branches

Picture each tree for 16 as a hanging mobile with a hinge at every fork. A hinge swaps the branches at a fork. Moving a bracket changes the grouping, turning ((A × B) × C) into (A × (B × C)). Swaps connect four of the five trees for 16. Reaching the balanced tree requires a bracket move (Figure 4).

![The four unbalanced trees each use nine inches of thread. The balanced tree uses eight.](images/03_hinges_mobile_string.png)
*Figure 4. The four unbalanced trees each use nine inches of thread. The balanced tree uses eight. Hinge swaps connect the four unbalanced shapes into one bush without changing thread length.*

For k identical leaves I let each bracket move occur at rate one and each swap at rate λ. The slowest relaxation time is the reciprocal of the **spectral gap** of the corresponding quantum Hamiltonian. In the fast-swap limit I group trees by unordered shape, called a *bush*. For 16 the two bushes have weights four and one. At 22 leaves this reduces 24 billion trees to fewer than two million bushes. For k ≥ 4 and any fixed λ > 0, the spectral gap stays within constant factors of the bush gap at all sizes.

To bound how fast the walk can relax, measure total depth with string: run a separate thread from each disk up to the root, one inch per edge. The balanced mobile takes four lengths of 2 inches (8 inches total), while any unbalanced mobile takes lengths of 1, 2, 3, and 3 inches (9 inches total). A swap preserves total depth. Using total depth as a trial function gives an upper bound of order 1/√k on the gap (Figure 5).

![Gaps for ordered trees through 14 leaves and unordered trees through 22 leaves.](images/paper_fig2_fiber_dynamics.png)
*Figure 5 (Paper Fig. 2). Gaps for ordered trees through 14 leaves and unordered bushes through 22 leaves (1,563,372 bushes at 22 leaves). On the left, total depth gives a variational upper bound whose dashed asymptote falls like 1/√k. On the right, the effective bush exponent keeps decreasing.*

In Paper 1 my fit through nine leaves suggested 1/k. I certified gaps through 12 leaves and computed numerical estimates through 14 for ordered trees and 22 for bushes (Figure 5, right). The effective bush exponent still decreases. If a limiting exponent exists, it lies in [1/2, 1].

> **Bounds on the relaxation time**
>
> The Hamiltonian is H_λ = L_α + λ L_σ, the sum of the bracket and swap graph Laplacians with the indicated rates. Its negative generates the continuous-time walk. For k ≥ 4, states odd under reflection of the whole tree have energy at least 2λ.
>
> In the infinite-rate limit the low-energy operator averages bracket moves over the ordered drawings of each bush. This gives half the Feynman-weighted nearest-neighbor interchange Laplacian, with stationary weight proportional to the reciprocal of the number of symmetries of the bush. Write Δ_λ(k) for the original gap and δ_k for the bush gap. For k ≥ 4 and λ > 0 we get max(Δ_0(k), δ_k / (1 + 2/λ + δ_k/(2λ))) ≤ Δ_λ(k) ≤ δ_k.
>
> The thread length as a trial function gives limsup √k δ_k ≤ (√π / 4) / (10/3 − π) ≈ 2.3110. Together with the polygon-flip lower bound of Alev, Frishberg, Sarantis, and Tetali, this puts any limiting gap exponent between 1/2 and 1, inclusive. Numerically, k Δ_1(k) drops from 8.05 at k = 9 to 7.78 at k = 12 and 7.68 at k = 14, and the bush dimension at k = 22 is 1,563,372. If Aldous's conjecture for the walk with no twists holds, the exponent is 1/2 for every fixed positive rate λ.

That depth count also suggests assigning an energy cost to every inch of thread.

## 3. The tree partition function

I first give the thread zero cost. Each tree with product n has energy log n and weight n⁻ˢ. A tree consists of one prime or two ordered subtrees, so its partition function satisfies

:: P(s) = ∑ₚ p⁻ˢ,    Z = P + Z².

The roots meet at the unique real solution of P(σ*) = 1/4. At this **Catalan fold**, Z = 1/2 and the mean tree size diverges. Expanding Z = (1 − √(1 − 4P))/2 gives P + P² + 2P³ + 5P⁴ + …, where the coefficient 5 is our five-card deck for 16.

For σ > 1, the arrows from Part 1 sum to P(σ + it). I followed two paths along which the real value of P increases from 1/4 (Figure 6).

![The first 15 arrows end near 1/4. The full sum reaches 1/4 at the fold. The two certified paths end at rho_1/2 and rho_2/2.](images/04_prime_clocks_riemann.png)
*Figure 6. Left: the first 15 prime arrows end near 1/4; the full sum reaches 1/4 at the fold. Right: two Arb-certified paths cross Re s = 1/2 and end at ρ₁/2 and ρ₂/2, half the first two nontrivial Riemann zeta zeros.*

The real path approaches s = 1 from the right. The upper complex path crosses σ = 1. The lower one starts inside the critical strip. I used analytic continuation beyond the region of absolute convergence.

For integer N ≥ 2, Paper 1 gives a ratio of Laguerre polynomials with N − 1 finite poles in the P-plane. Each path meets every pole target, and those poles crowd along the path as N grows.

The signs of the first two logarithms explain the endpoints:

:: P(s) = log ζ(s) − ½ log ζ(2s) + …

As s approaches either zeta zero, the real part of log ζ(s) tends to −∞, whereas our target goes to +∞. At half that zero (ρ/2), the second term tends to +∞. I used Arb interval arithmetic to verify the connections from the two starting points to ρ₁/2 and ρ₂/2 (Figure 6 and Figure 7).

![Two certified paths and three numerical candidates, with pole density and onset on the right.](images/paper_fig3_branch_cuts_poles.png)
*Figure 7 (Paper Fig. 3). Left: two Arb-certified teal paths ending at solid red diamonds (ρ₁/2 and ρ₂/2), with three numerical candidates marked by open diamonds. Right: vertical pole density and onset staircase for Re s > 1.*

> **Poles along a path and per unit height**
>
> For a fixed N ≥ 2 the loop setting is h = −1/N, and Z_N(P) = P L_(N−1)^(0)(N/P) / L_(N−1)^(1)(N/P).
>
> Each regular path covering the full target interval gets one pole per target. To follow such a path we continue P(s) = ∑_(m ≥ 1) μ(m) log ζ(ms) / m. At a finite endpoint in Re s > 0, the net coefficient of the singular logarithm must be negative, including any coincident terms. On the critical line the required negative coefficient cannot occur. At s = 1/2, the pole of ζ(2s) contributes +1/2. The two certified paths start at s₁^(crit) ≈ 0.754 + 7.767i (covered by 1,388 Arb rectangles to ρ₁/2 ≈ 0.250 + 7.067i) and s₁^(>1) ≈ 1.544 + 10.012i (covered by 381 Arb rectangles to ρ₂/2 ≈ 0.250 + 10.511i).
>
> For Figure 7's right panel we stay on the **principal Dirichlet branch**. Fix 1 < σ < σ*, count all poles with multiplicity in Re s > σ, 0 < Im s < T, divide by T, and let T grow first. This gives D_N(σ), positive precisely when the smallest target lies *strictly below* P(σ). The first N for which this happens gives the staircase N_c(σ) in the inset. As N → ∞, D_N(σ)/(N − 1) → κ(σ), obtained by averaging the single-target density over the reciprocal Marchenko-Pastur law.

## 4. An energy cost for depth

I compared the loop correction with a cost of z log p per edge from a leaf p to the root. Adding a root increases every depth by one. This replaces s by s + z in both subtrees:

:: G(s, z) = P(s) + G(s + z, z)².

For z > 0, the recursion stays finite through the real fold for s > 1, with no pole.

Write L = Ai'/Ai. Near the fold as z → 0⁺ and N → ∞, the scaled deviations from 1/2 approach L before the first Airy pole. Figures 8 and 9 plot the negative of those deviations, so the curve tends to −L.

![Rescaled loop and depth-redshift curves approaching -Ai'(X)/Ai(X) on the real axis, and their two directions around a complex fold.](images/05_airy_unification_53deg.png)
*Figure 8. Left: after rescaling near the real fold, both loop (Z_N) and depth-redshift (G(s, z)) profiles approach −Ai'(X)/Ai(X). Right: around the complex fold s₀ ≈ 0.754 + 7.767i, cube-root scaling divides the complex phase by three, separating the two limiting directions by 52.89°.*

At the first Airy zero the limiting profile has a pole. For fixed positive z the real recursion remains finite near the fold and grows rapidly under squaring.

Measured from the negative real direction, the turns are −φ/3 for the depth model and −φ for the loop model, where φ = arg(−P'(s₀)). At the lower fold the directions differ by about 53° (Figure 8, right, and Figure 9).

![Paper Figure 4: Real-axis Airy collapse with subleading separation inset, and directional escape rays around the complex fold.](images/paper_fig4_airy_unification.png)
*Figure 9 (Paper Fig. 4). Left: the two rescaled curves approach −Ai'(X)/Ai(X), with the inset showing their first subleading discrepancies shrinking at different rates. Right: sampling along the two directions from the lower fold shows steep growth along the redshift direction and smooth behavior along the Laguerre pole ray.*

> **Airy scaling and the first corrections**
>
> At a simple fold s₀, write q₀ = −P'(s₀), x = s − s₀, α = (q₀ z)^(1/3) using the principal root, and η = (16N)^(−1/3). The two rescaled coordinates are X_red = q₀^(1/3) x / z^(2/3) and X_loop = η (N/P(s) − 4N).
>
> Writing w(s) = G(s, z) − 1/2 gives w(s) − w(s + z) = P(s) − 1/4 + w(s + z)². Near the fold a height of order z^(1/3) over a width of order z^(2/3) makes the change in one step, the linear change in P, and the square all of the same order. The limiting equation in scaled variables is L' = X − L².
>
> For the depth recursion, backward contraction selects the decaying Airy solution, giving L = Ai'/Ai. For the three starting points here we check that P continues analytically along the horizontal ray to the right, |P(s₀ + x)| < 1/4 for every real x > 0, and Re q₀ > 0. For the loop equation, decay at positive infinity makes the same choice. On the real fold the scales match when q_* z = 1/(16N), where q_* = −P'(σ*).
>
> At the fold, with c_A = L(0) ≈ −0.729011 and c_red ≈ 0.4896277325, the two rescaled readings are (G(s₀, z) − 1/2)/α = c_A + c_red α + O(α²) and (Z_N(1/4) − 1/2)/η = c_A + (4/5) η² + O(η⁴). The discrete step leaves a linear correction. Centering the Laguerre equation at its turning point N/P = 4N removes the linear term on the loop side. That same centering explains the missing N⁻¹ term in the pole targets.
>
> Write a₁ ≈ −2.338107 for the first Airy zero. On the real axis G = 1 at a unique point σ₁(z) = σ* + (a₁ / q_*^(1/3)) z^(2/3) + O(z log(1/z)). For the complex folds studied here, set φ = arg q₀. The first Laguerre pole approaches the fold at a limiting angle of π − φ. There are points with G = 2 satisfying s_z = s₀ + (a₁ / q₀^(1/3)) z^(2/3) + O(z log(1/z)). Taking the cube root divides the phase by three, so the limiting escape direction is π − φ/3. The signed turn is 2φ/3, or −52.89° in Figure 9.

## 5. Four results for prime trees

![The diagram relates the root split, relaxation bound, two certified paths, and Airy limit to Z = P + Z^2.](images/07_why_it_matters_map.png)
*Figure 10. The diagram relates the root split, relaxation bound, two certified paths, and Airy limit to Z = P + Z².*

The archive includes 254 public Lean theorems for finite identities, interval checks for the two paths, and rational certificates for 54 gaps through 12 leaves. I still want to know whether the gap has a limiting exponent and whether other paths end at ρ/3 or ρ/5.

## Making the five-card bet fair

At z = 2 the balanced tree uses one inch less thread and has four times the weight of each unbalanced tree (Figure 11).

![The four unbalanced cards together have the same weight as the balanced card at z = 2.](images/06_fair_bet_payoff.png)
*Figure 11. The four unbalanced cards together have the same weight as the balanced card at z = 2. An interactive slider for the string price z runs on the website.*

With ordinary cards I would add three copies of the 4 × 4 card. Four of the eight cards now give each of us a win.

---

*Return to [Part 1: A Wine Riddle, Riemann's Line, and the Quasicrystal in the Primes](https://substack.barbalinardo.com/p/part-1-a-wine-riddle-riemanns-line) or [Part 2: From Prime Clocks to Quantum Factoring and Attention](https://substack.barbalinardo.com/p/part-2-from-prime-clocks-to-quantum).*

*Paper 2: [Catalan Criticality in the Prime-Leaf Tree Gas (arXiv:2612.21123)](https://arxiv.org/abs/2612.21123) and [code, Arb/Schur checks, and Lean 4 proofs](https://github.com/gbarbalinardo/primeleaf-catalan-criticality). Paper 1 preprint: [arXiv:2612.10941](https://arxiv.org/abs/2612.10941). Paper 1 and code, v0.4.0: [Zenodo](https://doi.org/10.5281/zenodo.25151661). I used AI tools for drafting, computation, formalization, and checks.*
