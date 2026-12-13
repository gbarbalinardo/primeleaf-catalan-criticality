# What Was the Last Multiplication That Made 16?

*Giuseppe Barbalinardo · Da Vinci Labs, Berkeley, CA*

I'll give you four little wooden disks, each with a 2 penciled on it. Join them two at a time, multiplying as you go, until you have 16.

Now let me offer you a bet on the last multiplication. You take $4 \times 4$. I'll take $2 \times 8$, either way around.

To settle the bet, draw every way of putting parentheses around the four 2s, one per card. Keep left and right distinct, shuffle the cards and turn one over.

| Last multiplication | What you could have drawn | Cards |
|---|---|---:|
| $2 \times 8$ | $2 \times ((2 \times 2) \times 2)$ or $2 \times (2 \times (2 \times 2))$ | 2 |
| $4 \times 4$ | $(2 \times 2) \times (2 \times 2)$ | 1 |
| $8 \times 2$ | $((2 \times 2) \times 2) \times 2$ or $(2 \times (2 \times 2)) \times 2$ | 2 |

I win four times out of five. There are two ways to make the 8, and I can hang it on either side. You have just one way to make each 4.

What would you bet if I gave you a hundred disks? I'd still take a single 2 on one side, even if I had to give you **every other split**. My chance of winning is just over 50 percent.

In [*Prime-Leaf Tree Theory*](https://github.com/gbarbalinardo/primeleaf) I kept the assembly instructions that ordinary multiplication throws away. Each prime sits at a leaf, each multiplication makes a fork, and the last multiplication sits at the root. If you remember the wooden tiles and prime clocks from my earlier posts, we're back in the same workshop.

This time I want to show you what that crooked little deck of cards has to do with quantum entanglement, and how to make our bet fair by charging for the length of string in a hanging mobile. Along the way we'll follow two curves right across Riemann's critical line.

The paper is [*Catalan Criticality in the Prime-Leaf Tree Gas*](https://github.com/gbarbalinardo/primeleaf-catalan-criticality).

## 1. What you learn from one cut

Take a pair of scissors and separate the two branches at the root. I'll hide the right branch. You tell me the product hanging on the left.

If the whole tree makes 16 and you see a 2, you know I have an 8. You still don't know which of the two ways I built my 8. Part of the history belongs entirely to my side. How much do the two branches share?

Here's where the quantum mechanics comes in. Give every tree making the same integer an equal amplitude in a quantum superposition. This is the model's ground state for that integer. For any given left product, every way of building it pairs with every way of building its partner on the right. That whole block of combinations factors into a left state and a right state. In quantum mechanics we'd say each possible left product contributes one term to the Schmidt decomposition. **The entanglement entropy across the cut is exactly the entropy of the left product in our card game.**

Entropy measures how much you expect to learn when you turn over the card and read that product. A sure thing tells you nothing. An unlikely draw tells you quite a lot. On the five cards the probabilities of drawing a 2, a 4 or an 8 are $2/5$, $1/5$ and $2/5$. The entropy comes to 1.055 nats. I use natural logarithms throughout, so a fair coin gives $\log 2 \approx 0.693$ nats.

Now take an eraser to the disks. Leave one 2 and write 3, 5 and 7 on the others. The product is 210. Each of the five shapes comes in $4! = 24$ arrangements, so the odds on the *sizes* of the two branches haven't budged. But if I tell you the left side has two disks, you can now have 6, 10, 14, 15, 21 or 35. Before, you could only have 4. The entropy of the left product has gone from 1.055 to 2.522 nats.

That's the whole experiment. Keep the woodwork fixed and change the writing.

Now give every one of a hundred disks a different prime. You have more than $10^{30}$ possible left products. Give them all equal odds and you'd have 69.31 nats. We get just 17.75. Where did the rest go?

A split into two groups of fifty can put about $10^{29}$ different sets of primes on the left. But such an even split is rare. To see what matters at large sizes, count the whole range of splits where each side gets at least, say, a quarter of the disks. When you quadruple the size of a large tree, the chance of landing in that range roughly halves. With all primes distinct, the information in naming the primes on one side of such a split roughly quadruples. Multiply the two effects and the contribution **doubles**.

That's how a square root gets into the answer. The full calculation gives its coefficient as well.

| What you write on $k$ disks | Entanglement across the root, in nats |
|---|---|
| All 2s | Approaches $B = 3.360491\ldots$ |
| A single 3 among the 2s | Approaches the same $B$ with a smaller leading deficit |
| Half 2s and half 3s | Approaches about $4.642846$ |
| A different prime on every disk | Grows as $\sqrt{\pi k}$, even with $2^k-2$ possible left products |

Why does the half-and-half row stay bounded? Once you know the left branch has fifty disks, you only have to tell me how many of them are 2s. Fifty-one possible answers cover the whole deal. With any fixed number of prime species the entropy stays bounded, and if the proportions settle down, the entropy settles down too.

[FIGURE: fig1_entanglement.pdf]
*Figure 1. On the left, even the 58,786 trees making $2^{12}$ give just 1.987 nats, well short of the limit. On the right, follow the curve for all distinct primes as it pulls away from the three families using at most two kinds of prime.*

[BOX: Under the hood: why a single leaf wins the bet]

There are $C_{k-1}$ ordered shapes on $k$ leaves, where $C_m = \binom{2m}{m}/(m+1)$ is a Catalan number. Counting the shapes on either side gives the left leaf count $J$ the law

$$\Pr(J=j)=\frac{C_{j-1}C_{k-j-1}}{C_{k-1}}.$$

For $k>2$, a single leaf on either side wins with probability $2C_{k-2}/C_{k-1}=k/(2k-3)$. That's $100/197$ for our hundred disks.

For fixed $j$ as $k$ grows, the **left** probability tends to $q_j=C_{j-1}/4^j$. These weights sum to $1/2$. Counting both ends gives the smaller branch the limiting law $2q_j\sim j^{-3/2}/(2\sqrt{\pi})$, with infinite mean. For the entropy we keep track of which end was small, so $B=-2\sum_{j\ge1}q_j\log q_j$.

Given $J=j$, deal $j$ disks without replacement. The entropy of the left product equals the entropy of $J$ plus the average conditional entropy of the prime counts in that deal. This is the hypergeometric chain rule.

With two kinds of prime, a smaller branch of size $j$ adds at most $\log(j+1)$ nats. That's small enough to average against the $j^{-3/2}$ tail. In the half-and-half limit, the extra term is $2\sum_{j\ge1}q_j H(\mathrm{Bin}(j,1/2))\approx 1.282355$ nats.

For identical labels and for all distinct labels (a squarefree product), respectively, the expansions are

$$
\begin{aligned}
S_{\mathrm{bos}}(k)&=B-\frac{3\sqrt{\pi}}{\sqrt{k}}+O(k^{-1}),\\
S_{\mathrm{sf}}(k)&=\sqrt{\pi k}+C_{\mathrm{sf}}-\frac{11\sqrt{\pi}}{8\sqrt{k}}+O(k^{-1}),\qquad C_{\mathrm{sf}}=0.2646135\ldots
\end{aligned}
$$

[/BOX]

## 2. Give the branches hinges

Go back to the five cards for 16. Build each tree as a mobile, with a little brass hinge at every fork. Hold it by the root and let the four wooden 2s dangle below.

You can do two things to this contraption. **Twist a hinge** to exchange its left and right branches. Or **move a bracket** to turn $((A\times B)\times C)$ into $(A\times(B\times C))$, changing which pieces hang together.

Try making all five mobiles from the first one using only twists. You can get to four of them. The fifth, the one with a pair on each side, stays out of reach. You have to move a bracket to get there.

That's a little experiment in relaxation. Give each possible bracket move a rate of one and each twist a rate $\lambda$. Let the mobile rearrange itself at random. How long does it remember the shape it started in? The slowest relaxation time is the reciprocal of the **spectral gap**, the same gap that separates the ground state from the first excited level in our quantum Hamiltonian.

Turn the twist rate way up. By the time a bracket moves, you've lost track of which arm was on the left at every hinge. You can still tell a balanced mobile from a lopsided one. We call what's left of the tree when you forget left and right a *bush*. Our five cards give two bushes, and now you know why one carries four times the weight of the other.

At 22 leaves, forgetting left and right takes us from more than 24 billion ordered shapes down to 1,563,372 bushes. That's small enough to compute the first few energy levels. The comparison also works beyond the sizes we can compute. For **any fixed positive twist rate**, we prove that the gap stays within constant factors of the bush gap as the trees grow.

Can we put a speed limit on that relaxation? My favorite tool here is a piece of string.

Run a separate thread from each disk all the way back to the top, allowing one inch per edge, even where several threads travel together. The balanced mobile needs four lengths of two inches each. A lopsided one needs lengths of one, two, three and three inches. **Eight inches against nine.** Twist as many hinges as you like. You haven't changed the length of a single thread.

The total is called the *external path length*. Compare how much it varies across the whole collection of trees with how much a single move can change it. If the walk could forget everything very quickly, it would have to forget that length quickly too. This gives us an upper bound on the gap, even with the hinges spinning arbitrarily fast.

[FIGURE: fig2_fiber_dynamics.pdf]
*Figure 2. The ordered trees take us to 14 leaves, the bushes to 22. On the left, the thread measurement gives the variational bound. Its dashed asymptote falls like $1/\sqrt{k}$. On the right, the apparent exponent for the bushes keeps drifting as we add leaves.*

In the first paper, with trees up to nine leaves, the gap at equal rates looked close to $8.3/k$. If that fit held, multiplying the gap by $k$ would give a horizontal line at 8.3. Instead we get 8.05 at nine leaves, 7.78 at twelve and 7.68 at fourteen. The bush calculation lets us look further, but even there the slope is still moving. I wouldn't use either graph to pick the final exponent.

[BOX: Under the hood: how fast can the mobile relax?]

The Hamiltonian is $H_\lambda=L_\alpha+\lambda L_\sigma$, the sum of the bracket and swap graph Laplacians with the indicated rates. Its negative generates the continuous-time walk. For $k\ge4$, states odd under reflection of the whole tree have energy at least $2\lambda$.

In the infinite-rate limit the low-energy operator averages bracket moves over the ordered drawings of each bush. This gives half the Feynman-weighted nearest-neighbor interchange Laplacian, with stationary weight proportional to the reciprocal of the number of symmetries of the bush. Write $\Delta_\lambda(k)$ for the original gap and $\delta_k$ for the bush gap. For $\lambda>0$ we get

$$\max\left\{\Delta_0(k),\frac{\delta_k}{1+2/\lambda+\delta_k/(2\lambda)}\right\}
\le \Delta_\lambda(k)\le\delta_k.$$

The thread length as a trial function gives $\limsup_{k\to\infty}\sqrt{k}\,\delta_k\le(\sqrt{\pi}/4)/(10/3-\pi)\approx2.3110$. Together with the polygon-flip lower bound of Alev, Frishberg, Sarantis and Tetali, this puts any limiting gap exponent between $1/2$ and $1$, inclusive. If Aldous's conjecture for the walk with no twists holds, the exponent is $1/2$ for all these rates.

[/BOX]

So far we've measured the string and put it back in the drawer. A statistical physicist has another use for it. Put a price on every inch. The two bushes making 16 will then cost different amounts per card, even though they have exactly the same prime factors.

To see what that price changes, let's first do the accounting while the string is free.

## 3. Where the prime clocks take the trees

On a logarithmic ruler, cutting a stick for 2 gives you a length of $\log 2$. Lay it end to end with a stick of length $\log 3$ and you reach $\log 6$. Every way of building 6 uses the same total length, so if I call that length the energy, multiplication conserves energy at every join.

Give a tree making $n$ the usual Boltzmann weight $n^{-s}$, with $s$ the inverse temperature. Now add up the weights of **all** the trees, of every size and every product. That's the partition function of the prime-leaf tree gas.

Here's a shortcut. Look at the hook at the top of any mobile. Either a single prime hangs there, or you have two smaller mobiles, each chosen from the very same workshop. Call the sum for single primes $P$ and the sum for everything $Z$. The whole inventory fits on one line.

$$P(s)=\sum_{p\ \mathrm{prime}} p^{-s},\qquad Z=P+Z^2.$$

Start cold, where the weights are tiny, and warm the gas. The two solutions of that quadratic draw together. When the sum for single primes reaches a quarter, they meet. The total weight is still just a half, yet the mean energy has grown without bound. You can still draw a tree at random in proportion to its weight. Every tree you draw uses a finite length of wood, and yet the average length is infinite.

This is the **Catalan fold**, at $s=\sigma^*\approx2.597385$. Expand the solution $Z=(1-\sqrt{1-4P})/2$ and you get $P+P^2+2P^3+5P^4+\cdots$. There's our deck of five cards, sitting in the coefficient of the fourth power.

Now set the prime clocks turning. With $s=\sigma+it$, each prime contributes an arrow of length $p^{-\sigma}$ turning at speed $\log p$. Line them up head to tail. Every time the tip of the chain lands on the real number $1/4$, the same two solutions meet.

Pick one of those meeting points and move the target slowly to the right, from a quarter toward infinity. Adjust the two knobs, $\sigma$ and $t$, to keep the tip exactly on target. Plot the two readings on graph paper as you turn the knobs. **What trail does the pencil leave?**

At $t=0$ the arrows all line up. Your pencil slides left along the real axis from $2.597385\ldots$ toward 1. With the clocks running, the trail bends. To keep going past $\sigma=1$, where the ordinary prime sum ceases to converge absolutely, we follow its analytic continuation, keeping track of the branches of the logarithms along the way.

The ray from a quarter to infinity is the conventional branch cut of the Catalan square root. Our pencil has drawn its image under a local inverse of $P$, following that inverse as we go. We can even put tick marks on it. In Paper 1 I added loop corrections to the tree model. At a sequence of settings indexed by $N$, the corrected answer is a ratio involving Laguerre polynomials. It blows up at $N-1$ specific target values above a quarter. Each time the tip reaches one, we can mark a pole on our trail. As $N$ grows, the marks crowd together.

[FIGURE: fig3_branch_cuts_poles.pdf]
*Figure 3. Follow the two teal paths on the left toward the solid red diamonds. Both cross the vertical line at $1/2$. The open diamonds on three other paths are numerical candidates. The panel on the right counts poles per unit height in the region where the prime sum converges absolutely.*

Look at the lower teal path. It starts near $0.754+7.767i$ and heads across Riemann's critical line, where the real part of $s$ is a half. At the far end you'll find a point near $0.250+7.067i$. Double both coordinates and you land on $\rho_1$, the first zero of Riemann's zeta function above the real axis on that line. The other teal path starts near $1.544+10.012i$ and ends at $\rho_2/2$, near $0.250+10.511i$.

Why half a zero? Look at the first two terms of the formula that lets us carry the prime clocks past $\sigma=1$.

$$P(s)=\log\zeta(s)-\tfrac12\log\zeta(2s)+\cdots.$$

Approach a zero of $\zeta$ on the critical line. The real part of the first logarithm plunges toward **minus** infinity. Our target is going to **plus** infinity. At half of either of our two zeros it's the *second* logarithm that sees the zero, and the little minus sign in front turns the plunge around.

That sign is enough to suggest where to look. Connecting a particular starting point to a particular endpoint takes more work. With Arb interval arithmetic we covered each path with a chain of adjoining rectangles. There are 1,388 on the lower path and 381 on the upper one. In each rectangle we bound the curve between the points we could plot. That certifies both connections, including the crossings. The signs rule out a finite endpoint anywhere on the critical line as the target goes to infinity. The two paths show you can cross it all the same.

[BOX: Under the hood: two different ways to count poles]

For a fixed $N\ge2$ the loop setting is $h=-1/N$, and

$$Z_N(P)=P\,\frac{L_{N-1}^{(0)}(N/P)}{L_{N-1}^{(1)}(N/P)}.$$

Each regular path covering the full target interval gets one pole per target. To follow such a path we continue $P(s)=\sum_{m\ge1}\mu(m)\log\zeta(ms)/m$. At a finite endpoint in $\operatorname{Re}s>0$, the net coefficient of the singular logarithm must be negative, including any coincident terms. Nowhere on the critical line can that happen. Even at $s=1/2$, the pole of $\zeta(2s)$ gives a coefficient of $+1/2$.

For Figure 3's right panel we stay on the **principal Dirichlet branch**. Fix $1<\sigma<\sigma^*$, count all poles with multiplicity in $\operatorname{Re}s>\sigma$, $0<\operatorname{Im}s<T$, divide by $T$ and let $T$ grow first. This gives $D_N(\sigma)$. It's positive precisely when the smallest target lies *strictly below* $P(\sigma)$. The first $N$ for which this happens gives the staircase $N_c(\sigma)$ in the inset. Then, as $N\to\infty$, $D_N(\sigma)/(N-1)\to\kappa(\sigma)$, obtained by averaging the single-target density over the reciprocal Marchenko–Pastur law.

[/BOX]

## 4. What changes when you pay for the string?

Go back to the very first mark on each trail, the pole closest to the fold in the target plane. As we turn down the loop correction, that mark creeps toward the fold. I wanted to know what would happen in its place if we went back to ordinary trees and started charging for string.

Give a disk labeled $p$ a price of $z\log p$ per inch of thread. Each inch multiplies the tree's statistical weight by $p^{-z}$. On a mobile made entirely of 2s the bill is just the number of inches we measured in Section 2 times $z\log 2$. In the paper I call this the *depth-redshift* rule.

Hang two mobiles from a new hook. Every disk in both mobiles is now one inch farther from the top. You can pay for that extra inch simply by turning the inverse temperature from $s$ to $s+z$ in each of them. The inventory becomes

$$G(s,z)=P(s)+G(s+z,z)^2.$$

That one step to the right changes the calculation completely. Start far to the right, in the cold, where contributions are tiny. Work your way back one step at a time, squaring and adding the prime contribution. For every positive price, however small, the result stays smooth through the real fold.

One calculation has a genuine pole and the other stays finite. What would you see if you put both curves under a microscope near the fold? Turn down the two corrections, stretch the horizontal and vertical scales by the right amounts, and the two traces approach the same curve on any fixed interval short of the first pole.

[FIGURE: fig4_airy_unification.pdf]
*Figure 4. On the left, the two rescaled curves approach the same Airy profile, plotted with a minus sign. The inset shows how the small discrepancies shrink at different rates. On the right, the same depth-weighted function is sampled along two directions from the lower teal starting point in Figure 3. Only one of them shows a steep rise in this window.*

The common curve is the logarithmic derivative of the Airy function, the ratio of its slope to its height. Where the Airy function first crosses zero, its slope is still finite and nonzero. Dividing by that vanishing height gives you a pole. How does a function that's perfectly smooth manage to follow that curve?

On the real axis it builds a very steep wall. We locate it by marking the spot where $G$ reaches 1. Move a little farther into the warm side and the repeated squaring takes over. Once the value is large, every backward step roughly doubles the number of digits. That's how you can imitate a blowup and still be finite.

In the complex plane there's a further twist. We can locate points near the first Airy pole in the rescaled coordinates where **$G$ equals 2**, then prove double-exponential growth in magnitude as we step horizontally backward from those points within a neighborhood of the fold. Draw a line from the fold toward those escape points, and another toward the first Laguerre pole. At the lower teal starting point in Figure 3, the two directions end up nearly **53 degrees apart**.

[BOX: Under the hood: why the two curves agree, then part company]

At a simple fold $s_0$, write $q_0=-P'(s_0)$, $x=s-s_0$, $\alpha=(q_0z)^{1/3}$ using the principal root, and $\eta=(16N)^{-1/3}$. The two rescaled coordinates are

$$X_{\mathrm{red}}=\frac{q_0^{1/3}x}{z^{2/3}},\qquad
X_{\mathrm{loop}}=\eta\left(\frac{N}{P(s)}-4N\right).$$

Notice the different scales for width and height. For instance, writing $w(s)=G(s,z)-1/2$ gives

$$w(s)-w(s+z)=P(s)-\tfrac14+w(s+z)^2.$$

Near the fold a height of order $z^{1/3}$ over a width of order $z^{2/3}$ makes the change in one step, the linear change in $P$ and the square all of the same order. The limiting equation in scaled variables is $L'=X-L^2$.

Which solution? For the depth recursion, backward contraction selects the decaying Airy solution, giving $L=\mathrm{Ai}'/\mathrm{Ai}$. For the three starting points here we check that $P$ continues analytically along the horizontal ray to the right, $|P(s_0+x)|<1/4$ for every real $x>0$, and $\operatorname{Re}q_0>0$. For the loop equation, decay at positive infinity makes the same choice. On the real fold the scales match when $q_*z=1/(16N)$, where $q_*=-P'(\sigma^*)$. Figure 4 illustrates the approaches with independently chosen settings.

At the fold, with $c_A=L(0)\approx-0.729011$ and $c_{\mathrm{red}}\approx0.4896277325$, the two **rescaled** readings are

$$
\begin{aligned}
\frac{G(s_0,z)-1/2}{\alpha}&=c_A+c_{\mathrm{red}}\,\alpha+O(\alpha^2),\\
\frac{Z_N(1/4)-1/2}{\eta}&=c_A+\tfrac45\eta^2+O(\eta^4).
\end{aligned}
$$

The discrete step leaves a linear correction. Centering the Laguerre equation exactly at its turning point $N/P=4N$ removes the linear term on the loop side. That same centering explains the missing $N^{-1}$ term in the pole targets. The Catalan square root alone doesn't give that cancellation.

Write $a_1\approx-2.338107$ for the first Airy zero. On the real axis $G=1$ at a unique point

$$\sigma_1(z)=\sigma^*+\frac{a_1}{q_*^{1/3}}z^{2/3}+O\bigl(z\log(1/z)\bigr).$$

For the complex folds here, set $\phi=\arg q_0$. The first Laguerre pole approaches the fold at a limiting angle of $\pi-\phi$. For the first $G=2$ escape level, we prove the existence of points satisfying

$$G(s_z,z)=2,\qquad s_z=s_0+\frac{a_1}{q_0^{1/3}}z^{2/3}+O\bigl(z\log(1/z)\bigr).$$

Taking the cube root divides the phase by three, so the limiting escape direction is $\pi-\phi/3$. The signed turn is $2\phi/3$, or $-52.89^\circ$ in Figure 4. At finite $z$ the points can sit a little off that ray.

[/BOX]

## Back to the five cards

One reason I like small examples is that you can check them with your hands. It's a lot harder to tell, looking at a smooth curve through a million-state calculation, which parts of the picture you can trust.

The gap is a good example. Exact rational calculations isolate 54 gaps through twelve leaves to $10^{-35}$. The bigger runs use numerical Lanczos calculations. We still don't know the limiting exponent. And with the clocks, I would love to know whether following a trail higher up takes us to a third or a fifth of a Riemann zero.

I used several AI systems to help with drafting, computation, formal proofs and error checking. I reviewed the arguments, code and proofs myself. The Lean 4 library has 254 machine-checked public theorems plus nine private helpers. Among them are the finite counting identities behind the card game, the invariance of the thread length under a swap, and algebraic steps in the Airy calculation. The entropy algebra uses an abstract logarithm and the differential identities assume the stated scalings. The analytic limits, spectral inequalities and identification of the quantum probabilities are proved separately in the paper. The Arb and rational certificates have their own verifiers.

There's one loose end we can settle without any of that machinery. I owe you a fair bet.

Lay the five cards back on the bench. Your balanced mobile used eight inches of thread. Each of my four used nine. Set the string price to $z=2$. Every extra inch carrying a 2 now multiplies a card's statistical weight by $2^{-2}$, or a quarter.

So let's make the new deck. Keep my four cards. Give yourself four copies of the one with $4\times4$. Shuffle and draw.

Now it's a fair bet.

*Read [Catalan Criticality in the Prime-Leaf Tree Gas (PDF)](https://github.com/gbarbalinardo/primeleaf-catalan-criticality/blob/main/paper/catalan-criticality-prime-trees.pdf) or explore the [figures, data, code and proofs](https://github.com/gbarbalinardo/primeleaf-catalan-criticality). The first paper, [Prime-Leaf Tree Theory](https://github.com/gbarbalinardo/primeleaf), is archived as [v0.4.0 on Zenodo](https://doi.org/10.5281/zenodo.25151661).*
