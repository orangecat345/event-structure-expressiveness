# Estimating the resources of concurrent behaviour

**[Stability at zero price](../stability/README.md)** For the blind four-event system the log upper spectral value has right derivative 1 at zero. The cost of any positive record price exceeds the execution-only rate. Even subexponential width requires asymptotically more than 1.05 bits of control memory per copy.

**[A strict gap for graph selectors](selector.md)** Nonintegral fractional chromatic number forces a strict gap between the least point and the single-start rate. On the pentagon these values are $3.5$ and strictly above $3.554$, respectively. The four-event problem remains separate.

**[Single-start estimates with merger losses](slice-loss.md)** A weighted conflict graph gives a factor of at least $2.548$ when the endpoint maps on a recursively selected chain of background slices are injective. If the optimal rate is $5/2$, some such chain must have asymptotic mean weight loss of at least about $7.69\%$. The unrestricted growth rate is open.

**[Shared tables with multiple initial codes](multi.md)** Let $M_k$ count the fewest reachable codes when each history must retain at least $k$ distinct values across initial codes, with exact convergence for each start. The limit $b=\lim_k M_k/k$ is multiplicative and is the least point of the preorder testing all $k$ and all backgrounds. The upper spectral endpoint is unchanged. We obtain $M_k(X)=\lceil 5k/2\rceil$ while the single-start growth rate remains in $[5/2,3]$.

[Mathematical development](README.md) · [Certificates and worked estimates](estimates.md) · [Lean lemmas](Resource.lean) · [Reproduction log](results.txt)

We study finite event systems with fixed identities and local observations. Independent components may share an arbitrarily encoded controller. Let $K$ count reachable control values, $W$ count the maximum number of such values within a specified swap class, and $L$ count local observation permissions purchased at design time. The environment screens repeated occurrences. For a fixed price vector minimize $K W^\lambda 2^{\nu L}$. A separate objective requires $W=1$ exactly.

Products are independent systems. Sums are formal lists of separately priced experiments. Let $\mu$ be the selected cost extended linearly to lists. Write $F\preceq G$ if $\mu(FC)\le\mu(GC)$ for **every** independent background $C$ in the chosen library. Freezing and direct products give a Strassen preorder. The general duality theorem in [Zuiddam, Corollary 2.4](https://arxiv.org/pdf/1807.00169) then yields, for nonzero lists,

$$
\lim_{n\to\infty}\left(\sup_C\frac{\mu(F^n C)}{\mu(G^n C)}\right)^{1/n}
=\max_{\phi\in\Delta_\mu}\frac{\phi(F)}{\phi(G)} .
$$

The spectrum consists of normalized monotone semiring homomorphisms. Taking $G=1$ recovers the optimal asymptotic cost. Reversing the ratio gives the lower spectral endpoint. Each price vector defines its own preorder. The resulting supporting half-spaces recover the closed per-copy feasible region for log storage, log record width and observation count. Subexponential record width need not guarantee exact convergence.

The spectrum is a variational description. For computable lower certificates we group codes by the local states in which they may occur and constrain how each update key moves these groups. On the four-event example the conflict-only bound is 2. The transition LP gives $7/3$. Conditioning the paths on a single support test at the common endpoint raises this to $5/2$, matching the separate two-table argument for strict convergence. Exact rational primal and dual witnesses certify the LP relaxation. Its optimum need not be the cost of a controller.

For eight copies of this example with ten control bits, four local permissions still require at least 1,136 values. Five suffice with 864 values. Each permission lets a local b update read the occurrence of a. The general observation law holds at every width target.

Run `python -B verify_research.py` from the repository root. The Lean files prove selected order and counting statements. The spectral and semantic arguments are mathematical proofs in the notes. The LP certificates and block estimates have separate executable checks.
