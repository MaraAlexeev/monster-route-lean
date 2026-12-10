# Independent review of silent levels

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

I find no gap in the trichotomy, the half-turn implication through the even oscillator, or the Moonshine probe example in [the argument](HairEnergyReason.md). The first unsupported inference would be **existence of a qualifying split in an arbitrary theory**. The draft correctly leaves this open. I have treated the subsequent private recognition arguments as separate inputs.

## Individual coefficients above one

[Krauel–Miyamoto, Theorem 1](https://arxiv.org/pdf/1501.00124#page=4) applies to the regular ambient algebra. The vacuum has both bracket weights zero and satisfies the final annihilation clause. Absolute locally uniform convergence of its trace therefore suffices. No rationality of either part is implicit.

On the central arc the unshifted first trace converges uniformly to its kernel contribution by summable domination, even if positive eigenvalues approach zero. The eta power and the Gaussian width give $`y^{-1/2}y^{3/2}/\sqrt{2a}=1/\sqrt{2n}`$. The zero-weight subtraction counts only the previous grade at $`b=n-1`$ and is exponentially negligible.

On the other arcs the two Dirichlet bounds give denominators $`O(\sqrt y)`$ and $`O_T(1/\sqrt y)`$ respectively. Thus both transformed heights are at least a constant times $`\sqrt y`$. The second vacuum costs only a bounded factor. Retaining eta's leading exponential leaves $`2\pi aY`$ in the exponent. After coefficient extraction the whole remainder is bounded by


```math
y^{-1/2}\exp\!\left(3\pi a/y+O_T(y^{-1/2})\right),
```


against a main term of order $`y\exp(4\pi a/y)`$. This is strict for every fixed $`a>0`$. The two-temperature subtraction kills equality at $`b=d/24`$ and has the right sign above it. Both temperatures stay fixed. This proves the claimed two-sided bound even at the strict endpoint.

## Charge one and the citations

The [recurrence proof](ForceMotion.md) controls total variation before cancellation. Common countable support and uniform polynomial bounds on the transformed compact arc preserve atomicity under averaging. A shrinking bump detects the vacuum defect even amid accumulating positive atoms. Recurrence then gives the required number of distinct preceding squares. For the half-integral character subtraction, cite also [the Virasoro notes, Example 7.2.6](https://academicweb.nd.edu/~pmnev/f22/CFT_book.pdf#page=247), which displays both embedding chains. Xu's Proposition 2.5 writes the explicit quotient for integral spin.

For the existence of a proper split, mention that the ordinary character is $`j-744`$, giving $`\dim V_2=196884`$. Before [the discrete extension theorem](https://arxiv.org/pdf/2609.00347#page=35), recall that complementary translation kills its zero space by the norm identity. The real generated subalgebra there inherits unitarity and is simple. [CKLW, Proposition 5.19](https://arxiv.org/pdf/1503.01260#page=40) permits adjustment of the resulting isomorphism for PCT.

## Identical probes

The two momentum terms project to distinct opposite lines related by inversion. The maximal-spin product sends the two zero magnetic weights to a nonzero monomial, also when the spins coincide. Both constructions stay at complementary energy zero under ambient translation.

Put $`k=n-p-q=r+s`$. Reversing the original pair multiplies its coefficient by $`(-1)^k`$ by skew symmetry against the primary. The translated coefficient in reverse order is therefore


```math
(-1)^r k!(-1)^k A=(-1)^s k!A.
```


The two mixed terms add. Explicitly, if $`Q`$ is the identical-probe amplitude and $`X,Y`$ are the translated inputs, then $`Q(X+Y)-Q(X-Y)=4(-1)^s k!A`$. At least one sign works regardless of either diagonal term. This needs the allowed superpositions and only claims sufficiently high outputs.
