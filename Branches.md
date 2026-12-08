# Why the mirror has to reveal a new symmetry

## The idea

Suppose you build Moonshine again by taking a symmetry of Moonshine itself. The old and new constructions share a collection of pieces, the ones the symmetry leaves fixed. It is tempting to start by matching each shared piece to itself, then work out how to match the others.

**That cannot work.** Even if the two constructions give exactly the same theory, no identification can keep the shared pieces in their original places point by point.

Here is how the shared pieces give the game away. Bring two insertions together and record the result as a power series in their separation. The individual insertions can change under the symmetry, but we choose them so that their changes cancel. Everything we measure in the series is therefore fixed. The series records the fractional part of an exponent. We can recover its fractional part exactly, and it tells us which twist we are in. An ordinary piece always gives an integer. No relabelling that respects the original placement of all the fixed pieces can remove the difference.

This explains a feature of the [two-circle argument](Comparison.md). There we enlarge the theory, reflect it and come back to the shared pieces. The symmetry we are looking for on those pieces **must fail to extend** to the original theory. Conjugating by a familiar symmetry of the whole theory will never suffice.

## The result

Let $V$ be simple, $g^N=1$, and $U=V^g$. Write $T$ for a $g^i$-twisted module. Pick any vector $x$ and any linear functional $f$ with $f(x)\ne0$. For $w\in U$ and $l\in\mathbb Z$, record

$$
L(w,l)=f(w_l^T x).
$$

**Theorem.** These numbers determine $g^i$ among all powers of $g$. In particular, for two distinct powers, every intertwiner between subspaces stable under the fixed algebra is zero. This works without irreducibility of the twisted modules.

For the application take $i=1$. Suppose $J$ embeds $V$ into another theory $W$. If the same numbers can be read as ordinary matrix coefficients of $J(w)$ on $W$, then $g=1$.

## A formal series remembers a fraction

If $F(X)\ne0$ and both

$$
P=(1+X)^\alpha F,\qquad Q=(1+X)^\beta F
$$

are polynomials, then $\alpha-\beta=\deg P-\deg Q$. All powers here mean formal binomial series. Put $D=(1+X)d/dX$. The product rule gives

$$
(DP)Q-P(DQ)=(\alpha-\beta)PQ.
$$

Read the coefficient at degree $\deg P+\deg Q$. This proves the formula even when the top terms on the left cancel. There are no analytic continuation or convergence assumptions.

## Finding a nonzero series

Take a nonzero eigenvector $v$ of $g$ with eigenvalue $b$. As $u$ varies in the opposite eigenspace and $m$ varies over the integers, the products $u_m v$ span $U$. Indeed, allowing arbitrary $u$ gives all of $V$ by simplicity and the single-mode spanning identity. Averaging onto the fixed space retains precisely the opposite phase.

In particular the products span the vacuum. Since $L(\mathbf1,-1)=f(x)\ne0$, choose $u,m$ with $L(u_m v,-1)\ne0$. Take $p\ge m$ large enough that $u_jv=0$ for $j>p$. Put $t=m-p-1$ and form

$$
F(X)=\sum_{n\ge0}L(u_{p-n}v,t+n)X^n.
$$

The coefficient at $n=p-m$ is nonzero. Every input to $L$ belongs to $U$.

## Where the polynomial comes from

Write $\zeta=e^{-2\pi i/N}$ and let $g^i u=\zeta^a u$. In the mode convention used here, choose $k$ sufficiently large with $k+a\equiv0\bmod N$. For large $n$, twisted Jacobi gives

$$
\sum_{j=0}^{n}\binom{k/N}{j}
L(u_{p-n+j}v,t+n-j)=0.
$$

To see why, take the three Jacobi indices $p-n$, $k/N$ and $t+n-k/N$. In one order of the two insertions the modes of $u$ acting on $x$ are already too high, by the choice of $k$. In the other order the modes of $v$ acting on $x$ become too high as $n$ grows. The iterate is all that remains. Its terms past $n$ vanish by the choice of $p$.

The displayed sum is exactly the coefficient of $X^n$ in $(1+X)^{k/N}F$. Hence this product is a polynomial. The fractional part of $k/N$ recovers $\zeta^a=b^{-i}$. Repeating for every occupied eigenvalue $b$ determines the action of $g^i$ on a spanning set, proving the theorem.

For ordinary fields the same Jacobi argument has an integer exponent. If a placement of $U$ extends to $J$ on $V$, we can carry the entire calculation across $J$, including both insertions. The exponent comparison then forces the generator to act trivially. In an actual move the first twist is by $g$ itself, of order at least two. Projection onto the first sector provides the matching nonzero matrix coefficient, giving a contradiction.

## What Lean checks

[BranchDetection](VOAProof/BranchDetection.lean) proves recovery of the twisting power and vanishing of intertwiners between different powers. [Nonextension](VOAProof/Nonextension.lean) treats ordinary insertions, every actual cyclic move from a simple source, and the restriction of the reflection in the auxiliary construction. The proof explains why the new symmetry is needed. Constructing it in general remains part of the [route problem](README.md#what-still-needs-proof).

## How many pieces are there?

Now use the generator $g$ itself and take its actual order $N$. Think of the energies of the first twist as marks on a clock. Moving one whole energy unit goes once around the dial. There are $N$ possible positions, measured from the lowest energy. Does each position actually occur? Can a position hide several independent pieces?

[GeneratorSectors](VOAProof/GeneratorSectors.lean) answers both questions. For a strongly rational source and any irreducible lowest $g$-twist with bottom weight $h$, put

$$
M_j=\bigoplus_{m\in\mathbb Z}T_{h+j/N+m},\qquad 0\le j<N.
$$

**All $N$ pieces are present.** Their direct sum is the entire twist. Each is irreducible under the fixed algebra, and no two are equivalent. In fact a single nonzero vector in one piece generates that whole piece by taking linear combinations of single modes of fixed states.

### Why there are no missing positions

First look in the original algebra. Mark $i$ if the eigenvalue $\zeta^i$ occurs. Zero is marked because the vacuum is fixed. If $i$ and $k$ are marked and $i\ge k$, then $i-k$ is marked. Indeed, choose a nonzero vector of phase $k$. Acting on it by single modes spans the algebra. To reach phase $i$ we must use some state of phase $i-k$.

Let $m$ be the smallest positive mark. It exists since $N$ is marked. Repeated subtraction shows that $m$ divides every mark, including $N$. Then $g^{N/m}$ fixes the whole algebra. Since $g$ has order exactly $N$, we get $m=1$. Subtracting one from multiples of $N$ now gives every mark.

Next, every nonzero state acts by at least one nonzero mode on a chosen bottom vector of the twist. Otherwise the states annihilating that vector by every mode would form a nonzero proper ideal by twisted associativity. The allowed mode indices of a state of phase $j$ put its output in $M_j$. This proves nonvanishing in every position.

### Why each position is one piece

Modes shift the fractional part of the energy by a definite amount. Thus the sum of these spaces is stable under the entire source. It contains the bottom vector, so it is the entire twist. The sum is direct because the weights of different pieces are disjoint.

Take any nonzero vector in $M_j$. By irreducibility and [single-mode spanning](VOAProof/TwistTuple.lean), every other vector is a linear combination of single modes applied to it. Project back to $M_j$. Only the integral modes survive. Only fixed states contribute to those modes. This proves the stronger generation statement. Finally a map respecting the fixed algebra must respect the energy operator, which belongs to its action. Disjoint weights rule out a nonzero map between different pieces.

In the [Fricke case](Temperature.md#when-does-a-move-return-to-leech) this has a visible consequence in the ordinary counting function. In **each** residue class modulo $N$ there is some weight with nonzero trace. The proof gives no uniform bound on how long one must wait.

## When two positions on the clock coincide

There is a complication at composite order. For example, suppose the symmetry has order six. In the twist by its square, the six pieces have fractional energies

$$0,\quad 1/3,\quad 2/3,\quad 0,\quad 1/3,\quad 2/3.$$

A clock that only shows the fractional energy loses half the information. What tells the two copies of each reading apart?

A second measurement works. The original symmetry acts on the twisted space by a linear operator $R$. In the twist by $g^i$ it satisfies

$$R^n=1,\qquad RY(u,z)=Y(gu,z)R,\qquad R^i=e^{-2\pi\mathrm i L_0}.$$

For a power that generates a proper subgroup, the definition of a move supplies this operator. For a generator, [PowerSectors](VOAProof/PowerSectors.lean) constructs it. Rotation by a full negative turn implements $g^i$ by the support rule for twisted modes. Raise that rotation to an inverse of $i$ modulo $n$. Its fixed space is exactly the integral part selected by the move.

Write $M_{i,j}$ for the space where $R$ acts by $\exp(-2\pi\mathrm i j/n)$. The last equation gives

$$\operatorname{wt}(M_{i,j})\equiv ij/n\pmod{\mathbb Z}.$$

The theorem `sector_row` starts with the original sector of an actual move. It keeps the projection from the destination and identifies its image with $M_{i,0}$. It proves that the row is a direct sum of $n$ nonzero pieces, each simple for the fixed algebra, and that distinct columns admit no nonzero intertwiner. This assertion concerns the pieces in the move. A classification of all modules for the fixed algebra would be a further theorem.

### How the second measurement works

Start with any nonzero vector in one column. Single modes of the original algebra span the entire row from it. To reach a specified column, average each output against its desired phase. The covariance equation moves that average onto the input state, where it picks out exactly the difference of the two phases. Every phase of the source occurs, and a nonzero state cannot kill our vector at every mode. This proves that every column occurs. Staying in the same column uses only fixed states.

Now suppose a map between two columns respects fixed-state modes and carries $x$ to a nonzero $y$. Act on $(x,y)$ by the same modes in the two copies of the twist and take their span. Project each coordinate back to its original column. Averaging shows that the map still relates the two projections.

If the span contained $(0,v)$ with $v\ne0$, irreducibility would give $(0,y)$, contradicting that relation. The span is therefore the graph of an endomorphism of the whole twist. Restrict it to the finite-dimensional bottom space and take an eigenvector. Its eigenspace in the whole twist is stable under every mode, so it fills the twist. The endomorphism is scalar. In particular $x$ and $y$ have the same phase.

This proves an action of the entire original algebra across each row. The destination also gives products along column zero. A product between two arbitrary rows and columns still needs a construction.
