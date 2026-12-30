# A rook board and two tetrahedra determine the movement of 24 cards

[Interactive drawing](https://maraalexeev.github.io/monster-route-lean/#two-drawings) · [Definitions](FromThreeStrings.md) · [Replay the count](TwoDrawings.py) · [The forward proof](Forward.md)

**What is forced?** Use the nine-point plane, labels, point switch, and translation of [Three strings on one space](FromThreeStrings.md). Leave the matrix on the 24 cards unspecified. If neighboring point switches commute, **every one of its 576 entries is forced**. Two drawings suffice. Mark the common line by itself, then mark that line and its two parallels.

The first drawing puts sixteen cards on a four-by-four board. The second puts the other eight at the vertices of two tetrahedra. Compare a vertex with itself and all six edges agree. Compare it with another vertex of the same tetrahedron and just two edges agree. They are the edge joining the vertices and the opposite edge. The other four edges disagree. This gives the diagonal and off-diagonal weights

$$
\frac{6}{8}=\frac34,\qquad \frac{2-4}{8}=-\frac14 .
$$

Below we derive why these six edges occur and why vertices on different tetrahedra give the same off-diagonal answer. This proves uniqueness **within the specified construction**. The [forward computation](Forward.md) and the [four-dot argument](Cancellation.md) establish commutation with different final checks. A short hand proof of that entire implication is open.

## One coefficient per pair of cards

Use right actions over the reals. Write $V$ for the origin switch and $T$ for translation by $\tau(x,y)=(x+1,y)$. The second switch $W=TVT^{-1}$ is at $\tau^{-1}v$. Use the prescribed signed permutation on short labels. On tensors keep the prescribed translation of bits and the six binary Fourier transforms, allowing any invertible matrix $U$ on cards. Any invertible action on the symmetric summand suffices here, provided $T$ preserves each family. We use the [one-point formula and closure of the short labels](FromThreeStrings.md#change-the-origin-using-six-lines).

Line sets add by symmetric difference. Let $n$ be the common line, $H$ its parallel class, and $X,Y,Z$ the triples of nonhorizontal lines through $v,u,w$, respectively. The six changed lines in the translated coordinates are $D=X+Y$. The mark $G$ lies in $X$. Write $M=n+X$, $N=n+Y$, and $e=Z+H+n$. Thus $e$ consists of the five lines outside $D$ other than $n$. Subscripts restrict a mask to the indicated lines. In particular $x_n$ is a bit.

Multiply $VW=WV$ on the right by $T$. We get

$$
VTV=TVT^{-1}VT .
$$

Choose $a=n$ or $H$. Take the entry from $d(a,b_a(c))$ to $d(a,b_a(d))$. Denote the two card names in the same plane by $x=\tau c$, $y=d$. Both endpoints have odd reading. The left side gives

$$
(-1)^{a\cdot(x+y)}\,U_{cd}/8 .
$$

Indeed both switches perform the odd exchange. Translation fixes the horizontal drawing, and all six changed bits in that drawing are zero.

On the right, apply $T$ to the input and $T^{-1}$ to the output to strip off the two outer translations. Neither contributes a sign. For the entries chosen below the intervening path either stays on short labels or is impossible. Its two point steps have absolute weight $1/8$ each. Every path therefore contributes its sign divided by $64$. We include the exterior sign $(-1)^{a\cdot(x+y)}$ in the path signs below. **Divide their sum by eight to obtain the required card entry.**

Here is the matching rule. Relabel the right endpoint's lines by $\tau$ so both lists refer to the same plane. The middle $T^{-1}$ swaps the first and second bits on $D$ and leaves all other bits in place. The left intermediate second mask on $D$ must equal the right first mask there, and conversely. The second masks off $D$ must agree. An admissible left intermediate label with the required $D$ part gives a unique right label by closure. Its sign from the swap counts common ones in the two first masks on $D$. The right endpoint calculations interchange $X,Y$ and the two marked lines. This follows also by the half-turn that conjugates $\tau$ to $\tau^{-1}$.

## First drawing · Mark the common line

Set $a=n$. For a row card and a column card meeting $D$ put

$$
\lambda=x_n,\quad \mu=y_n,\quad
\alpha=x_D+\lambda Y,\quad \beta=y_D+\mu X .
$$

The transformed left endpoint is $(n+\alpha,b)$ with $b=x\cap e$. This follows from $t(n)=0$ in the [offset formula](FromThreeStrings.md#draw-24-cards). The right first mask, after relabeling, is $n+\beta$.

A card avoiding $D$ gives an odd reading after transport, and one meeting $D$ gives an even nonzero reading. When exactly one meets $D$, one endpoint enters the tensor space and the other stays short. No path connects them. This accounts for all 256 zero entries.

### A board with sixteen squares

Index the three directions by $1,2,3$, with $g$ the marked direction. Add a fourth symbol $\ast$ with $X_\ast=Y_\ast=0$. Write brackets for a truth value in the binary field. The [list of cards](FromThreeStrings.md#draw-24-cards) gives the following row and column labels, each appearing once.

$$
\begin{aligned}
\alpha_{ij}&=X_i+Y_j+[i=\ast]D, & \lambda&=[i=\ast]+[j=g],\\
\beta_{kl}&=X_k+Y_l+[l=\ast]D, & \mu&=[k=g]+[l=\ast].
\end{aligned}
$$

Their dot product is $[i=k]+[j=l]$ modulo two. It is one precisely when a rook can move between the two squares in one move. The actual column footprint

$$
z_{kl}=y_D=(X_k+[k=g]X)+(Y_l+[l=\ast]Y)
$$

runs over a product of two four-element affine planes, all subsets of $X$ omitting $G$ and all odd subsets of $Y$.

**Check of the offset.** For ordinary indices let $r(i,j)$ be the third parallel if $i=j$, and the two other lines through $X_i\cap Y_j$ otherwise. The offset of a singleton $X_i$ is zero, and that of $Y_j$ is $r(g,j)$. The polar term of two singletons is the sum of all cards containing both. For two $X$ lines it is $n$ if neither is $G$, and zero otherwise. For two $Y$ lines it is $n+e$. For $X_i,Y_j$ it is $r(i,j)+r(g,j)$. In the last case with $i\ne g$ the cards are two partition cards and the bracketed parallel classes or pencils from $(i,j)$ and $(g,j)$. The three $r(i,j)$ for fixed $j$ sum to $e$. Expanding gives this small table.

| Row mask $\alpha$ | $X_i$ | $X_i+Y_j$ | $X+Y$ | $X+Y+Y_j$ |
|---|---|---|---|---|
| $t(\alpha)$ | $0$ | $r(i,j)$ | $0$ | $e$ |
| Number of rows | 3 | 9 | 1 | 3 |

The second line is also $x\cap e$ directly from the cards. Thus $b=t(\alpha)$.

### Why the signs agree on the two paths

Write $a'=n+\alpha$. Exactly two avoiding cards, $H$ and $n+Z$, have $n$ bit one. The rest of the eight-card set $O$ selected by $a'$ are the six rook neighbors of $(i,j)$, because $a'\cdot y=\alpha\cdot\beta$. Hence its block sign is positive.

Let $S$ be those six footprints, and $S_0$ the neighbors of $(g,\ast)$, precisely the six footprints with $\mu=1$. Different centers have two common neighbors. These are the two remaining cells of a shared row or column, or the other two corners of a rectangle. Equal centers have six. Consequently

$$
d_0=\sum_{z\in S\cap S_0} z=z_{ij}+z_{g\ast},
\qquad S+d_0=S_0 .
$$

Here the last addition translates every member. The six neighbors sum to zero, since their offsets are the three nonzero row offsets and the three nonzero column offsets.

Write $O_n$ for the cards of $O$ containing $n$. There are four or eight. The sum of all eight cards in the deck containing $n$ is zero. Expanding the pair term of $t(n+\alpha)$ therefore gives

$$
t(a')+b=\sum_{c\in O_n} c,\qquad t(a')_D=d_0 .
$$

Thus the endpoint $b$ corresponds to $O_n$ and $t(a')_n=0$. For an intermediate second mask $b'$ corresponding to an even subset $E$ of $O$, the quadratic sign bit is

$$
q(E+O_n)=q(E)+\lvert E\cap O_n\rvert=b'_n\pmod2,\qquad q(E)=\lvert E\rvert/2\pmod2 .
$$

The right kernel has the same sign, since the middle swap never touches $n$.

### Why precisely two paths occur

We require $b'_D=\beta$. This mask is odd on $Y$. Hence $E$ takes an odd subset $J$ of the six neighbors and one of the two avoiding cards. Choose $H$ by taking complements if necessary. Clear the marked bit by adding $q(E)X$ to $b'_D$. The result is

$$
z=d_0+\sum_{j\in J} z_j .
$$

There are 32 odd subsets. Only the full six and the empty set are even subsets summing to zero. Indeed four summing to zero would leave two distinct elements with zero sum. Complementary choices of $J$ therefore give each of the 16 footprints twice. These choices remain distinct because both contain $H$ and omit $n+Z$.

The cleared bit $q(E)$ is one for a singleton or a five-set, exactly when $z\in S+d_0=S_0$. It is therefore $\mu$, as required. This verifies the full mask, including the marked bit.

The middle phase is $\alpha\cdot\beta=x_D\cdot y_D+\lambda+\mu$. The last two terms cancel the exterior sign. The two paths contribute equally, forcing

$$
U_{cd}=\frac14(-1)^{x_D\cdot y_D}.
$$

## Second drawing · Mark all three parallels

Set $a=H$ and use the eight avoiding names on either side. They split into two tetrahedra

$$
T_0=\{0,Z_1,Z_2,Z_3\},\qquad
T_1=\{m,h,H,n+Z\},
$$

where $m,h$ are the two horizontal lines other than $n$. Each tetrahedron sums to $Z$. The vertex letters on the interactive figure are local labels for these cards. Here a tetrahedron means four vertices with their six edges.

For $x\in T_i$, $y\in T_j$, the left first mask is $a_i=H+X+(1+i)Y$. Its octad consists of $T_i$, the three bracketed nonhorizontal parallel classes, and $N$. Let $L$ denote the bracketed parallel class in direction $g$. The offset $t(H)$ consists of all lines except $X$. Direct substitution gives the following endpoint data.

| $i$ | $a_i$ | $\epsilon_i$ | $d_i=t(a_i)+L$ | Subset representing the endpoint |
|---|---|---|---|---|
| 0 | $H+X+Y$ | 1 | $e$ | $\{L,x\}$ |
| 1 | $H+X$ | 0 | $H$ | $\{L\}\cup(T_1\setminus\{x\})$ |

To check the table with the [line numbering](FromThreeStrings.md#one-coefficient-selects-the-sign), $L=3145$, $t(H)=3511$, $t(a_0)=1375$, and $t(a_1)=3150$. The endpoint second mask is $d_i$ plus the sum of the tetrahedral cards in the last column.

The four cards outside the tetrahedron have distinct nonzero $D$ restrictions with only their full sum zero. To match $b'_D=Y+(1+j)X$, clear the $G$ bit. This leaves $Y$. The offset restricts to $L_D$, so up to complement we need $E=\{L,N\}\cup F$ with $F$ an even subset of $T_i$. The $G$ bit gives

$$
\lvert F\rvert/2=1+i+j\pmod2 .
$$

The second mask outside $D$ is $d_i+jn+\sum F$. On the right it is $d_j+in+\sum F'$.

* **Same tetrahedron.** Both subsets are edges. Their sums agree precisely for the same edge, since the tetrahedron has distinct vertices and nonzero total. The kernel bit at $x$ is $i+[x\in F]$, by taking the symmetric difference with the endpoint in the table. Multiplying the two signs gives $+1$ for an edge touching both vertices or neither, and $-1$ for an edge touching just one.
* **Different tetrahedra.** Each subset is empty or full. Empty matches full because $d_0+d_1+n=Z$. The quadratic bit is $1+i+[F\text{ full}]$, equal at the two ends. The two block signs are opposite. Both paths contribute $-1$.

In both cases the middle phase $(X+(1+i)Y)\cdot(Y+(1+j)X)=i+j$ cancels the exterior sign. The corrected sum is $8[x=y]-2$. Hence

$$
U_{cd}=[x=y]-\frac14 .
$$

This completes the determination of all three blocks. The only possible matrix is exactly the [reflection on eight cards and the signed transform on sixteen](FromThreeStrings.md#change-the-origin-using-six-lines).

[TwoDrawings.py](TwoDrawings.py) reconstructs the entries using only the short paths, then compares the answer to the proposed matrix. Run it with [ThreeStringAction.py](ThreeStringAction.py) alongside it. [Exact counts](TwoDrawings.txt) · [What the argument still leaves open](Forward.md)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
