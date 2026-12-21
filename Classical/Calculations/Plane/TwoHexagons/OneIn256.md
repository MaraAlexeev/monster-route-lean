# One path and 255 partners

[Draw the switches](Guide.md#draw-the-group) · [Eight known positions](EdgeSize.md#two-products-of-rows) · [Exact arithmetic](one_in_256.py) · [Transcript](one_in_256.txt)

**A proposed shortcut to the order of the Monster.** How many ways can a path of three edges reach the last, uncounted part of the graph? Count all the paths with two far turns. The ones that finish too close to home come in packets of 256. To see why, draw one triangle and change a single endpoint.

![The middle triangle stays fixed. One path with an order-three product gives 255 paths with order-six products.](OneIn256.svg)

The key is that **the cube of the new endpoint product recovers the switch we used**. This gives the last-step count without classifying the intersections of two large fixed sets. A sum of squares then proves that every remaining destination receives the same number of paths. Two tests modulo seven show that these destinations form a single orbit and the endpoint products have order three.

## What we use

Work in the [eighteen-switch graph](Guide.md#why-the-graph-ends) after the proof of finiteness and separation of vertex labels. Write the same letter for a vertex and its involution. Adjacent vertices commute. If $x,y$ are adjacent, then $xy$ is a vertex adjacent to both, and the three form a **short triangle**. Use $x^y=y^{-1}xy$.

We take as inputs the [first eight positions and their five products](EdgeSize.md#two-products-of-rows), the [local link estimates](ElevenMod37.md#two-spectral-intervals) and the [restriction on three steps](ThreeSteps.md#a-restriction-on-the-remaining-paths). This includes the separate [noncollapse calculation](Switches.md). We assume neither the order of the full group nor the number of orbits beyond the first eight.

| Symbol | Position of a pair |
|---|---|
| $I,A,C$ | Same vertex, adjacent, commuting nonneighbors at distance two |
| $B$ | Ordinary braid at distance two, product of order three |
| $M,F$ | Marked and far turns, both of order four |
| $S$ | Product of order six at distance two |
| $E$ | Known order-five orbit at distance three |
| $U$ | All remaining pairs, provisionally pooled |

If $x,y$ have a far turn, their [unique middle](EdgeCommuting.md#the-two-unique-middles) is $(xy)^2$. For a six it is $(xy)^3$. We will use the [signed turn table](EightTurns.md#restore-the-signs) in the link of a vertex to tell the two kinds of order four apart.

## The triangle count

Take a path $s,t,p,j$ with both turns far, so $F(s,p)$ and $F(t,j)$. Then

$$
(sp)^2=t,\qquad (tj)^2=p .
$$

On the triangle $t,p,tp$, conjugation by $s$ interchanges $p,tp$ and fixes $t$. Conjugation by $j$ interchanges $t,tp$ and fixes $p$. Thus $sj$ acts as a three-cycle. Its order is divisible by three. Among the first eight positions, **only $B$ and $S$ can be the endpoint relation**.

**Start with a braid.** Given $B(s,j)$ and $t$ adjacent to $s$ and far from $j$, the [braid chart](TwelveLetters.md#a-smaller-counting-problem) says that $t$ is a negative circle. Here this means $t=sW$, with $W$ a positive circle in the link of $s$. The [31,671 common neighbors](OneDot.md#4-the-braid-has-exactly-31671-middles) of $s,j$ are the old dots in this chart. They commute with $s$. An old dot therefore commutes with $t$ exactly when it commutes with $W$. There are [255 such dots](CircleProducts.md).

All these starts give paths with both turns far. In the four-letter calculation take

$$
 s=(12),\quad j=(23),\quad W=(34),\quad t=(12)(34).
$$

The middle $p=(tj)^2$ is $(14)(23)$ and $(sp)^2=t$. Thus the turn in the link at $t$ is far. The [marked case](FiveLetters.md#the-short-triangle) cannot have the middle as its square.

**Change one end.** Choose any of the 255 common neighbors $k$ just described. It commutes with $p=(tj)^2$ too. Replace $s$ by $sk$.

* The point $k$ cannot be $t$ or $p$ because the two turns are far. It cannot be adjacent to $t$, since $p$ is the unique middle of $t,j$. Thus $k,t$ commute without being adjacent and have common neighbor $s$. The [quartet rule](Commuting.md#four-choices-at-a-time) makes $sk$ adjacent to $t$.
* Since $k$ commutes with $s,p$, we have $(skp)^2=(sp)^2=t$. The first turn stays far and the second has not changed.
* The new endpoint product is $(sj)k$ with commuting factors of orders three and two. It has order six, and its cube is $k$.

**Undo it.** Start instead with any path of the same kind whose endpoints $r,j$ are in position $S$. Put $k=(rj)^3$. This is their common neighbor. It fixes the middle triangle pointwise because $rj$ acts there as a three-cycle. The same quartet and square arguments show that replacing $r$ by $rk$ preserves both turns. The endpoint product is now $(rj)^4$, of order three, with common neighbor $k$. It is an ordinary braid. The recovered $k$ is one of the 255 choices. These operations are inverse.

**Eight bits.** The choice of $k$ has a geometric meaning. The [255 old dots on a circle](Chain.md#the-255-set) are the nonzero vectors of a binary symplectic space of dimension eight. Label the original path by the zero vector and the path starting at $sk_v$ by the vector $v$ of the chosen dot. Conjugation by any $k_u$ fixes $s,t,p,j$ and acts on the labels by

$$
v\longmapsto v+\langle u,v\rangle u .
$$

So a packet has its own concrete symmetry. Split the eight bits into two groups of four to draw the square in the figure. Its rows and columns depend on the basis. The zero and the alternating pairing do not.

**Subtract.** Read the path backwards. Fix the far turn $j,p,t$ and vary the last vertex $s$. The entire bijection above keeps $j,p,t$ fixed. There are $46{,}227{,}456$ choices of $s$ giving another far turn, twice the [folded far count](SevenPlus.md). Exactly $139{,}776$ choices adjacent to $t$ give $B(s,j)$ by the $(BA)_F$ [entry](EdgeSize.md#two-products-of-rows). The four-letter check shows that all of these do give a second far turn. Remove one packet of 256 for each of them.

$$
 \boxed{46{,}227{,}456-(1+255)\,139{,}776=10{,}444{,}800}.
$$

Conversely, a far first turn and a residual endpoint force a far second turn by the three-step restriction. So the displayed number is precisely the input needed to count the last position.

## Count the vertices before proving transitivity

The path count is the only new geometric input required for the order calculation below.

**Triangle totals.** Use the same letters for the relation matrices. Let $n=k_A$ be the degree, $k_i$ the size of row $i$ about a vertex, and $N_0$ the sum of the first eight sizes. For fixed $s$ put

$$
T(i,l,h)=\sum_{j\in h(s)}(il)_{sj}.
$$

These totals are symmetric in the three sides by counting over all initial vertices. When $h=U$ this is a sum over the entire remainder. We have proved the second of the two equations

$$
T(A,M,U)=0,\qquad T(A,F,U)=10{,}444{,}800\,k_F .
$$

The first is the marked-turn exclusion. Use [the twelve equations](NineRows.md#the-triangle-counts) from $C(AX)=A(CX)$ at $M,F,S,E$ for $X=A,C,B$. With the two above, the [integer calculation](NineRows.md#a-small-arithmetic-certificate) leaves 78 nonnegative candidates. Use **only the determinant test** from [One minor](OneMinor.md#group-the-order-fours-together). The form $I-32C/k_C+31J/N_0$, with $J$ all ones, is positive semidefinite by the link bounds. Its restriction to the two indicators of $M\cup F$ and $S\cup E$ must have nonnegative determinant. Exactly one candidate passes. This uses no individual entry on $U$.

**Upper bound.** Put $\lambda=5n/47$ and let $v$ take the following values on the nine rows around $s$, in the order $I,A,C,B,M,F,S,E,U$.

$$
v=(756,84,-12,27,12,0,3,6,0).
$$

The totals just determined give $Av=\lambda v+4(n-\lambda)\mathbf1$ on the first eight rows. The last coordinate of $v$ is zero, so this suffices for the inner product with $v$. Write $W=\sum_j v_j>0$ and $N$ for the total number of vertices. On the orthogonal complement of constants the [upper bound](ElevenMod37.md#two-spectral-intervals) for $A$ is $\lambda$. Therefore

$$
4(n-\lambda)W=\langle v,(A-\lambda I)v\rangle\le (n-\lambda)W^2/N.
$$

**Lower bound.** Take a residual pair $s,j$ and any $t$ adjacent to $s$ and far from $j$. Put $p=(tj)^2$. Both turns in $s,t,p,j$ are far. Now

$$
s^p=st,\qquad j^p=j.
$$

Indeed $(sp)^2=t$ and $p$ is adjacent to $j$. Thus $t\mapsto st$ injects the neighbors of $s$ far from $j$ into the neighbors of $s$ residual to $j$. This argument works even when we do not know the order of $sj$.

Only $F,S,E,U$ are possible for a neighbor of $s$ relative to $j$, by support of the five products and the marked-turn exclusion. Write $x,y,z$ for $T(A,i,U)$ at $i=F,S,E$ respectively. The injection gives at least $x$ more contributions from $U$. Summing over residual $j$ gives

$$
N_0+\frac{2x+y+z}{n}\ \le\ N\ \le\ W/4 .
$$

The bounds agree at **97,239,461,142,009,186,000**. In particular $k_U=91{,}569{,}524{,}834{,}304{,}000$. Multiplying by the [one-vertex stabilizer order](OneDot.md) gives the order of the even subgroup

$$
2^{46}3^{20}5^9 7^6 11^2 13^3\cdot17\cdot19\cdot23\cdot29\cdot31\cdot41\cdot47\cdot59\cdot71 .
$$

The full presentation has twice this order. **The order calculation is complete here**, subject to the stated inputs.

## Why every remaining endpoint gets equally many paths

Fix $s$ and consider the neighbors of $j\in U(s)$. The injection with $s,j$ interchanged is onto for every pair, since all the deficits are nonnegative and sum to zero. If $f$ neighbors are in $F(s)$, exactly $f$ are in $U(s)$. Let $h,l$ count those in $S(s),E(s)$. Equality in the upper bound makes $v-4\mathbf1$ a $\lambda$-eigenvector, so the equation for $Av$ now holds at $j$ too. Hence

$$
2f+h+l=n,\qquad 3h+6l=4(n-\lambda).
$$

As $f$ varies, the counts in $F,S,E,U$ have slopes $1,-4,2,1$. It remains to rule out any variation at all.

Write $e_s$ for the indicator of $s$. Consider three vectors

$$
a=A(A^2e_s),\qquad b=A(ACe_s),\qquad c=A(C^2e_s).
$$

The columns inside parentheses are known and vanish on $U(s)$. Thus on $U(s)$ the vectors $a,b,c$ are affine in $f$, with slopes given by taking the $F$ entry minus four times the $S$ entry plus twice the $E$ entry of each column. The [product table](EdgeSize.md#two-products-of-rows) gives respectively

$$
-3,\qquad 55{,}575,\qquad 2{,}598{,}885 .
$$

Since $A,C$ commute and are symmetric, $\langle a,c\rangle=\langle b,b\rangle$. Replace all three vectors on $U(s)$ by their respective means. **The same identity holds for the means**, by direct arithmetic. Here is how to check this without assuming that the last row is constant.

* Form the nine-by-nine matrix $R$ of average neighbor counts. In row $i$, column $l$ use $T(A,l,i)/k_i$ for $l=M,F,S,E$. Use the known products for the first four columns, then subtract from $n$ to get the last column.
* Apply $R$ to the three columns inside parentheses above, each written using its nine values. Take the inner products with weights $k_i$. Both give `774766663090578963755871295733562330440496000000`.

Subtract the identity for the means from the full identity. On the first eight rows the vectors have not changed. On the last row the linear deviations sum to zero. This leaves

$$
\bigl(-3\cdot 2{,}598{,}885-55{,}575^2\bigr)
\sum_{j\in U(s)}(f_j-\bar f)^2=0 .
$$

The coefficient is strictly negative. Thus every endpoint receives exactly $\bar f=x/k_U=143{,}127{,}000$ paths with two far turns. All the neighbor counts are constant on each row.

## Why the last row is one orbit

Every edge inside $U(s)$ joins two vertices in the same orbit under the stabilizer of $s$. In fact, by surjectivity above its ends are $j,jt$ for a path $j,t,p,s$ with two far turns. The switch $p$ fixes $s$ and sends $j$ to $jt$.

Suppose there were several such orbits. Give each a constant weight so the weights sum to zero over the vertices, with at least one weight nonzero. Give every other vertex weight zero. Each vertex in $U(s)$ sees $d=143{,}127{,}000$ neighbors of its own weight there. On every earlier row, the sum of neighboring weights is constant by transitivity and totals zero because each vertex of $U(s)$ has equally many neighbors in that row. Thus the weights give an eigenvector of $A$ with eigenvalue $d$.

This is impossible. At every center the space of functions constant on the nine rows is invariant under $A$, with matrix $R$, and contains the indicator of the center. The characteristic polynomial of $R$ therefore annihilates every vertex indicator by Cayley–Hamilton. But

$$
\det(R-dI)\equiv6\pmod 7 .
$$

**Product order.** Write $r=sj$ for a residual pair and $m$ for its order, now constant on $U$. The triangle shows $3\mid m$ since $f>0$. The involution $s r^{m/3}$ is a vertex, as every $s r^i$ is conjugate to $s$ or $j$ in their dihedral group. Its product with $s$ has order three. Therefore

$$
j\longmapsto s(sj)^{m/3}
$$

maps the transitive $U(s)$ equivariantly to $B(s)$ or $U(s)$. In the first case $k_B$ divides $k_U$ by equal fiber sizes. Yet $k_B\equiv0$ and $k_U\equiv1$ modulo seven. Thus the image lies in $U(s)$ and $m=3$.

This recovers the [nine positions](NineRows.md) and permits the [spectral calculation](NineSpectrum.md) directly. In particular the first nonconstant eigenspace has dimension 196,883.

## Reproduce and challenge the proof

Run `python3 -B one_in_256.py` here with Python 3.10 or later and assertions enabled. The [script](one_in_256.py) imports [one_minor.py](one_minor.py), [triangle_data.py](triangle_data.py) and [edge_size.py](edge_size.py). Compare the [output](one_in_256.txt). This checks the four-letter example and the arithmetic, including the two inner products, determinant and spectral dimensions. The group and graph arguments require separate review.

The most important checks are whether every order-six path really inverts to a braid, whether both directions preserve the **same** fixed turn $j,p,t$, and whether the proof uses only means until the variance vanishes. The [819-point argument](NineOpposites.md) remains available as an independent geometric route. The [open question](NextStep.md) is how to give a short geometric construction that distinguishes two switches.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
