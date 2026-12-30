# The sign that a double exchange reveals

[Drawing](README.md) · [Minimality](Minimum.md) · [Calibration hypotheses](../Overlap/Bridge.md) · [Check](Check.py) · [Transcript](Check.txt)

Use either minimizing pair from [the counting argument](Minimum.md). In its coordinates the unsigned turn is $P$ and the unsigned exchange is $\delta_t(u)=\delta(u)+t$, with $\delta(t)=t$. The tetrahedra exchanged are 5 and 6. Choose any legal minus set $E$ supported on boxes 1 through 4. Apply the signs **after** exchanging, giving $d=R_E\delta_t$. Keep $P$ unsigned.

**Claim.** With the comparisons specified below, this test succeeds if and only if the two vertices interchanged in a stationary tetrahedron receive opposite signs. Any one of the four stationary tetrahedra gives the same answer.

## Cuts and signs

An even set of vertices in a tetrahedron determines a cut. The empty and full sets give zero. A pair gives the sum of the two vertex names, so that opposite edges give the same nonzero letter. Equivalently these four letters name the four perpendicular sign lines in a box, the constant line and the three ways to separate two vertices from two.

The [legal sets](../SixthAxis.md) form the doubly even self-dual binary code $C$ of length 24 with minimum weight eight. Write $C_0$ for the words meeting every box evenly. This subspace has dimension 11, since the six parities agree and the common parity is nonconstant. Its cut lists are exactly $H$. Indeed differences of odd words give all even words and their cuts are sums of the two minority markings. The kernel consists of the even unions of whole boxes, since any two boxes form a legal eight-set and a single box is too small.

The lists zero on 5 and 6 have the form $(r,r,r,r,0,0)$. Each permits eight choices of $E$ because an even number of the first four boxes may be complemented. In a stationary box the exchange $x\mapsto x^2+t_i$ interchanges a pair with sum 1. Thus the two exchanged vertices get the same sign for $r=0,1$ and opposite signs for $r=w,w^2$. There are 16 choices of each kind.

In the common-origin drawing $t=0$, the successful through-origin pairs are $\{0,w\}$ and $\{0,w^2\}$ on all four boxes. The exchange takes one edge to the other, so the resulting signed movements are inverses.

## The comparisons

We use the hypotheses of [Two probes at a single fold](../Overlap/Four.md). In particular all monomial operations used for calibration must already be correct up to a common sign on the new space. The previous [calibration proof](../Overlap/Bridge.md) explains this condition. Merely matching the old coordinates with arbitrary words is insufficient.

Let $L$ be the integer Leech lattice, $V=L/2L$, and $b(u,v)=u\cdot v/8\bmod 2$. This form is nonsingular. The fold $s$ subtracts half the sum in each box from each of its entries, then negates one distinguished box. On labels it exchanges

$$
m=[8e_1],\qquad n=sm,\qquad m+n=[4\mathbf1_B]
$$

where $B$ may be any one box. These formulas use that any two boxes form a legal set. The distinguished box need not be the central box. The signed permutations $P,d$ fix both labels, since they preserve boxes and have even signs in each. Their conjugates by $s$ are again monomial, as also follows from the local calculation below.

Let $O$ consist of the five rim origins and the three nonzero vertices of the center. This is the odd octad of the zero marking with its central entry complemented. Put $x=[2\mathbf1_O]$. We have $Px=x$ and $(b(x,m),b(x,n))=(0,1)$ because $O$ meets every box oddly.

Take calibrated lifts $L_P,L_d$ and the switch $X_x$. Set

$$
D_1=X_x L_P^6,\qquad D_2=L_d.
$$

The power normalizes the first lift. Its fifth power before normalization is a switch up to sign because $P^5=I$, and every switch squares to a scalar. Thus $(L_P^6)^5$ is scalar on the new space, and $D_1^5$ is $X_x$ up to sign. The second lift needs no normalization.

For a reference lift $S$ of $s$ and a candidate $A$ over the same old action, compare

$$
A^2\sim S^2,\qquad A D_i A^{-1}\sim S D_i S^{-1}\quad (i=1,2).
$$

Here $\sim$ means up to one sign on the entire new space $W=\mathbb R^{4096}\otimes\mathbb R^{24}$. The right sides have known monomial coordinates and are realized by calibrated operations. The claim is that the only possible discrepancies on $W$ are $\pm I$ and $\pm(P_{m+n}\otimes I)$, the latter corresponding to the existing change of coordinates by $P_m\otimes I$. The notation $P_y$ denotes the switch matrix for a label $y$, distinct from the rim permutation $P$.

## The second blank

Suppose $r=w$ or $w^2$. The square $d^2$ negates the two traveling vertices in each stationary box, giving the cut $q=(1,1,1,1,0,0)$. Its permutation is trivial. The following count replaces a rank calculation.

Let $H_i$ be the markings zero at $i$. Its 15 nonzero elements have **exactly one more zero**. There are five places for that zero and three nonzero choices after fixing it, with no overlap because three entries determine the marking.

The turn $P$ rotates this second blank around the rim in $H_5$. Hence all the nonzero elements in the binary span of the orbit of $q$ come in fives. The only one of $1,3,7,15$ divisible by five is 15. Thus conjugates of $d^2$ give signs whose cuts span $H_5$. Conjugation by $d$ adds $H_6$, since translation of vertex names preserves edge colors. These two different planes span $H$.

## The fold supplies the missing translations

Put $J=S^{-1}A$. The comparisons say that $J$ commutes projectively with both probes and that $SJS^{-1}\sim J^{-1}$. In particular it also commutes projectively with their conjugates by $S$. This uses the square test and does not require $S^2=I$.

Let $G$ be the coordinate group generated by $P,d,sPs,sds$. It acts on $V$. For every pure sign $R_F$ obtained above from conjugates of $d^2$, the group contains $(sR_Fs)R_F$. On a split box it is **minus the permutation interchanging the two vertices on each side of the cut**. On an unsplit box it is the identity. Indeed the unsigned fold in a box reflects in the hyperplane perpendicular to the constant vector. Conjugating it by the signs reflects perpendicular to the sign vector. For a split these vectors are perpendicular, so the product negates the two pair sums and fixes the two differences. The distinguished box sign cancels.

Thus every cut list gives a vertex translation by that list, possibly accompanied by signs on whole boxes. The signs do not affect conjugation of diagonal matrices. To obtain a sign change of two whole boxes, take two lists whose blank pairs partition the other four boxes. Scale the second list so that the entries of the lists differ at both target boxes. There are three nonzero scalars and at most two forbidden choices. Translate a sign set of the first cut by the second list and take its symmetric difference with the original. An edge changes to its complement precisely where both entries are nonzero and different. This gives exactly the desired two boxes.

We have proved that $G$ contains the entire group $N$ of sign changes from $C_0$, up to an overall sign. That overall sign acts trivially on $V$. All elements of $N$ fix $m,n$.

**Why conjugate by the fold?** The [replay](Check.txt) separates cuts from actual signs. Before using the fold, conjugates of the square under the two movements span six dimensions of signs in the common-marking case and eleven in the other case. They give all six dimensions of cuts in both. Including the translations gives all eleven dimensions of signs in both cases.

## Why one switch label suffices

Write $Y$ for the labels whose switches commute projectively with $J$. This is a binary subspace by switch multiplication. It is stable under $P,d$ by the probes and under $s$ by the square test. Since $D_1^5\sim X_x$, it contains $x$ and $sx$. Their readings against $m,n$ are $(0,1)$ and $(1,0)$.

**The fixed labels of $N$ are exactly $\langle m,n\rangle$.** Use the [integer row rule](../SixthAxis.md#the-shortest-rows). Fixing a class represented by $u$ under reversal on $F$ means that $u$ restricted to $F$ and zero elsewhere belongs to $L$. An odd row fails for two whole boxes by mixed parity. For an even row write $u=2a+4k$ with $a\in C$. On every two-box octad the intersection with $a$ must be legal, hence empty or the whole octad. So $a$ is constant. If necessary subtract twice an odd lattice row to make it zero.

For $4k$ the restriction condition is $\sum_{j\in F} k_j=0\bmod2$ for every $F\in C_0$. Thus $k\bmod 2$ belongs to $C_0^\perp=C+\langle\mathbf1_B\rangle$ by self-duality and dimension. Four times any legal indicator vanishes modulo $2L$, and multiples of eight contribute at most $m$. This proves the fixed-space assertion.

If $Y^\perp$ were nonzero, its odd number of nonzero vectors would include a fixed vector under the 2-group $N$, since every larger orbit has even size. The two readings exclude every nonzero vector in the fixed space. Thus $Y=V$.

## Finish on the full space

By the [switch matrix argument](../Overlap/Four.md#four-easy-probes-first), $J=P_y\otimes D$ with $D$ orthogonal. Commutation with the probes and their fold conjugates makes $y$ fixed by $G$ and $D$ commute projectively with its coordinate matrices. In particular $y\in\langle m,n\rangle$.

Projective commutation with $d$ gives **exact** commutation with $d^2$, and hence with every conjugate of that square in $G$. The signs constructed above from these conjugates separate all positions. Whole-box pairs distinguish different boxes, and the three cuts separate vertices in a box. Thus $D$ is diagonal. Its diagonal signs agree within each box because the vertex translations come from products of these same conjugates, including conjugation by the fold. More explicitly, $D$ commutes exactly with $s d^2 s=(sds)^2$ and with its conjugates in $G$, so the translation argument applies without a projective sign.

Now $P$ fixes the center and $d$ fixes four boxes as boxes. Neither can negate a diagonal matrix constant on each box by conjugation. Transitivity therefore makes $D$ scalar. Finally the square comparison gives $sy=y$, leaving precisely $0$ or $m+n$. This proves sufficiency.

## The invisible reflection

For $r=0$ choose the zero cut list. For $r=1$ choose

$$
u=(w,w^2,w,w^2,w,w^2).
$$

Directly $Pu=u$ and $u+\delta(u)=(1,1,1,1,0,0)$. Therefore the six corresponding sign lines are carried into one another by $P$ and the signed exchange. The added vertex translation $t$ has no effect on cut colors. Each line is a fold eigenline. Negate these six lines and fix their perpendicular complement, giving a nonscalar involution $D_0$ commuting with the fold and both coordinate matrices. Then $S(I\otimes D_0)$ on $W$, with the old action unchanged, passes all three comparisons. It is neither allowed answer.

This proves necessity for the stated signs. Even the unsuccessful choice with the edge joining the two stationary vertices uses a legal eight-set. Simply counting the minus signs would miss the obstruction.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
