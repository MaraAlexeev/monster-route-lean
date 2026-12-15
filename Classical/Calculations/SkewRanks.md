# Ranks of a single alternating form

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal. This is the other side of [the single-input problem](GlobalPI.md). There one fixes an input and varies the output. Here one fixes an output and considers the skew matrix of all inputs pairing to it.

Use the positive real table and four mixed traces, the primary space $E$ of dimension $n=196883$, the projector $Q$ onto $L\subseteq\bigwedge^2 E$ in [StateCheck §7](StateCheck.md), and [the spectral data for $K$](GapOperator.md). Use the isometric skew convention $x\wedge y\mapsto(xy^t-yx^t)/\sqrt2$. Norms of matrices without subscripts are Frobenius.

## Exact concentration

Let $G$ be the maximum sectional gap on orthonormal inputs. The unit direction has zero alternating product, so primary inputs give the same maximum. Pairing the projection with arbitrary unit vectors in its image and exchanging suprema gives
$$
 G=282\max_{x,y}\|Q(x\wedge y)\|^2=564\max_{B\in L,\,\|B\|=1}\|B\|_{\rm op}^2 .
$$
Indeed the maximum of $|x^t B y|$ over orthonormal pairs is the operator norm for a real skew matrix.

Thus the minimum stable rank $\|B\|^2/\|B\|_{\rm op}^2$ of a nonzero form is $564/G$. The six-point inequality of [SectionalGaps](SectionalGaps.md) gives at least $70.5$. Its weight-five bound and [review](SectionalAudit.md) give strictly more than $105.75$ in the unitary VOA setting. Applying $Q$ to a maximizing plane gives a form of least stable rank.

## Ordinary rank

**Claim.** Every nonzero form in $L$ has rank at least **602**. I have no reason to believe this is sharp.

Normalize $B$ to be unit and write $T=|B|=\sqrt{-B^2}$, $t=\operatorname{tr} T$, $p=\|M(T)\|$ with $M$ the primary multiplication contraction. Set $A=13858/3$, $h=155/3$, $\lambda=845/3$. As $K(B)=\lambda B$,
$$
 \lambda\le\langle T,K(T)\rangle\le h+(A-h)t^2/n+(899-h)p^2/A .
$$
For the first inequality diagonalize the Hermitian matrix $iB$. In each summand with primary slice $F_a$, products of two eigenvalues multiply squared absolute entries of $F_a$. Taking absolute values of the eigenvalues only increases the sum. For the second use the orthogonal projections onto $I$ and the slice space $M^*E$, with remaining eigenvalues bounded by $h$.

If the rank were at most 600 then $t\le\sqrt{600}$ and $p^2\ge p_0^2:=101263110/85963$. Put $x=M(T)/p$, $X=F_x$, $b=\|x*x\|^2\le B_*^2=8464/564$ by [GlobalPI §2](GlobalPI.md). Then $\operatorname{tr}(TX)=p$, so $\operatorname{tr}(TX^2)\ge p^2/t$. To bound the latter above, subtract ten times the line $xx^t$ before projecting onto the scalar and slice spaces. Their projections of $X^2-10xx^t$ are $(A-10)I/n$ and $(889/A)F_{x*x}$ by the second and third traces. The squared residual is
$$
 \frac{644}3 b+\frac{2050}9-\frac{A^2}n-\frac{899^2}A b
 -20\{(1-899/A)b-A/n\}+100(1-1/n-b/A)<574 .
$$
Here $\operatorname{tr}X^4=644b/3+2050/9$ and $(x,X^2x)=b$. The expression increases with $b$ and the bound holds at $B_*^2$. Cauchy on the residual and the stable rank estimate on $T$ now give
$$
 \frac{p^2}{\sqrt{600}}\le
 \frac{(A-10)\sqrt{600}}n+\frac{889}A B_*p+
 \sqrt{574(1-p^2/A)}+10\sqrt{8/564}.
$$
The left minus the linear term increases for $p\ge p_0$. At $p_0$ the left already exceeds 48.090 and the right is below $0.574+25.589+20.680+1.191=48.034$. Real skew rank is even. [Rational checks](sectional_checks.py).

## A sign in the reference example and negative controls

In the [known matrix coordinates](../Reconstruction/Coordinates.md) take $x=E_{11}-E_{22}, y=E_{12}+E_{21}$. Their gap is four and $z=(x+iy)/\sqrt2$ squares to zero. The commutator $C=[L_x,L_y]$, a member of $L$, acts by commutator with $2J$ on symmetric matrices, by zero on the momentum lines, and by $J/2$ on each of 4,096 twisted copies. Here $J=E_{12}-E_{21}$. The nonzero singular values are four twice, two on 44 cross entries and one half on 8,192 dimensions. This gives rank **8,238**, squared norm 2,256 and stable rank 141. This is an example, not an assertion of minimality.

Take the sum of twelve such commutators on disjoint coordinate pairs. In the matrix block the nonzero speed is now four with multiplicity 156. Indeed the kernel consists of symmetric matrices commuting with a complex structure, hence has dimension $12^2$. On the twisted block all 98,304 speeds are one half. The exponential at $2\pi$ therefore gives the original sign in the reference construction. This calculation depends on the coordinates. The exponential of a single summand, in contrast, negates 8,192 directions and so **cannot** preserve the multiplication by the [sign rank theorem](../Notes/SignRank.md). Low rank alone does not make a sign.

Even a plane of gap four need not be square-zero. Take $x=E_{12}+E_{21}$ and a unit reference momentum $y$ along the first coordinate, chosen along a shortest vector. Then $xy=0$ and $y^2=4E_{11}$ in the reference lattice theory. The latter follows by pairing with the matrix action, since momentum addition gives only momenta zero or twice the vector and the doubled momentum cannot occur at weight two. Here $g=4$ but $\|z^2\|^2=1$.

The revised inequalities also admit formal scalar data $g=41/10,s=1,h=j=0,e=3,c=-1,t=4$. Both Gram tests are positive definite and both second variations and the six-point test pass. The [arithmetic script](sectional_checks.py) checks only these inequalities. This is not a realization in an algebra. A proof of $G\le4$, if true, will need more input.

**Next test.** In the example the span in $L$ of all 276 coordinate rotations has simultaneous support of dimension $299+98304$. Ask what extra data would certify its exponential without assuming the matrix product in advance. The [overlap criterion](StateCheck.md) applies directly to the putative sign. Finding a single form in the correct rank range is a much weaker question than finding the whole family.
