# Four exchange fields through degree eighteen and the eighth power obstruction

[Overview](../FirstGap.md) · [Collision criterion](Hyperelliptic.md#6-a-collision-criterion) · [First four powers](LowPowers.md) · [Transfer](GramReduction.md) · [Four fields](LeechProbes.md) · [Six fields](SixthOrder.md)

**13 December 2026 · AI-generated argument for human review**

This calculation uses **four exchange fields** in two pairs. The [spanning argument](TwoPairs.md) explains the role of the zero modes. Assume [the first reduction](LowPowers.md) and [the Gram argument](GramReduction.md). This replaces the numerical part of the two-pair test. It also applies at $s=8$.

## 1. A vector with a trace as its test

We work first at the compact Moonshine reference. For $l=2,3,4$ and total weight $w$ define a vector $D_{w,l}$ by testing at infinity against primaries $a,b$ of weights $p,q$ with $p+q=w$. Its value on these tests, up to a fixed nonzero coordinate scalar for each choice of $p,q,l$, is

$$
[x^{l-2-q}]\operatorname{Tr}_{V_2} Y(a,1)Y(b,x).\qquad(1)
$$

Here is an explicit construction so that the tests do come from a common vector. Put $C_2$ at 1 and $C_l$ at 0 and project to weight $w$ at infinity. At both $C_l$ slots choose the local parameter $f(z)=z/(z-1)$ in place of $z$, implementing the change by the common diagonal Virasoro action. At 1 choose $1/f(z)$ instead of $z-1$ and at infinity choose $f(z)-1$. These latter two changes cost only dilation scalars on the weight-two quasi-primary inputs and primary tests respectively (both germs are Möbius). The transformed sphere in each factor has its $V_2$ input at infinity, the test primary at 1 and the $V_l$ input at 0. Contracting the two $V_l$ inputs produces the identity projector onto $V_l$. Adjointness at 1 of the second primary contributes only $(-1)^q$, giving (1). In particular the true state $D_{w,l}$ can be taken in the two-pair span with no relative modes. The same diagonal positive modes on both slots in the coordinate adjustment are legitimate by (1) of [the first reduction](LowPowers.md). This construction is flip-even.

Modulo diagonal descendants and the one-pair span, the four-$G$ outputs of weight $w$ are bounded by the symmetric translation-invariant polynomials of degree $w-12$ in four variables. For these higher weights the same argument at infinity in the two-pair calculation removes the relative insertions except for powers of $A_0$. In the nonzero cases through weight eighteen we attain these upper bounds at **each** split $p=2,3,4,5$ with $q=w-p$. The following lists give the chosen $l$ values in increasing order.

| $w$ | $l$ |
|---|---|
| 12, 14 | 2 |
| 15, 17 | 3 |
| 16 | 2, 3 |
| 18 | 2, 3, 4 |

## 2. Leech primary tests

Use vectors $d,e$ in the Leech lattice with weights $t=|d|^2/2$, $u=|e|^2/2$. Choose rows $(t,u)=(2,2),(3,2),(3,3)$ to correspond to the columns $l=2,3,4$ respectively. For a given weight take just the rows matching its chosen columns. In every row choose $d\cdot e=p-t-u$. Put

$$
\alpha=d+e,\quad \beta=d-e,\quad
 b_0=|\beta|^2/2=2(t+u)-p,\quad
 m=\alpha\cdot\beta=2(t-u),\quad r=q-b_0=w-2(t+u).
$$

The vectors are linearly independent. Choose a complex null vector $h$ with $h\cdot\beta=0$ and $h\cdot\alpha=1$. This is possible by adding an orthogonal complex vector to cancel its square. Take $a$ the inversion symmetrization of $e^\alpha$ and $b$ that of $h(-1)^r e^\beta$. They are primaries since positive Virasoro actions on the latter involve either $h\cdot\beta$ or $h^2$. Their weights are $p,q$.

For existence of the vectors use the [Golay construction](https://arxiv.org/pdf/2508.01037#page=10). In coordinates scaled by $1/\sqrt8$, take two octads with four common positions. They exist by the Steiner property, by completing a prescribed four-subset of one octad with a fifth point outside it. Give each octad entries $\pm2$ and give a weight-three vector a further $+4$ in a position of the other octad outside itself. Impose coordinate sum divisible by eight. For $(2,2)$ use all minus on the first octad. For $(3,2)$ or $(3,3)$ use one plus and three minus on the overlap in the first vector, and all minus on its four private octad positions. In all cases choose signs on the second overlap to make the overlap contribution equal to $p-4$ (any integer from $-2$ to $1$). Each extra $+4$ contributes $-1$ by taking the opposing entry to be $-2$. The remaining free positions outside the overlap let us adjust the second sign parity. These choices give exactly $p-t-u$.

## 3. Triangularity of the probes

We only need entries on and below the diagonal. The following formulas use the [FLM twisted fields as reviewed in Yamauchi, Chapter 6](https://www.math.twcu.ac.jp/~yamauchi/math/phd/myphd.pdf#page=94). Normalize the inversion lift by $e^\lambda\mapsto e^{-\lambda}$, using a bimultiplicative cocycle with diagonal $(-1)^{|\lambda|^2/2}$.

**Untwisted summands.** The ordinary trace on the weight-two lattice space with no inversion inserted vanishes because no signed pair of momenta sums to zero. For the trace with inversion inserted a contribution requires the input momentum to be $-(\pm\alpha\pm\beta)/2$, hence to be a signed $d$ or $e$. At weight two it must have weight exactly two, with no oscillators. This is the inversion term of the projector $(1+\theta)/2$. For the signs $\alpha,s\beta$ and $\lambda=-(\alpha+s\beta)/2$ the lattice exponential contributes lowest power $x^{s\beta\cdot\lambda}=x^{-b_0-sm/2}$. Each of the $r$ currents at $x$ has leading term $(h\cdot\lambda)x^{-1}=-x^{-1}/2$. Its contractions with the field at 1 are regular at zero. The leading exponent is therefore $-q-sm/2$, with nonzero coefficient.

In row $(2,2)$ the two possible signs of $s$ contribute at $l=2$ with the same sign since $r$ is even, $\epsilon(\alpha,\beta)=\epsilon(\alpha,-\beta)$ and $\epsilon(\alpha+s\beta,\lambda)=1$. Simultaneous reversal doubles the answer. In row $(3,2)$ only $s=-1$ works and the first coefficient is at $l=3$, which is again nonzero. In row $(3,3)$ no untwisted terms occur.

**Twisted summands.** The input on the twisted contribution to the weight-two trace is a single half-oscillator on the 4096-dimensional twisted ground space. The field $Y^T(h(-1)^r e^\beta,x)$ is the normal-ordered product of $r$ twisted currents and the twisted exponential. Corrections vanish by $h^2=h\cdot\beta=0$. At most one of the currents can annihilate the incoming half-oscillator. The twisted exponential starts with $x^{-b_0}$ and the currents contribute at worst $x^{-1/2}$ each with a possible one extra inverse power. An annihilation by the exponential itself saves at most a half power instead. Hence the twisted trace starts at

$$
x^{-b_0-r/2-1}=x^{-q+r/2-1}.
$$

For $(2,2)$ one has $r\ge4$, so this cannot affect $l=2$. For $(3,2)$ one has $r\ge5$, so neither $l=2$ nor $l=3$ is affected. In the last row, needed only at $w=18$, one has $r=6$. Thus $l=2,3$ are untouched and the first possible term is at $l=4$.

This last term is **nonzero**. The unique leading process annihilates the incoming $v(-1/2)$ with one current, yielding $3(h,v)$, and creates $h(-1/2)^5$ on the ground vector using the other five currents. The twisted exponential contributes its ground operator. To close the trace against $Y^T(e^\alpha,1)$ all five oscillators must be removed by its annihilation exponential, since preserving one would contract to $h^2=0$ in the trace. Each contraction contributes $-\alpha\cdot h=-1$ and the creation exponential supplies $2\alpha(-1/2)$. The oscillator trace is therefore $-6$ times the nonzero field normalization. On the ground space the product acts by a nonzero scalar, since $\alpha+\beta=2d$ and the doubled lattice acts trivially in the standard inversion quotient. The four signed terms agree. Indeed the operators of opposite momenta agree on this ground representation, reversing $\alpha$ changes six linear factors and reversing $\beta$ gives the even oscillator sign. This proves the final diagonal entry is nonzero.

Thus each indicated matrix is upper triangular with nonzero diagonal. [The elementary check](check_leech_probes.py) verifies the lattice vectors, starting powers and number of distinct splits. The signs and operator contractions are mathematical steps above.

## 4. Consequence

The projection to primary weights $(p,q)$ is independent on the chosen generators in each row of the weight table. Descend in total primary weight as in [the two-pair calculation](TwoPairs.md). For any fixed ordered descendant word on these generators, the coefficients form a vector of polynomials in $p-q$ of degree at most seven, because $A_0$ acts on the primary projection by that number. Each polynomial vanishes on the four splits and their reversals, eight distinct roots. The PBW test applies to all these pairs since both primary weights are positive. Thus there is no contribution to a pure vacuum-pair vector from any of the four-field generators, modulo the one-pair span, for these budgets.

Through output weight sixteen and budget six, inequality (3) of [the first reduction](LowPowers.md) excludes six or more $G$ fields. The one-pair argument applies through $k=8$ (the corresponding primary multiplicity is positive by subtraction from $J$). Therefore $A^8\notin E_7$ at the compact reference, and by [the Gram argument](GramReduction.md) for every candidate under the original hypotheses. The same calculation controls the four-field part of the ninth-power question. It does not decide whether the six-field terms there can cancel against these columns.
