# How small can an example be?

[The eighteen switches](../Guide.md) · [Affine proof](Affine.md) · [Exact arithmetic](minimal.py) · [Output](minimal.txt)

We need one action in which two of the eighteen switches act differently. A connected diagram of braids makes that equivalent to a nonabelian image. How small a set can we use? The bounds differ depending on how much of the project we assume.

| Inputs | Linear dimension | Number of points in a permutation action |
|---|---:|---:|
| [Affine completion and local fork identities](Affine.md) | At least 196,584 in characteristic other than two | At least 16,779,263 |
| [Two points and the 276 pairs](TwoPoints.md) | At least 196,882 over the complex numbers | — |
| [Three collinear points](ThreePoints.md) and the [rational example](../FifthTurn/FromThreeStrings.md) | Exactly 196,883 for the complex minimum | — |
| [Nine positions](../NineRows.md) and the graph results below | Exactly 196,883 for the minimum in characteristic zero | At least 842,609,327 |

**Scope.** These proposed arguments bound the size of an action. They leave open the length of a rule for computing with it. A large action could still have a one-page description. The two-point argument uses the same affine completion as the first row. The [angle proof](ThreePoints.md) and [six-label proof](SixLabels.md) give the final dimension without the large graph. The [projective proof](../../SETDimension/ThreeDirections.md) concerns a different drawing. The last row uses substantial earlier results, including noncollapse. Noncollapse enters the third row through the separate construction. We make no claim of new minimum degrees for the known Monster.

**[What equality forces](RecoverCards.md).** At 196,883 the last 23 directions admit the sum-zero coordinates of the 24 pair labels’ underlying cards. The [shared line](SharedLine.md) has entries 2 on eight and −1 on sixteen. [Checks](recover_cards.py) · [Output](recover_cards.txt)

**[One motion for all 276 pairs](OneMotion.md).** At equality the nine coordinate systems on the 299-space fit together as trace-zero symmetric matrices. Four words determine one direction. Its orbit gives the 98,280 Leech directions, counted up to sign. [Sign lemma](SignedPairs.md) · [Complete check](shell_transport.py) · [Output](shell_transport.txt)

**[The arrow can reverse](ReturnSign.md).** Six moves fix every label and negate 49,152 of the short vectors. The proposed rule for every return leads to a [comparison of all eighteen switches](Rigidity.md) up to conjugacy and common sign. [Exact check](vector_return.py) · [Output](vector_return.txt) · [Next test](../NextStep.md)

## The trace of a small matrix

Assume the graph results of [Nine spectrum](../NineSpectrum.md), specifically the nine orbitals with their displayed neighbor matrix, the involution labeling, and the product of adjacent labels being a label. Use also the rank-22 commutator calculation in [Commuting turns](../Commuting.md). The [guide](../Guide.md) lists the earlier inputs. The proof here works with the switch graph directly.

**Then the least degree of a nonabelian linear witness in characteristic zero is 196,883.** The upper bound is the rational representation in [Nine spectrum](../NineSpectrum.md). The following argument gives the lower bound without a character table, group identification or group order. It does not apply to the modular witness and does not itself prove noncollapse.

Take the quotient by the odd central involution, which is the even subgroup by parity. The full group is the product of this quotient with the central involution. A nonabelian linear image is nontrivial on the even subgroup. The group is finite by the graph arguments. For the lower bound we can therefore take a nontrivial irreducible unitary complex representation of that subgroup, of degree $d\le 196883$. In characteristic zero one can embed the finitely generated field of the matrix entries in $\mathbb C$ first. Let $T_x$ represent the involution at vertex $x$. These conjugate matrices generate the image.

The matrix

$$
K_{xy}=\operatorname{tr}(T_x^*T_y)=\operatorname{tr}(T_x T_y)
$$

is positive semidefinite of rank at most $d^2$, being a Gram matrix in the space of matrices. It lies in the span of the nine orthogonal spectral projectors of the graph by invariance, as in the spectral calculation. The last five have rank at least $36,173,193,327,999>d^2$, so their coefficients vanish. Normalize the first four projectors to have diagonal one. Then $K$ is a nonnegative combination of them with weights summing to $d$.

Write $a,c,b,s$ for its entries on positions $A,C,B,S$, respectively. The value $a$ is the trace of a switch by the adjacent product rule. The constant projector has weight $a^2/d$, because the average of the matrices $T_x$ is $(a/d)I$ by Schur's lemma. The three remaining normalized projectors have $A$ entries between $1/115$ and $5/47$, and $C$ entries between $-1/47$ and $1/250$, as verified in [minimal.py](minimal.py). Hence for $x=a/d$ we have

$$
 x\ge1/115,\qquad x-x^2\le (5/47)(1-x^2).
$$

A switch cannot act as the identity in this representation. Thus $x<1$ and $x\le 5/42<1/8$. It follows that

$$
-d/47\le c\le (1/64+1/250)d<d/40.
$$

The same four projectors give the identities

$$
 512(b-s)=-d+136a-135c,\qquad
 49283072 b=-91369d+12608784a-12094839c+48860496a^2/d.
$$

These can be checked on the four normalized columns, with the constant weight replaced by one on the first and by zero on the three others. The quantities $d,a,c$ are integers since $C$ is a commuting pair. Thus $b,s$ are rational. As traces of finite-order matrices they are algebraic integers and therefore integers.

For a pair $v,w$ at position $C$, the simultaneous $(+,-)$ space has dimension $(d-c)/4$, by taking the trace of $(I+T_v)(I-T_w)/4$. The common neighbors preserve this space. Their commutators are one or $vw$, which acts as minus the identity in the latter case. By the rank calculation in [Commuting turns](../Commuting.md), eleven pairs of words commute across pairs and anticommute within pairs on this space. Joint eigenspaces for the eleven first members come in orbits of $2^{11}$ equal dimensions, since each second member reverses exactly its own sign. Hence $8192\mid d-c$. The formula for $b-s$ now gives $64\mid d-a$.

Enumerate $1\le d\le196883$ with the two intervals and these two divisibilities. Of the resulting 26,113,831 triples, integrality of $b$ leaves only

$$
 (d,a,c,b)=(196883,4371,275,782).
$$

The accompanying [minimal.py](minimal.py) computes the normalized columns directly from the nine-position matrix and checks this last arithmetic by exact integer division. The bounds use no floating point. By solving for the weights using the first three rows and the constant weight, the full trace list in the order $I,A,C,B,M,F,S,E,U$ is

$$
(196883,4371,275,782,275,51,78,133,-1).
$$

## How many points must move under the group?

Suppose the even subgroup has a nontrivial transitive permutation action on $n\le842609326$ points. Any nonabelian permutation witness restricts to at least one such nontrivial orbit, unless it already has a larger one.

Repeat the Gram argument with permutation matrices. Rank at most $n^2$ excludes the only projector with negative adjacency eigenvalue, whose rank is $49{,}609{,}712{,}911{,}192{,}813{,}665$. Every remaining normalized projector has positive entry on adjacent pairs, its adjacency eigenvalue divided by the valency. The Gram entry there is positive, so a switch fixes some point since an adjacent product is itself a switch.

For each point form a vector indexed by switches, recording 1 for a switch fixing the point and 0 otherwise. At the point just found, this vector is nonconstant since the switches generate the group. Their conjugation action permutes the vectors in the same way the group acts on the points. The span contains the constants, by summing all these vectors. Its dimension is at most $n$. By the [nine distinct irreducible constituents](../NineSpectrum.md), the span must lie in the constants plus the space $V$ of dimension $d=196883$. Indeed, the next smallest constituent has dimension 842,609,326 and would already use the entire allowance before including the constant.

## A two-valued function cannot lie in this space

Center that nonconstant indicator by subtracting its mean. We get $x\in V$ with two distinct rational values $r,s$. Write $A=-rs>0$ and $B=r+s$. Entry by entry we have $x_i^2=A+Bx_i$.

Let $N$ be the number of switches. In this paragraph $K$ is the [score matrix](../NineSpectrum.md#nine-numbers), with diagonal 752, $K^2=\kappa K$ and $\kappa=752N/d$. Let $H$ be its entrywise square. Then

$$
 H\mathbf1=752\kappa\mathbf1,\qquad Hx=\kappa\ell x,\qquad
 \ell=\frac{\sum_i k_i g_i^3}{752\kappa}=\frac{16928}{6929}.
$$

Here $k_i$ are the nine orbit sizes and $g_i$ their scores. The first formula reads the diagonal of $K^2$. For the second, $H$ acts as a scalar on $V$. Read the diagonal of $HK$ to get that scalar.

The crucial fact is that a symmetric matrix with image in $V$ is determined by its diagonal. Indeed $H$ is the Gram matrix of the squares of the columns of $K$. Its [full symmetric-square rank](../NineSpectrum.md#squaring-retains-every-quadratic-form) says these squares span all symmetric forms on $V$. The projected coordinate vectors are the columns of $K$ divided by $\kappa$, so evaluation on their squares reads precisely the diagonal.

Now compare two such matrices with the same diagonal. We get

$$
 xx^\top=\frac{A}{752}K+\frac{B}{\kappa\ell}K\operatorname{diag}(x)K .
$$

Apply both sides to $x$, using $x^\top x=NA$, $Kx=\kappa x$ and $K\mathbf1=0$. Cancel $x$. This gives

$$
 \frac{B^2}{A}=\frac{\ell(d-1)}{752}=\frac{5080516}{7943},\qquad
 \left(\frac{r+s}{r-s}\right)^2=\frac{1270129}{1278072}.
$$

The reduced denominator is divisible by eight but not sixteen. It cannot be a square. This contradicts rationality, proving the permutation bound independently of the trace sieve above.

Run `python3 -B minimal.py` with assertions enabled. It reconstructs the projectors from [the nine rows](../nine_spectrum.txt), performs the sieve, solves for the trace list and checks the two fractions exactly.

*AI-generated by GPT-6 (agent variant unverified) · Created 2026-12-21 · Updated 2026-12-21 by GPT-6.3 Astra · Last updated 2026-12-30 by GPT-6 (dimension bounds, card results, and vector returns)*
