# Why three descriptions have the same 24 axes

[Where the first table comes from](OneToTwentyFour.md) · [One family or three](CoordinateQuartic.md) · [Reproduce the counts](one_to_twenty_four.py) · [The classical rotation](../Notes/ThreePieces.md)

**Classical proof proposal for review · 12 December 2026.** AI-generated. The [earlier derivation](../Notes/HairAxisGeometry.md) used the Leech presentation. Here we compute the meetings from multiplication, Virasoro actions and modular traces. In particular we derive the number of frames without using a lattice shell count.

**The mechanism.** Two perpendicular directions outside a matrix table give two more ways to rotate a pair of coordinates. Once this happens for one pair, multiplication matches all 24 axes across the three tables. On the part they span we can permute the descriptions and every product is preserved. Extending a permutation to the entire theory is a further constraint. We give a specific obstruction at the end.

Use the [central charge 24 assumptions](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication). Suppose one real symmetric matrix table $J$ of order 24 exists, with product $AB+BA$ and inner product $\operatorname{tr}(AB)/2$. We call its rank-one projections a family and write $e_u$ for the projection onto a unit vector $u$ in its coordinate space. A frame consists of 24 mutually perpendicular such projections.

## 1. Directions detected from outside the table

Write $W=B\cap J^\perp$, of dimension 196,584. Call a line in $W$ a common line if every matrix acts on it by a scalar. In a joint diagonalization of the 24 coordinate energies there are two possibilities, by [the matrix calculation](MatrixAxes.md#how-energies-can-change).

* An energy pattern admitting changes has one entry $9/16$ and 23 entries $1/16$.
* A joint space with no changes is invariant under the table and splits into common lines. On each, multiplication by $A$ has eigenvalue $\operatorname{tr}(DA)$ for a symmetric matrix $D$ of trace two.

The alternatives can be used after every rotation of coordinates. On a common line the identity in [the matrix calculation](MatrixAxes.md#the-second-moment-forces-a-common-line) holds in every frame. Diagonalize $D$ and rotate any unequal pair. Every entry outside that pair must vanish. If two nonzero entries remain, rotate one against a zero. Thus $D=2uu^t$ or $D=I/12$.

There is at least one line of the first kind. The trace of the sum of squared energies on $W$ is $24\cdot3554$, strictly larger than $196584\cdot13/32$, the upper bound if there were only the changing pattern and the uniform pattern. Choose its unit vector $z$ with $D=2uu^t$. The [two-axis calculation](MatrixAxes.md#two-ising-vectors) gives

$$
e_u z=2z,\qquad z^2=4e_u,\qquad
 a_\pm=(e_u\pm z/\sqrt2)/2
$$

with $a_\pm$ orthogonal Ising vectors. Here $z^2=4e_u$ follows by adding their stress equations.

The [Ising weights](https://arxiv.org/pdf/1604.04989#page=9) on the perpendicular complement of an Ising vector in weight two are $0,1/16,1/2$. Positive modes vanish there and the unitary charge-half list applies. On the two Ising lines the sum $e_u$ has energy two. Everywhere else its possible energies are therefore

$$
0,\quad 1/16,\quad 1/8,\quad 1/2,\quad 9/16,\quad 1 .
$$

This excludes $I/12$ and shows that the energy-two space has dimension exactly two. In particular two independent common lines cannot have the same $D$. Distinct common lines are perpendicular by self-adjointness.

## 2. Why a perpendicular partner exists

Put $H=L_{e_u}$ for multiplication by $e_u$. On $W$ the first three positive moments are $16382,3554,1427$. These are the [charge-one moments](MixedMaximum.md#a-degree-seven-test) after removing the matrix table's one energy two and 23 energies one. On the allowed spectrum the cubic

$$
g(h)=(1-h)(h-1/16)(h-9/16)
$$

is nonpositive except at zero. Yet

$$
\operatorname{tr}_W g(H)
 =\tfrac9{256}196584-\tfrac{169}{256}16382+\tfrac{13}{8}3554-1427
 =56925/128>0 .
$$

So some energy is zero. Choose the first coordinate along $u$. No pattern with a zero permits a change, hence this space splits into common lines. One has matrix $2vv^t$ with $v\perp u$. Let its unit vector be $z'$. We have $z'^2=4e_v$, and $zz'=0$ by Norton's inequality.

## 3. Two further rotations

Take $w=(u+v)/\sqrt2$, $t=(u-v)/\sqrt2$. Consider the three states

$$
X=wt^t+tw^t,\qquad Y=(z+z')/\sqrt2,\qquad Z=(z-z')/\sqrt2 .
$$

All three are unit vectors of energy one at $e_w$. All three square to $2(e_w+e_t)$, and

$$
XY=2Z,\qquad XZ=2Y,\qquad YZ=2X .
$$

Indeed $X=e_u-e_v$. Each therefore gives an actual rotation of $e_w$ toward $e_t$. All attain $4/3$ in the [quartic test](CoordinateQuartic.md). No two can belong to the same maximizing space. The cubic pairing of two vectors in such a space with **any** energy-one vector is zero by [the triple rule](OneToTwentyFour.md#2-a-restriction-on-three-products). Here it is two. Hence there are exactly three families through $e_w$, and all contain $e_t$.

## 4. How the remaining 22 coordinates are matched

Take **any** three-family point $e$, and call its three perpendicular tangent spaces $U_1,U_2,U_3$. Write $J$ for the first table. In the notation of [the quartic proof](CoordinateQuartic.md#how-many-choices-are-there), $E=U_1\oplus U_2\oplus U_3$. The space $E\cap W=U_2\oplus U_3$ splits into common lines because the changing pattern never contains one.

Use $e$ as the first diagonal unit and identify $U_1$ with its 23-dimensional perpendicular coordinate space by sending a vector $x$ to the symmetric off-diagonal block with column $x$. On $U_2\oplus U_3$ the operators $T_x$ of multiplication by these blocks are therefore simultaneous real symmetric diagonal operators. Each has only off-diagonal blocks between $U_2$ and $U_3$ by the triple rule. Every simultaneous eigenvalue function is

$$
x\longmapsto 2(x,u)
$$

for a unit $u\in U_1$. Indeed $D=2vv^t$ with first entry of $v$ equal to $1/\sqrt2$ after a sign choice. The remaining coordinates are $u/\sqrt2$.

The operator acting by plus on $U_2$ and minus on $U_3$ pairs each eigenline with its opposite. Taking normalized sums and differences of the paired unit eigenvectors gives orthonormal bases $y_i,z_i$ of $U_2,U_3$ with

$$
x y_i=2(x,u_i)z_i,\qquad x z_i=2(x,u_i)y_i .
$$

All three of $u_i,y_i,z_i$ have squares of norm two. Thus

$$
4=\|u_i y_i\|^2\le(u_i^2,y_i^2)\le4
$$

forces their squares to agree, using the same argument for $z_i$. For a unit tangent $x$ put $f_x=x^2/2-e$. The identities $(f_x,f_y)=(x,y)^2/2$ within each family show that the $u_i$ are orthonormal too. We obtain the **same** 23 remaining diagonal units in all three tables. The sole possible common rank-one projections are these and $e$. Indeed the off-diagonal components at each common diagonal unit belong to perpendicular tangent spaces, so a shared matrix must be diagonal. At each unit the three spaces are distinct by [uniqueness of the table from the tangent](CoordinateQuartic.md#the-actual-families-of-solutions).

## 5. A symmetry of the 852-dimensional algebra

Use the shared frame to index the three standard off-diagonal bases by unordered pairs $ij$. Different tables give perpendicular off-diagonal vectors by joint energies for unequal pairs and perpendicular tangents for equal pairs. Their sum with the 24 diagonals has dimension $24+3\binom{24}{2}=852$.

For products between tables the rule is particularly short. Different pairs give zero. For a shared index apply §4 at that index. The paired directions are fixed up to sign by the other diagonal unit since $f_x$ determines the line of $x$. For disjoint pairs use Norton and perpendicular squares. On the same pair,

$$
X_{ij}Y_{ij}=2\epsilon_{ij} Z_{ij},\qquad \epsilon_{ij}\in\{1,-1\},
$$

with the same sign under cycling by invariance. In particular this is a subalgebra. Permuting the three tables and fixing the diagonals preserves the entire product on it, including the signs.

**A check on the signs.** In fact one can choose the bases so all $\epsilon_{ij}=-1$. For a matching pair $a,b$ one has $a_0b=T(ab)/2$ with $T$ the ambient translation. Both sides have squared norm four and their inner product is four by $L_1^{\mathrm{amb}} a_0 b=2ab$. Thus $[a_2,b_0]=(ab)_1$. For different tables on distinct edges, $a_0 b=-b_0 a$ by skew symmetry and $ab=0$.

For distinct $i,j,k$ form the weight-three states

$$
u=(Y_{ij})_0 Z_{ik},\qquad v=(X_{ij})_0 Z_{jk},\qquad w=(X_{ik})_0 Y_{jk}.
$$

All have squared norm two by $\|a_0b\|^2=(a^2,b^2)$. Moving the matching modes across the inner product gives

$$
(u,v)=2\epsilon_{ij},\qquad (u,w)=-2\epsilon_{ik},\qquad (v,w)=2\epsilon_{jk}.
$$

For the second pairing reverse the order in $u$, and for the third reverse both $v,w$. The mode of index two kills weight two by $V_1=0$. Equality in Cauchy–Schwarz forces $\epsilon_{ij}\epsilon_{ik}\epsilon_{jk}=-1$. Change coordinate signs in one table to make all signs at one vertex negative. Every other sign is now negative by this triangle identity. These are choices of basis.

## 6. Counting the frames

Let $N$ be the number of common lines. On their perpendicular complement in $W$ every joint pattern has the changing form in every rotated basis, since an invariant pattern would give a common line there. Average the trace of the squared energy over unit directions. Each common line contributes $4\mathbb E(v,u)^4=12/(24\cdot26)=1/52$ by the spherical fourth moment. Each remaining dimension contributes $(13/32)/24$, averaging over a whole orthonormal frame. Thus

$$
3554=N/52+(196584-N)13/768,\qquad N=98280 .
$$

For one of these lines, on $W\cap z^\perp$ the six allowed energies of §1 have the following multiplicities. Interpolate using the zeroth through fifth moments in the [exact calculation](one_to_twenty_four.py). These are $196583,16380,3550,1419,1421/2,6015/16$.

| Energy | 0 | $1/16$ | $1/8$ | $1/2$ | $9/16$ | 1 |
|---|---:|---:|---:|---:|---:|---:|
| Multiplicity | 46,575 | 94,208 | 47,104 | 4,600 | 4,096 | 0 |

The zero space counts exactly the perpendicular coordinate directions among the common lines. Each unordered perpendicular pair gives a shared frame by §§3–4 with two distinguished positions. Conversely, at two positions in a shared frame the two eigenlines of §4 are uniquely the normalized sum and difference of the two other tables' edges, up to sign and interchange. Their directions in the first table bisect the given positions. These operations are inverse. Thus one table has

$$
\frac{98280\cdot46575}{2\binom{24}{2}}=8292375
$$

shared frames. This agrees with the [Leech count](../Notes/HairDistances.md#the-geometry-on-three-meeting-families). Each meeting point belongs to only one frame within the table because the other two families through it are unique.

## 7. Why the rest of the theory matters

Reflect **one** coordinate in the first matrix table, changing the sign of each incident edge. Do the same in the second and fix the third. This preserves all products in §5. It cannot extend to the whole algebra $B$.

In fact, at a common diagonal unit, the pure primary space has dimension two. In [equation (1) of the main proof](OneToTwentyFour.md#1-choose-a-weight-four-state), any energy with $AS\ne0$ would force $\dim P=1$ by the [commuting-operator argument](FlatModes.md#one-primary-and-three-traces). Thus the five-value spectrum of §3 of that proof applies. In particular there are 16,192 states of energy $1/4$. All are in $W$ and this energy admits no change. Choose a common line with matrix $2vv^t$ in this space. Its squared coordinate at the chosen position is $1/8$.

Let $v'$ be the reflected direction. Then $(v,v')=1-2/8=3/4$. On the original common line, multiplication by $e_{v'}$ has eigenvalue $2(3/4)^2=9/8$, excluded for $e_v$ by §1. Any algebra automorphism carrying $e_v$ to $e_{v'}$ would conjugate their multiplication operators. This obstruction does not even require an assumption of metric preservation.

The [lattice calculation](LeechFromProducts.md) refines the obstruction to a binary code condition on all coordinate signs.

Thus the permutation of the three descriptions is compatible with a large part of multiplication. The particular signs matter beyond that part. In the lattice presentation the [classical triality argument](../Notes/ThreePieces.md) supplies a compatible rotation on the full theory. Deriving that extension directly from the remaining products, with no lattice identification, is a distinct problem.

**Follow-up.** The [exchange proof](FrameSymmetries.md) constructs the permutation on the entire VOA using Ising involutions. The [kernel calculation](FrameSpaces.md) gives a further obstruction to lifting commuting signs.

[Licenses and reuse](../../LICENSING.md)
