# Recovering the signs from products at weight three

[Overview](../WhatCommutingReveals.md) · [The two lattices](InversionSigns.md#checks-and-controls) · [Finite checks](rank_checks.py)

**Classical argument for human review · 12 December 2026.** In both rank-48 examples every conjugate of the inversion sign fixes weight two pointwise. Can we recover the signs from the next grade without first identifying any lattice, oscillator, frame or involution?

**Proposed answer for these two examples.** Use the invariant form and the products with inputs and output in $W_2,W_3$. The group of linear isometries of these two spaces preserving these products and fixing $W_2$ pointwise has order two for double Leech and order four for the two-code neighbor. Its nonidentity elements are precisely the restrictions of the conjugates of the inversion sign. In both cases each extends uniquely to the whole orbifold.

The dimensions of the two weight-two spaces already differ. The problem here is to locate the actual positive and negative spaces.

## The reconstruction

First form

$$
R=\operatorname{span}\{a_0b:a,b\in W_2\},\qquad P=R^\perp\cap W_3 .
$$

Here $a_j b$ denotes the coefficient of $z^{-j-1}$ in the field of $a$ applied to $b$. On $P$ take the simultaneous irreducible spaces of the operators $a_1$ for all $a\in W_2$. In these examples $P$ is invariant and the decomposition is unique.

| Example | Pieces of $P$ | Nonidentity sign changes |
|---|---|---|
| Double Leech | One of dimension $2^{24}$ | Reverse the whole piece |
| Two-code neighbor | Three of dimension $2^{23}$ each | Reverse any two pieces |

All signs act trivially on $R$. This is a determination from the indicated products, independent of the choice of bases. We use lattice coordinates only to prove it works.

## What two weight-two inputs produce

Write $K=L$ for double Leech. For the other example use $K\subset L=K\cup(h+K)$ from the [construction](InversionSigns.md#checks-and-controls). In both cases $W_2=(V_K^+)_2$, and we claim $R=(V_K^+)_3$. The inclusion follows by closure. For the reverse, the ordinary [lattice fields, equations (5.15)–(5.21)](https://arxiv.org/pdf/hep-th/9410029#page=30) give three cases.

* At zero momentum we need all $u(-2)v(-1)\mathbf1$. A quadratic with symmetric matrix $A$, normalized with a factor $1/2$, has mode zero sending $v(-1)$ to $(Av)(-2)$ by commutation. Applied to a quadratic with matrix $B$ this gives the coefficient matrix $AB$. Products of symmetric matrices span all matrices, as one sees using diagonal matrix units.
* At a norm-four line $\{\pm u\}$ we need one oscillator on the odd exponential. Mode zero of the same quadratic acting on the even exponential gives that oscillator in direction $Au$. These directions span the full space.
* For a norm-six vector $v$ find a norm-four $u$ with $(v,u)=3$. Then $v-u$ has norm four and $(u,v-u)=-1$. Mode zero on the two even exponential lines gives a nonzero multiple of the even line at $v$. The crossed terms have positive pairing and contribute nothing.

Here are the existence checks in the third case. In double Leech, $v$ lies in one factor. For the shortest shell of that factor let $t=(v,u)^2$. The minimum norm gives $t\in\{0,1,4,9\}$. By the [Leech design moments](MissingHalf.md#which-involution) the ratio of the third moment of $t$ to the second is $30/7>4$. Thus some $t=9$.

For the code case use orthogonal coordinates $b_i^2=2$. A norm-six vector in $K$ has either a signed half-octad and one outside coordinate $\pm1$, or a signed half-dodecad. Three unit coordinates would give nonintegral pairing with $h=\sum b_i/4$. In the first case take matching signed unit coordinates at the outside position and one inside the octad. In the second, choose an octad through five dodecad positions. It meets the dodecad in exactly six by self-orthogonality and minimum distance eight. Take the half-octad matching the six signs and choose the last two signs to give an even number of minuses. In each case the result lies in $K$ and pairs to three.

For completeness the octads through five positions exist because two distinct octads cannot share five, and $759\binom85=\binom{24}5$. The standard [Golay model](https://arxiv.org/pdf/0810.5395#page=8) and the [binary check](../AxisMoments/commuting_coordinates.py) supply the code data.

## Why the pieces are intrinsic

The invariant form pairs opposite momenta, and the original sign separates the twist. Thus $R$ is nondegenerate and $P$ consists of the twisted ground space $T$ and, in the second case, the even lines $A$ at norm six in $h+K$. These spaces are preserved by the weight-two modes $a_1$ by momentum and degree. On $T$ an even exponential at norm four acts by a nonzero multiple of the corresponding lattice lift. Indeed [Dolan, Goddard and Montague, (5.34)–(5.45)](https://arxiv.org/pdf/hep-th/9410029#page=33) give the ground-to-ground term of a momentum $u$ as

$$
(4z)^{-(u,u)/2}\gamma_u
$$

in their convention. The two contributions to the inversion-even state agree by inversion covariance since inversion is scalar on the ground space. This also applies at norm six with mode two.

The lifts for all classes in $L/2L$ form a basis of $\operatorname{End}T$. Distinct lifts are trace-orthogonal after taking the inverse of the first factor by the [commutator rule](InversionSigns.md#the-ingredients), and there are $2^{48}=(\dim T)^2$ classes.

* In double Leech the norm-four classes span $L/2L$. Indeed every nonzero class in either factor pairs oddly with some shortest vector, by the [norm-four and norm-eight counts](MissingHalf.md#which-involution) and the norm-six argument above. The weight-two actions therefore generate the full matrix algebra on $T$.
* In the second case the norm-four vectors generate $K$. The signed pairs of unit coordinates span the even-sum integer lattice. The positive half-octads lie in $K$ and the octads span the code in both blocks. These account for every coset of that integer lattice in $K$. Their images modulo $2L$ therefore span the hyperplane perpendicular to $a=2b_1$. The algebra on $T$ is exactly the commutant of $\gamma_a$, since the basis elements commuting with this lift are precisely the ones in that hyperplane. The lift is an involution with trace zero. Thus $T=B\oplus C$ consists of two inequivalent irreducible pieces of dimension $2^{23}$.

In the second case the old shifted lines at norm six have coordinates $\pm1/4$. The minus positions form a word of the code $G_{24}\oplus G_{24}$, and every word works since its weight is divisible by four. Opposites correspond to complements, giving $2^{23}$ lines. The oscillator quadratic energies distinguish the lines because the matrices $vv^{\mathsf T}$ distinguish momenta up to sign. A generic direction separates every line from the constant twisted energy $1/16$ as well. On any octad, take the signed half-octad matching the input signs. It lies in $K$ by self-orthogonality. Its even exponential acts by mode one to flip exactly these eight coordinates, since the cancelling term has pairing $-2$. The octads generate the code, so all lines are connected. This proves irreducibility of $A$ and completes the multiplicity-free decomposition.

## Why exactly these signs extend

Any candidate isometry fixes $R$ pointwise, and on $P$ commutes with every $a_1$. It is therefore scalar on each piece. The pieces are pairwise orthogonal and nondegenerate by the original sign and, on $T$, the lifted frame involution. Each scalar is $\pm1$.

In the second case a shifted norm-six line in $A$ has mode two acting on $T$ by a nonzero multiple of $\gamma_v$ as above. Since $(2b_1,v)$ is odd, it interchanges $B$ and $C$. Hence the three scalars obey

$$
\lambda_A\lambda_B=\lambda_C .
$$

This leaves at most four possibilities. The original sign and the two [triality conjugates](InversionSigns.md#every-frame-moves-the-sign) realize all three nonidentity cases. For double Leech the original sign already realizes the sole nonidentity possibility.

Finally any full automorphism fixing $W_2$ pointwise preserves the original division by the [generic energy argument](InversionSigns.md#above-rank-32). It restricts on the old algebra to a character trivial on all norm-four vectors, hence trivial on $K$. This leaves at most $[L:K]$ choices, each with at most two lifts. The listed automorphisms exhaust that bound, giving uniqueness. The extension step uses the lattice theory. No general extension principle for truncated products is assumed.

**Limit of the test.** The proof uses the short-vector decompositions of these examples. In particular, a norm-six vector which is not a sum of two norm-four vectors gives an extra line in $P$. The corresponding general-rank claim would need another argument.

[Finite checks](rank_checks.py) · [Licenses and reuse](../../LICENSING.md)
