# Obstruction to the first four collision identities

[Overview](../FirstGap.md) · [Collision criterion](Hyperelliptic.md#6-a-collision-criterion) · [First four powers](LowPowers.md) · [Transfer](GramReduction.md) · [Four fields](LeechProbes.md) · [Six fields](SixthOrder.md)

**13 December 2026 · AI-generated argument for human review**

Use the hypotheses and notation of [the hyperelliptic argument](Hyperelliptic.md). Write $T_m=L_m^{(1)}+L_m^{(2)}$ and $A_m=L_m^{(1)}-L_m^{(2)}$. Then $A^s=A_{-2}^s|0\rangle$.

**Claim.** For $2\le s\le5$, $A^s\notin E_{s-1}$. In particular the seven dimensions observed in the odd weight-six calculation exhaust the full space $(E_1)_6$ of odd vectors. There is no bound on the weights of the generators used in the words.

## 1. Replacing matched pairs by two fields

Use the exchange involution of $U=V\otimes V$. The [permutation construction](https://arxiv.org/abs/math/9803118) has twisted module $V$ with operator $L_0/2+3/2$. The involution has type zero. The four sectors consist of $U^+, U^-$ and the half-integral and integral parts of this twisted module. Write $G$ for the lowest vector of the half-integral part, of weight $3/2$. The other twisted part starts at weight **three**, since $V_1=0$. The exchange-odd part $U^-$ starts at weight two. All positivity conditions hold.

Use the abelian intertwining algebra of these four spaces from [van Ekeren–Möller–Scheithauer, Theorems 4.1 and 5.16](https://arxiv.org/pdf/1507.08142). On the two untwisted sectors its products agree with ordinary products up to nonzero scalars on the channels, by multiplicity one. These scalars cannot affect spans. Write the charges of $A,G$ as $(0,1),(1,1)$ respectively. One may take associator 1 and commutation factors $\Omega((a,b),(c,d))=(-1)^{ad}$ by the classification by the trace quadratic form in §4. Rescaling each channel has the same harmless effect. In particular the $G$ fields have fermionic exchange with each other and square-root monodromy with $A$.

Consider the two-$G$ state

$$
(4r)^3G(2r)G(-2r)|0\rangle
$$

normalized to vacuum coefficient one. At equal radii interpret this expression by translation, as $(4r)^3\exp(-2rT_{-1})Y(G,4r)G$ at each output weight, up to the common normalization. Its components of weight $2k$ are $r^{2k}$ times

$$
d_k C_k +\sum_{i<k}P_{ki}(T_{-1},T_{-2},\ldots) C_i,\qquad d_k\ne0\qquad(1)
$$

with $P_{ki}$ homogeneous of level $2k-2i$. Odd weights vanish. To see this, use [Gui, Main Theorem 2.25](https://arxiv.org/pdf/2111.04662) with two twisted slots and an untwisted slot at infinity. The covering sphere is $z=t+r^2/t$. The twisted entries lift to vacuum vectors and may be removed. At the lifts of infinity use $x=1/t$ and $x=t/r^2$, respectively. At **both** lifts the specified base local coordinate is

$$
y=1/z=x/(1+r^2 x^2).
$$

With the $x$ coordinates the two-point pairing on the covering sphere is the invariant pairing scaled by $(r^2)^k$ at equal weights $k$ (a convention for the coordinate at infinity may contribute $(-1)^k$). The two-point normalization is nonzero in every nonempty weight. The common tangent-to-identity odd coordinate change at the lifts acts by the same positive even Virasoro modes on both test slots. Transposing gives only diagonal negative even modes on the state. This proves (1), including the triangularity and parity. Taking $r=1$ and comparing individual homogeneous components is enough.

For clarity on identifying the block, restricting the lifted functional to the two half-integral sectors and $U^+$ gives a three-point block for $U^+$, since every invariant field has untwisted Ward identities there. It is nonzero on the two lowest vectors with the vacuum by the lifted calculation. This space has dimension one by the fusion rule. It therefore agrees after normalization with the abelian intertwining algebra product tested at infinity. There is no need to identify choices of intertwining operators in different sectors simultaneously.

Since $V_1=0$, (1) at weight two has only a diagonal stress term. The term is nonzero by the primary stress Ward identity for $G$, of weight $3/2$, at central charge 48. Consequently the only singular coefficients of $G G$ are vacuum at order three and a multiple of $T$ at order one, using translation to pass from symmetric coordinates to the OPE. The only singular coefficients of $A A$ lie in the vacuum and diagonal Virasoro descendants by the ordinary stress OPE. The $G A$ collision has at worst a half-pole, since the lowest output weight is $3$ and $3-3/2-2=-1/2$.

By (1) each $C_k$ is a linear combination of coefficients of two $G$ fields and descendants by diagonal stress modes applied to such coefficients. Thus arbitrary words in $E_j$ may be bounded by words in $T,A,G$ with at most $j$ occurrences of $A$ and any even number of $G$ fields. Iterated products in any bracketing are coefficients of the corresponding products on the vacuum, up to nonzero channel scalars. Equivalently one may use the abelian intertwining Jacobi identity to change brackets. No equality of filtrations is required.

## 2. A degree bound with arbitrarily many insertions

Fix the output weight $w$ and consider $2n$ fields $G$ at $z_i$ and $j$ fields $A$ at $x_l$. Allow diagonal stress modes for free. They can first be put on the left of the whole product. The commutator of $T_m$ with a primary field is its usual first-order differential operator, so moving a nonnegative $T_m$ to the right removes it. Negative modes remaining on the left act on outputs of strictly smaller weight. This procedure also handles stress insertions arising in a singular coefficient below.

At weight $w$ take the quotient by the span with fewer pairs of $G$ and at most $j$ fields $A$, or the same number of $G$ and fewer $A$, allowing all diagonal stress modes throughout. In this quotient the fixed-weight vector-valued function

$$
\prod_{i,l}(z_i-x_l)^{1/2}\,
 \left[ G(z_1)\cdots G(z_{2n})A(x_1)\cdots A(x_j)|0\rangle\right]_w\qquad(2)
$$

is polynomial and alternating in the $z$ variables. Indeed the mixed factors remove the mixed monodromies and the possible half-poles. The pure collisions have only the singular coefficients just listed, which vanish in the quotient. There are no poles at a single coordinate zero, by putting that field next to the vacuum. One can see polynomiality directly from abelian intertwining locality. Before quotienting multiply (2) further by the products of the cubed $G,G$ differences and fourth powers of the $A,A$ differences. Reordering to put any chosen variable innermost shows the resulting common formal series has no negative powers in that variable, since all difference factors are expanded toward the innermost variable and creation on the vacuum has no pole. The same holds for every variable, and fixed total degree makes it polynomial. Removing the pure factors after quotienting is justified by divisibility along each pair diagonal. In (2) take consistent branches, for instance $G$ outside $A$ in the initial expansion. Exchanging two $G$'s contributes the sign $-1$ and permutes the mixed factors.

The degree of (2) is $w-3n-2j+nj$. The alternating Vandermonde has degree $n(2n-1)$. A new vector therefore requires

$$
w \ge 2n^2+2n+(2-n)j.\qquad(3)
$$

If $w\le10$ and $j\le3$, the bound fails for every $n\ge2$. By induction on the pair count, then on $j$ and weight, all outputs reduce to zero or one pair of $G$, with no increase in $j$. For arbitrary extra stress insertions use the stripping argument above. This argument reduces each finite word, even if intermediate weights or the original pair count are large.

## 3. Removing the last pair

With just two $G$ fields, reorder them to the right and expand the other fields in modes outside them. Locality allows this ordering for a spanning argument. In detail, a linear functional at the specified weight annihilating every coefficient in this ordering annihilates the rational function after clearing the mixed square roots, hence every other expansion or iterated coefficient. Now apply (1), using translation to move the midpoint as necessary. The result lies in the span of monomials of $T_m,A_m$ on $C_k$, with the original bound on the number of $A$ modes.

The commutators of $T,A$ preserve this bound since two $A$'s commute to diagonal Virasoro and scalars. For $m>0$, adjointness for the invariant bilinear form gives

$$
T_m C_k=T_{-m} C_{k-m},\qquad A_m C_k=-A_{-m} C_{k-m}.
$$

Also $T_0 C_k=2k C_k$, $A_0 C_k=0$. Thus only ordered negative-mode monomials are needed, by commuting nonnegative modes to the right and reducing $k$ when a positive mode reaches the pair. Terms with negative index $k-m$ are zero.

[The primary counts](check_primary_counts.py) are checked through weight nine. For $2\le k\le 5$ the primary subspace of weight $k$ is nonzero. For example subtracting vacuum and lower Verma descendants from $J$ gives the multiplicities $196883,21296876,842609326,19360062527$ respectively. The vacuum Virasoro module at $c=24$ has only its usual translation relation and positive integral highest weights give irreducible Verma modules. This follows from the Kac determinant since in the parametrization $c=13-6(t+t^{-1})$, $t$ is nonreal of modulus one, so real roots require equal Kac indices and then are nonpositive. The summands split orthogonally by induction on weight using nondegeneracy of their Gram matrices. Positivity of the ambient metric is unnecessary.

Take the largest $k\ge2$ in a proposed expression for a pure vacuum-pair descendant. Project to the two copies of the primary weight-$k$ Virasoro modules. No lower $C_i$ contributes. The projection of $C_k$ is the nonzero primary metric tensor. On it all ordered negative $T,A$ monomials are independent by PBW in the two Verma modules, since $T,A$ are an invertible linear change of generators. Thus every coefficient with this $k$ vanishes. Descend on $k$ to leave just the vacuum pair. For that pair ordered modes of indices at most $-2$ are independent, with the $-1$ modes ordered to the right and killing the vacuum.

It follows that $A_{-2}^s|0\rangle$ cannot occur with fewer than $s$ relative modes. Exchange parity allows using $j=s-2$ in the proposed identity, so (3) applies through $s=5$.

At weight six and odd parity with $j=1$ the vacuum pair gives five ordered monomials (one relative mode and any diagonal modes of index at most $-2$). The $k=2$ channel gives two more, $A_{-2}C_2$ and $T_{-1} A_{-1} C_2$. The $k=3$ channel gives none. These seven independent states are present since $T\in B$, and agree with the dimension detected in [the weight-six calculation](OddSix.md).

**Limit.** At weight twelve the four-$G$ term can be the Vandermonde itself. Its coefficient requires an additional test. None of these exclusions proves existence or nonexistence of a symmetry.
