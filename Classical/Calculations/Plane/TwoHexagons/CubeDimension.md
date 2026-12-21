# How much dimension do five cubes force?

[The drawing](TwoBraids.md) · [Ternary model](Triple.md) · [Exact check](cube_dimension.py) · [Output](cube_dimension.txt)

**A proposed lower bound.** Take any finite-dimensional complex representation of the two-braid presentation in which the binary switches are distinct. Its dimension is at least **196,879**. In fact, up to dimension 200,000, the part of the binary character left after removing local invariant vectors is uniquely determined, after normalizing a possible parity sign.

The reason is that **some distinct binary motions become conjugate on the ternary triple**. Their traces must agree. The two unused cubes give several tests for each conjugacy. The list of ordinary characters on the binary side then leaves just one nonzero combination in this range.

This calculation uses the five-cube and triple results of this project, plus the ordinary character table of the binary orthogonal group. It uses no Monster character values or existence or identification theorem. The comparisons alone do not construct a representation. The [last four dimensions](#the-last-four-dimensions-from-six-edges) follow if we also assume the earlier orbit counts. The numerical cutoff makes this a finite exclusion test. The search was motivated by the familiar dimensions near 200,000.

The [sixth tetrahedron](SixthAxis.md) addresses a different question. Its exact minimum uses extra geometric rules. We have not derived those rules from these 186 comparisons.

## Normalize one sign

Let $L$ be the group of binary switches, $A=L\times\langle G\rangle$, and $W$ the binary switches on cubes 0, 1, 2. Use the [one remaining commutation](SixBeads.md#one-remaining-commutation) and the [proof for each triple](Triple.md#why-the-full-local-action-is-forced). The representation receives the linear ternary triple group $J$. Its scalar involution maps to an element $c$, possibly the identity. It is the same element for triples differing at one cube by the [sign comparison](SixBeads.md#the-exact-overlap-including-the-possible-sign). Relabeling and connectivity give a common $c$ for all ten triples.

Consequently $c$ is central. Indeed it centralizes each triple. Together these contain all the single and three-slot switches, which generate $L$, as well as $G$ and the hub. On the $-1$ eigenspace of $c$, twist by the character assigning $-1$ to every original switch. This is a character by the presentation and takes $c$ to $-1$ since on the linear triple it is the determinant. Equivalently, the six-place reversal has odd length and its binary counterpart has even length. After this change the triple action factors through $J_0=J/\{\pm I\}$. Distinct switches stay distinct because they all received the same sign on that summand. The dimension did not change.

## Forty-three conjugacies

Use the labels $F=W\times\langle G\rangle$ and the spectator interchange $\tau$ of [the two unused cubes](BeadCharacters.md#why-the-two-unused-cubes-matter). Cubes 3 and 4 have axis groups $S_3$ centralizing $J_0$. Their pure interchange $\tau$ commutes with $F$ and induces the outer automorphism of $J_0$ represented by

$$
Z=\operatorname{diag}(-1,-1,-1,-1,-1,1,1).
$$

In particular $J_0$ together with this interchange has the multiplication rules of the full projective orthogonal group. It suffices that these rules hold in the representation.

Take $x,y\in F$ and $t=0$ or $1$. Suppose a ternary isometry $D$ gives

$$
xZ^t D=\pm D y Z^t.
$$

We use the ternary matrices for $x,y$ here. We can choose the conjugator in $J_0$. Indeed $J_0$ has index two in the projective orthogonal group and $Z$ lies outside it, so if necessary replace $D$ by $DZ$. This preserves the equality since $Z$ centralizes $F$ and itself.

Thus $x\tau^t$ and $y\tau^t$ are conjugate by an element centralizing both spectator axis groups. For every spectator operation $s\in S_3\times S_3$ we obtain

$$
\chi_A(x\tau^t s)=\chi_A(y\tau^t s).
$$

With $t=0$ use the six unordered pairs of class representatives from the two copies of $S_3$. With $t=1$ use three representatives in just one of the slots. We need only these examples. No claim of exhaustive generation of all trace identities is necessary.

The [certificate](cube_dimension.py) gives 19 isometries of the first kind and 24 of the second, for $19\cdot6+24\cdot3=186$ comparisons. It checks each isometry and the displayed matrix equality directly. In particular there is no ambiguity from recognizing ternary table columns.

### Dictionary for the certificate

The 25 entries in `words` are short words in seven switches. Use the seven-space coordinates $(\alpha_0,\alpha_1,\alpha_2,d,h,e,f)$ with quadratic form $x_0^2+x_1^2+x_2^2+dh+ef$, where $dh$ and $ef$ denote the corresponding coordinate products. In the binary drawing identify each cube plane with two bits. The dictionary is

| Word letters | Ternary reflection normals | Binary vectors in the three planes |
|---|---|---|
| 0, 1, 2 | $\alpha_i$ | 1, 4, 16 |
| 3, 4, 5 | $\alpha_i-d$ | 2, 8, 32 |
| 6 | $d+h$ | $1+4+16=21$ |

Read words from left to right on rows. Element $2j$ uses word $j$ counting from zero. Element $2j+1$ also applies $G$, reflection in $e+f$. For each entry of `pairs`, the first number is $t$, the next two are these element indices, and the string is the isometry in row order over $\mathbb F_3$.

## Which binary character can pass?

Use the ordinary table `O10-(2).2` of the [GAP character table library](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/doc/manual.pdf). For $A$ take both possible $G$ signs on each irreducible of $L$. Retain **all** rows of dimension at most 200,000. Larger constituents cannot occur in this search. This gives 172 columns.

For each binary operation compute the fixed counts on the nonsingular vectors and the nonzero singular vectors, and the binary sign. The counts correspond to the trivial character plus rows 5 and 7, or rows 3 and 7, respectively. See [recognizing the columns](BeadCharacters.md#recognizing-the-columns) for the rank-three argument. Use the same information on powers to identify the table column. Every column used here is unique by those tests. The certificate counts by norm in the six active binary coordinates and the four spectator coordinates separately, then combines the counts by adding the norms modulo two. The two-plane interchange has positive binary sign, as its moved space has dimension two. Equivalently it is the product of four reflections in the triple argument.

Let $M$ be the integer matrix of differences of the 172 character values on our 186 pairs. For a representation we need

$$
Mm=0,\qquad m_i\in\mathbb Z_{\ge0},\qquad \sum_i d_i m_i\le200000
$$

where $d_i$ are the character degrees. The trivial character column is zero. Remove only this column, equivalently setting its multiplicity to zero. This is subtraction **on restriction to $A$**, with no assertion that the invariant vectors form a submodule of the full group.

Reduce modulo 1,000,003, a prime larger than the cutoff. Exact elimination from left to right gives 113 pivots and **58 free columns**. Only eight free columns have degree below 80,000. Their degrees are

$$
10692,\ 10692,\ 15147,\ 15147,\ 15708,\ 22848,\ 22848,\ 39270.
$$

Enumerate all multisets of free constituents within the dimension budget, using nondecreasing column indices. There are 119,146 including the empty multiset. For each one the pivot multiplicities are determined modulo the prime. Since every multiplicity is at most 200,000, each has at most one possible lift. Retain only lists within budget and check the original integer equations. The products and sums fit in signed 64-bit arithmetic. For example even summing 172 terms of size $1000003^2$ uses less than $2^{48}$.

There is just one nonzero answer. In the following table each row number is repeated according to multiplicity.

| $G$ acts by | Ordinary row numbers |
|---|---|
| $+1$ | 2, 5, 5, 6, 7, 9, 9, 9, 10, 11, 13, 13, 17, 19, 23, 37, 47 |
| $-1$ | 1, 2, 5, 6, 9, 9, 12, 13, 16, 17, 47, 48 |

Its dimension is **196,879**. This also agrees term by term with the [earlier binary choice](bead_characters.py) after its five trivial constituents are removed. Those multiplicities were not inputs to the search. The zero answer would make all binary switches trivial after the sign normalization, which contradicts distinctness. This proves the bound. The 186 tests alone cannot account for any further invariant vectors since one can always add the trivial character.

## What the seven directions now predict

Let $t$ be the multiplicity of the trivial character on $A$ after the sign normalization. In the normalized representation of dimension at most 200,000 every single switch has a negative eigenspace of dimension **96,256**. For the [seven commuting turns](FiveSolids.md#what-seven-digits-capture), use the form

$$
q(x_0,\ldots,x_4,u,v)=\sum_i x_i^2+2uv.
$$

The [normalizing moves](FiveSolids.md#what-seven-digits-capture) are transitive on each nonzero shell. The commuting turns can simply be pulled back to the formal seven-space. This argument needs no injectivity of that map. The products of three, one and two independent cube turns give representatives, so the binary result determines the following traces. An ordinary Fourier sum determines the character multiplicities on the dual space, identified with the seven-space by the dot product with the last two coordinates interchanged.

| Shell | Size | Trace on each group element | Multiplicity of each frequency |
|---|---:|---:|---:|
| Zero | 1 | $196879+t$ | $625+t$ |
| Nonzero null | 728 | $49+t$ | 90 |
| Norm one | 756 | $778+t$ | 81 |
| Norm two | 702 | $778+t$ | 99 |

For the Fourier sum, pair an element with its negative. The two roots of unity sum to 2 on the kernel of the frequency and to $-1$ elsewhere. The uniform term $t$ contributes only at frequency zero. The nonzero frequencies therefore account for $196254$ dimensions, independently of $t$.

There is also a count in the [extraspecial group of the five cubes](SixBeads.md#why-the-turns-cannot-all-commute). Its central turn $z$ is nonzero null. Each nonidentity central eigenvalue occurs in

$$
(196879-49)/3=65610=270\cdot3^5
$$

dimensions. To see the factor $3^5$ directly, fix one such eigenvalue and split by all five cube turns. The five independent conjugations in the extraspecial group shift the five exponents freely because their commutator pairing is nonsingular. All $3^5$ spaces have equal dimension, hence dimension 270. There are also $\binom53 3^3=270$ three-cube marks. We have no canonical matching between that set and a basis of these spaces.

## The last four dimensions from six edges

There is a short way to finish the lower bound **if we import the project's global count**. It uses the [nine-position result](NineRows.md), including finiteness, simplicity, the switch class, adjacency and the orbit counts. This part is conditional on that substantial earlier argument. It gives a different ending to [the previous minimum proof](Witness/README.md).

Work in the simple quotient by the odd center. The common central sign above is trivial there. Take a nontrivial irreducible complex representation of degree $d\le196883$. It is faithful, so the local calculation applies and $196879\le d\le196883$.

A switch has trace $a=d-192512$. Products of two ordinary letter transpositions sharing one letter have trace $b=d-196101$. Products of three disjoint transpositions have trace $c=d-196608$. These are the words `0`, `03` and `012` in the certificate. Indeed take the lettering with the hub outside the three active slots. A slot gives the three transpositions on its own three letters.

To see which pairs have these traces, use [the eleven adjacent swaps](TwoBraids.md#from-two-braids-to-eighteen-switches). The first and seventh, $H$ and $n$, label adjacent vertices of the graph. Here $H$ is the third parallel row. This is the [defining pair up to the row interchange](EightTurns.md#two-graphs). Thus any two disjoint letter transpositions are adjacent, by conjugating with letter permutations.

* Two overlapping transpositions have a common neighbor disjoint from both and product of order three. Hence they are in position $B$.
* The product of two disjoint transpositions is itself a switch by the adjacent product rule. It commutes with a third disjoint transposition. The resulting product has trace $c$, different from $d$ and $a$. These two switches are therefore distinct and nonadjacent, in position $C$.

Now fix a switch $x$. Reduce the counts of the possible second switches $y$ modulo 23. Only three rows remain.

| Position of $y$ | Count modulo 23 | Trace of $xy$ modulo 23 |
|---|---:|---:|
| Itself | 1 | $d$ |
| Commuting nonneighbor | 1 | $d-4$ |
| Braid | 4 | $d-3$ |

These are exactly the counts of the same edge, the opposite edge and the four incident edges of a tetrahedron. It is an arithmetic comparison. We have not exhibited a tetrahedron fixed by an element of order 23.

Let $N$ be the size of the switch class. The sum of its matrices is scalar by irreducibility, with scalar $Na/d$ by taking the trace. Multiply by the matrix of $x$, take the trace and clear the denominator. Then

$$
N a^2=d\sum_y \chi(xy).
$$

The omitted orbits contribute multiples of 23 in the ring of algebraic integers, since the traces are constant on orbits and are sums of roots of unity. The remaining terms are integers, so this gives an integer congruence. Indeed a rational algebraic integer is an integer. Since $N\equiv6$ and $a\equiv d-2$, we get

$$
6(d-2)^2\equiv d\big[d+(d-4)+4(d-3)\big]\pmod {23}.
$$

Cancel the quadratic terms. The answer is $8(d-3)\equiv0$. Thus **$d\equiv3\pmod{23}$**. The only possibility in the interval is 196,883. The earlier [graph construction](NineSpectrum.md) supplies this degree. Requiring both a nontrivial action and a nonzero fixed vector gives the minimum 196,884 by complete reducibility and adding one fixed line. The geometric problem [with two colored edges](ThreeRightAngles.md) forces that extra line by perpendicularity instead.

**Can one avoid the global count?** A sufficient replacement for the residue table would be a symmetry of order 23 acting by conjugation and fixing $x$ whose only fixed switches are the six transpositions of a four-letter group, with opposite edges in position $C$ and incident edges in $B$. This would have to be a different configuration from four of the original twelve letters, where disjoint transpositions are adjacent. All other switches would occur in packets of 23. This would still require a finite class and the stated local trace types. The congruence alone cannot certify that fixed configuration.

## Replay

Download [CTblLib 1.3.11](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz). Run `python3 -B cube_dimension.py /path/to/ctbllib-1.3.11.tar.gz` with NumPy and Python 3.10 or later. The script verifies the archive checksum and reads the one ordinary table as text. No other project files, optimizer, installed GAP or network access during the replay are needed. The last arithmetic check takes the nine counts as input. It does not reprove them. The [transcript](cube_dimension.txt) includes the signed multiplicities.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
