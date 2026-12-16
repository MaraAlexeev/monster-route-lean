# Recovering the stars on the even space

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Point commutator](CalculatedSign.md) · [Line identities](Lines.md) · [Tensor calculation](TensorStars.md) · [Finite checks](even_stars.py)

We retain the hypotheses of [CalculatedSign](CalculatedSign.md), in particular the three given star commutations and one comparison of two calculated stars. The ordered product will follow. We use the conclusions of [Lines](Lines.md) and [TensorStars](TensorStars.md).

**Claim.** All 52 calculated stars agree with the given stars on the entire ternary space. In particular $z^x=w$ and $z^{x^{-1}}=zw$, and every proposed row invariance test follows. We need no fixed diagonal units here. Orthogonality of $x$ is optional.

[Read the illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#calculated-sign).

We first count the negative dimensions of $z^x$ within each point character. Then we show that a discrepancy at one point would force other discrepancies. The point and line equations leave just three short coordinates in doubt at each point. The thirteen triples are disjoint. Three of them could remove three times as many dimensions as the fourth can replace. This forces every discrepancy to vanish.

## 1. What is known on one line

Use right actions. Let $D=\{0,1,3,9\}$, $I=D\setminus\{0\}$ and number the points modulo thirteen. A line $H=D-j$ has anchor $-j$ and move $x_H=x^{U^j}$. For any $i\in H$ let $e_i(H)$ be the star obtained from $H$ by omitting $i$. The stars selected by rotation are $d_i=e_i(D+i-1)$. Each uses a line where $i$ is a nonanchor.

Write $E$ for the positive space of $z$ and $T$ for its negative space. Let

$$
t_H=z^{x_H},\qquad w_H=z\prod_{i\in H}s_i,\qquad
A_H=\{u\in E:u t_H=-u\}.
$$

Write $W_H$ for the span of the given singleton coordinates in this frame, so $W_D=W$ and $W_H=WU^j$. On $E$, $w_H$ is negative there and positive on the other coordinates. We have

$$
\prod_{i\in H}e_i(H)=z t_H,\qquad
e_i(H)|_T=s_i|_T,\qquad t_H|_T=w_H|_T .
$$

Here the calculated stars on one line commute, and all the calculated stars commute with $z$ and every $t_H$. The commutators of $e_i(H)$ with the point pairs are exactly those of $s_i$. On $E$ the point pairs therefore commute with each calculated star.

**Transfer through a line.** For any two lines $M,H$ through $i$, the stars $e_i(M),e_i(H)$ agree on $A_H$. Indeed their product commutes with every point pair. It commutes with $P_bH$ for $b\in H\setminus\{i\}$ by the four-node commutations, hence with $x_H$. It is the identity on $T$, and $A_H x_H\subseteq T$ by the three-sign calculation. If $i$ is a nonanchor on $H$, each star also agrees there with $s_i$ since $s_i$ commutes with $x_H$.

At the anchor $o$ the product on $H$ now gives, for every $v\in A_H$ and **any** line $M$ through $o$,

$$
v e_o(M)=-v\prod_{i\in H\setminus\{o\}}s_i. \tag{1}
$$

The three given nonanchor signs preserve $A_H$ since they commute with $x_H,z$. Thus any singleton coordinate known to belong to $A_H$ gives agreement with $s_i$ for every point $i\in H$ and every choice of its calculating line. For the anchor use (1) and the negative sign of $w_H$ on that coordinate.

**Using adjoints.** We can run the argument simultaneously for $x$ and $(x^*)^{-1}$, where $*$ is adjoint for the given nondegenerate form. Inverse adjoint preserves products and fixes all given isometries, so the second move satisfies the same hypotheses. Every known singleton and every coordinate agreement below is established for both moves by the same induction. Thus agreement of a calculated involution with a given sign on a short coordinate gives agreement on the corresponding coefficient as well, by taking adjoints. The symmetric summand is treated as one whole nondegenerate subspace. When $x$ is an isometry, the two arguments coincide.

## 2. The missing dimensions are known in each character

Work in the frame $D$. Separate $E$ by the three given infinity signs $s_i$ for $i\in I$ and products of two affine point operations. This gives the blocks $E_d$ indexed by the 2,048 code classes modulo $\Omega$. Further separate by the full point character $\chi$, writing $E_{d,\chi}$ for the result. We refer to such a space as a bin. The projections defining the bins preserve $A_D$. The signs in a bin read the three infinity bits of $d$, all the point signs, and in particular the four readings
$$
p_{12},\quad p_{12}p_1,\quad p_{12}p_3,\quad p_{12}p_9 .
$$
Conversely, within one block these readings determine the point character, since the affine signs are already known up to simultaneous reversal.

We claim that in **every** bin
$$
\dim(A_D\cap E_{d,\chi})=\dim(W_D\cap E_{d,\chi}). \tag{2}
$$
Use the commuting $K$ matrices on an eight-vertex cube from [TensorStars §1](TensorStars.md). A common eigenvector gives an eight-bit string $u$ of odd weight. Its sum on each of the three faces through vertex zero is even, since each nonanchor star is already the given star on $T$. At any vertex $a$, its reading on the corresponding negative even space is
$$
(u_a,u_{a\oplus1},u_{a\oplus2},u_{a\oplus4}).
$$

The sixteen permitted strings give all sixteen readings once at any chosen vertex. In binary coordinates $a=(a_1,a_2,a_3)$ the strings are $u(a)=a_1a_2a_3+\ell(a)+b$ for linear $\ell$ and constant $b$. These sixteen strings meet the parity conditions, and there is room for no others. Indeed the difference of two permitted strings has even sum on every face, including the opposite ones. Its values at a vertex and its three neighbors determine the other four values by the face equations. There are sixteen possibilities, as one can also check by enumerating the 256 strings.

Every cube has a regular vertex, where the entire even block is the 24-dimensional singleton space and equals $A_D\cap E_d$. Read the 24 strings there with multiplicities. They determine the four-sign counts at all eight vertices. The function `multiplicities` in [the checker](even_stars.py) compares these counts with the given singleton counts at all 2,048 vertices. They agree, proving (2). This uses only the labels and the elementary cube equations.

## 3. Two ways to rule out a discrepancy

Focus on point zero. For each $M=D-j$, $j\in I$, define the discrepancy
$$
h_M=e_0(M)s_0 .
$$
The two factors commute. In the frame of $M$ the star omitting the nonanchor zero has the form $(x_M P_bP_c)^3$ with $b,c$ distinct from zero. Both $x_M$ and $P_bP_c$ commute with $s_0$. Thus $h_M$ is an involution commuting with $s_0$. It fixes $T$ pointwise.

Both factors commute with the moves $x_N$ for **all three** lines $N=D-k$, $k\in I$, since zero is a nonanchor there. Also $h_M$ commutes with every point pair by cancellation of the commutators. For $\epsilon=\pm1$ let
$$
V_{M,\epsilon}=\{v\in E:v h_M=-v,\ v s_0=\epsilon v\}.
$$
These spaces are invariant under the point pairs and the three moves. Indeed $s_0$ commutes with the point pairs on $E$, and the entire negative space of $h_M$ lies in $E$ since $h_M$ fixes $T$ and respects the splitting by $z$. Thus the moves keep that negative space in $E$ even though they can take other vectors out of $E$. On $V_{M,\epsilon}$ the calculated star $e_0(M)$ acts by $-\epsilon$.

Write each point character as thirteen bits up to simultaneous complementation, with $P_aP_b$ reading their difference. To examine a line $N$, normalize the bit at one point $f$ outside $N$ to zero and fix all nine outside bits. This specifies an invariant subspace for $x_N$ in $V_{M,\epsilon}$ since pairs outside $N$ commute with $x_N$.

**Reversing two unequal readings.** Within this subspace every $P_f P_a$ for $a\in N$ is conjugate to $P_f N$. Indeed they are involutions whose product has cube one. All these operators preserve the subspace, since $P_f N$ is a point pair times $x_N$. Thus the negative dimensions of $P_fP_a$ and $P_fP_b$ agree. Subtract the dimension where both are negative. If one character has bits $1,0$ at $a,b$, there must be one with $0,1$ in the same outside group, with no constraint on the two other inside bits. This works on each of the three lines and for either $\epsilon$.

**Four readings on three leaves.** For $\epsilon=+1$ apply this test on the defining line $M$, where the four-node inversion $e_0(M)$ is negative. Put $\{a,b,c\}=M\setminus\{0\}$. In any occupied outside group, all four characters of the pairs among $a,b,c$ must occur.

To see this, each of $P_aP_b,P_aP_c,P_bP_c$ is conjugate by an even word in the diagram to its product with the inversion. In the signed permutation model of $D_4$, use the three leaf normals $e_1-e_2,e_1+e_2,e_3-e_4$ and the central normal $e_2-e_3$, here using $e_r$ for coordinate vectors. Complete the three leaves by the perpendicular normal $e_3+e_4$. The product of all four perpendicular reflections is the inversion. The permutation $(13)(24)$ and the change of signs on coordinates 1 and 3 induce two different double transpositions on these four reflections. They have determinant one, so are even words. Their group can take each pair to its complementary pair. All even words preserve the subspace in question, being generated by point pairs and products $P_a M$ inside the diagram. The three pair signs therefore each have equal positive and negative dimensions. The four joint multiplicities must all agree, by adding and subtracting these integer dimension equations. Equivalently, the three bits on the leaves must present every pattern up to complement.

Both tests concern the presence of a character, regardless of its multiplicity. They remain valid if we begin with an upper bound for the possible supports and repeatedly delete readings that have no required partners.

## 4. Alternating the two calculations

Keep two lists. A **known singleton** in the frame $D$ is a singleton coordinate proved to belong to $A_D$. A **marked coordinate** at point zero is a coordinate on which all three nonanchor calculations $e_0(M)$ agree with $s_0$. Alongside the 98,280 short coordinates, one mark represents agreement on the entire symmetric summand. We keep each assertion for both inverse-adjoint choices of the move.

Start with all 30,912 singleton coordinates on regular blocks, and no marks.

1. Mark each known singleton in every frame through zero, including the anchor frame, by §1. To check the frame $D-j$ on a short coordinate, take it back by $U^{-j}$ and consult the known list. The rotation is a signed permutation on these coordinates.
2. For each sign of $s_0$, start with the point characters still represented on the unmarked coordinates of that sign. This contains the support of each $V_{M,\epsilon}$ because a marked coordinate has zero coefficient throughout the negative space of $h_M$, by the adjoint observation in §1. Apply the two deletion rules of §3 until the list stops shrinking. For $s_0=+1$ perform this separately for each defining line $M$ and keep the **union**. For $s_0=-1$ only the first rule applies and the three calculations coincide. Mark all coordinates whose character is gone for their sign. Indeed the corresponding negative spaces have no coefficients there for either move, so $h_M$ fixes those coordinates by taking adjoints.
3. On a marked coordinate outside $W_D$, every vector of $A_D$ has zero coefficient. In (1) the sign of $e_0(M)$ on that coefficient is the given $s_0$, whereas the right side gives the opposite sign since $w_D$ is positive there. The same argument applies to the symmetric summand. In a bin where all nonsingletons have been marked, $A_D$ therefore lies in the singleton part and has the whole dimension of that part by (2). Add those singletons to the known list.

Repeat until both lists stop growing. All counts in this table come from [the finite certificate](even_stars.py). The two character counts are after deletion and union, before the next addition of known singletons.

| Known before | Characters for $s_0=+1$ | Characters for $s_0=-1$ | Marked short coordinates | Symmetric summand marked | Known after |
|---:|---:|---:|---:|:---:|---:|
| 30,912 | 599 | 2,877 | 79,200 | No | 41,130 |
| 41,130 | 0 | 287 | 96,777 | Yes | 48,069 |
| 48,069 | 0 | 4 | 98,271 | Yes | 49,107 |
| 49,107 | 0 | 1 | 98,277 | Yes | 49,125 |

## 5. Three coordinates per point

At point zero the unmarked short indices are $552,744,7336$, numbered from zero in [the flag construction](fromflag.py). They have trivial point character. The sets of given stars negative on them are respectively
$$
\{0,1\},\qquad \{0,3\},\qquad \{0,9\}.
$$
The thirteen rotated triples are pairwise disjoint. Indeed no element of $I$ is the negative of another member of $I$.

## 6. Three losses and one replacement

Let $R_i$ be the span of the three possible exceptions at point $i$. Write
$$
h_i=d_i s_i,\qquad r=\operatorname{rank}(h_i-1).
$$
Rotation makes $r$ independent of $i$. The operator $h_i-1$ vanishes on every coordinate outside $R_i$, including the symmetric and tensor spaces. Its restriction to $R_i$ thus has rank $r$.

For $i=1,3,9$ the entire $R_i$ lies in $W_D$. Indeed its three labels are the pairs $\{i,i+a\}$ for $a\in I$. Each meets $D$ in exactly one point, since all sums in $I+I$ lie outside $D$. The sign $w_D$ on each is therefore negative. The map

$$
W_D\longrightarrow E^3,\qquad
v\longmapsto\big(v(h_1-1),v(h_3-1),v(h_9-1)\big)
$$

has rank $3r$. Its three components use disjoint input triples, so the inputs for the three outputs can be chosen independently. Each $h_i$ here fixes $A_D$ pointwise by §1. Thus $A_D\cap W_D$ has codimension at least $3r$ in $W_D$.

Now apply (1) using $d_0$ as the calculating star. For $v\in A_D$ it gives

$$
v(1-h_0)=v(1+w_D).
$$

The right side is twice the projection outside $W_D$ in $E$. Its kernel in $A_D$ is $A_D\cap W_D$, and its rank is at most $r$ by the left side. As $\dim A_D=\dim W_D$, we obtain

$$
3r\ \le\ \dim W_D-\dim(A_D\cap W_D)\ \le\ r .
$$

Thus $r=0$ and $d_i=s_i$ everywhere. In particular $(d_1U)^{13}=1$ follows from the one comparison and the other hypotheses.

**If the product was given from the start**, there is an even shorter ending. At a remaining coordinate for point $i$, every $d_k$ except possibly $d_i$ acts by its given sign. Isolate $d_i$ in the product and apply the resulting word to the coordinate. The sign is the product of the other twelve given signs, hence the required one since $\prod_k s_k=1$. No reordering of the calculated stars is needed.

## 7. All four choices at each point

For any line $H$ with anchor $o$, use (1) with the calculating line of $d_o$. The left side now reads $v s_o$. This proves $A_H\subseteq W_H$, and equality follows by dimension. Every $t_H$ commutes with the transported stars, now the $s_i$, so it commutes with $w_H$. The two involutions are simultaneously diagonalizable. Equality of their negative spaces on $E$ therefore gives equality of their positive spaces too. Thus $t_H=w_H$ on $E$ as well as $T$.

There is no residual ambiguity even for the other calculating lines. Each of the three remaining coordinates at zero is a singleton in each of the three nonanchor frames through zero, as the checker verifies. Now these singleton spaces equal the corresponding $A_H$, so §1 gives agreement there for every nonanchor star. Rotation gives agreement at every point. The product formula on each line then gives the anchor star. This proves the claim.

In particular $A_D=W$ and $t_D=w$. By the given action of the row operations on singleton and tensor coordinates, both $E\cap Ex$ and $T\cap Tx$ are invariant under every row operation. This supplies the sign required for [the common basis argument](CycleFreedom.md). No generation or group identification theorem is used.

Run the finite checks with Python 3.10 or later and NumPy. They use only the binary data and signed rotation of the short labels.

~~~sh
python3 -B even_stars.py
~~~
