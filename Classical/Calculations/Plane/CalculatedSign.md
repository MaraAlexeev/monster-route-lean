# One commutator recovers the central sign

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Construction](FromFlag.md) · [Three tests](ThreeTests.md) · [Two certificates](calculated_sign.py) · [All thirteen lines](Lines.md)

**Later result.** The [two-line argument](PairTheorem.md) derives the comparison imposed below from the remaining hypotheses in this model.

Draw thirteen dots on a circle. At each dot calculate one involution, called a star, from a line through it. Take two dots. Ask that the two stars change the switch for their pair in exactly the same way by conjugation. This comparison follows, for adjacent dots, if the ordered product of all thirteen stars is one. Go around the circle. **There is only one change to identify.**

Here we identify it in the ternary construction. The last step uses one cube. The number of unchanged directions in a particular 24-space is either zero or eight. Rotation requires a multiple of three.

## 1. Statement and assumptions

Keep the ternary action of the point pairs, the given stars and the rotation from [FromFlag](FromFlag.md). Write $g^h=h^{-1}gh$, $[g,h]=g^{-1}g^h$, $p_{i,j}=P_iP_j$, $p_i=p_{0,i}$ and $D=\{0,1,3,9\}$. The sign $z$ fixes the symmetric and short summands $E$ and negates the tensor summand $T$. It commutes with the given bit group and the rotation. Assume an invertible linear map $x$ satisfies

* $(p_i x)^3=1$ for $i\in D$ (in particular $x^3=1$) and $(p_i x)^2=1$ otherwise,
* $[x,s_i]=1$ for the three **given** stars at $i=1,3,9$,
* $x^{-1}p_{-j}y=y^{-1}p_{-j}x$ for $y=x^{U^j}$ and $1\le j\le12$.

Define the **calculated** stars and impose one comparison, for **any one pair** $a\ne b$,

$$
d_1=(x p_3p_9)^3,\qquad d_i=d_1^{U^{1-i}},\qquad
d_a p_{a,b} d_a=d_b p_{a,b} d_b .
$$

For example take $a=1,b=2$. We do not prescribe the common value or assume the calculated stars commute. The ordered product in [the choice of factor](Signs.md) implies this comparison for that pair. The [final argument](EvenStars.md#6-three-losses-and-one-replacement) recovers that product from the comparison.

**Claim.** For every even point mask $A$, with $p_A=\prod_{a\in A}p_a$,

$$
[d_i,p_A]=z^{[i\in A]} .
$$

We recover $z$ itself as a word. The [last step](EvenStars.md) will identify its image $z^x$. The [next argument](Lines.md) recovers this rule on all 52 flags. A [separate consequence](MixedProbe.md) rules out counterexamples obtained by changing basis in the reference solution.

## 2. The circle

By [the even-word argument](StarRecovery.md#2-why-incidence-calculations-apply), we can calculate with formal switches. Each $d_i$ is a four-node $D_4$ inversion. It squares to one and commutes with every point pair avoiding $i$. Thus

$$
 q_i=d_i p_{i,j}d_i p_{i,j}
$$

is independent of $j\ne i$, since $p_{i,j}p_{i,k}=p_{j,k}$ commutes with $d_i$ and $p_{i,j}$. Our one comparison says $q_a=q_b$. Transporting by $U$ gives the equality at every step of size $b-a$. As thirteen is prime and the step is nonzero, these steps reach the whole circle. Thus every $q_i$ is the same $q$, fixed by rotation.

**Why the old product suffices.** Since $U^{13}=1$, we have $(d_1 U)^{13}=d_1d_2\cdots d_{12}d_0$. Take $p=P_1P_2=p_1p_2$. This pair commutes with the last eleven factors. If the product is one, or even if it just commutes with $p$, then $d_1d_2$ commutes with $p$. Equivalently $d_1 p d_1=d_2 p d_2$. This is the only use of the product in the argument leading to $q=z$.

For any point pair, calculate $q$ at an index outside the pair. This shows $q$ commutes with every point pair. Conjugation by $p_{i,j}$ or $d_i$ inverts $q$, so $q^2=1$ and $q$ commutes with every $d_i$.

Write $t=z^x$, $v=z^{x^{-1}}$ and $c=ztv$. The [three-sign calculation](RowSigns.md#2-count-three-signs-at-once) proves that $z,t,v$ commute. The product $p_3p_9$ fixes all three by conjugation. Thus $g=x p_3p_9$ cycles them, and $d_1=g^3$ commutes with them. Rotation gives $[d_i,z]=1$. Also $[d_1,s_1]=1$, hence $[d_i,s_i]=1$. Conjugating $q_i$ by $s_i$ inserts two factors $z$, which cancel. We conclude that $q$ commutes with **all** the given bit operations.

On $E$ this means $q$ preserves the symmetric space and acts by a sign on every short symbol. Indeed the short symbols have distinct nontrivial bit characters, given by the nondegenerate binary commutator pairing. On $T$ we have $q=I\otimes B$ for a 24-dimensional involution $B$. The bit phases separate the spin indices and translations identify all their multiplicity spaces. Rotation gives $BR=RB$ for the coordinate rotation $R$.

## 3. Twelve missing partners force the plus sign on E

Record a point character as the integer with bit $i-1$ equal to one if $p_i$ is negative, for $1\le i\le12$. If $q$ has any negative space in $E$, **every** point character occurs there. Indeed on that space $d_i$ changes precisely bit $i-1$, for $i=1,\ldots,12$.

Use the cubes of [RowSigns §2](RowSigns.md#2-count-three-signs-at-once). The three signs $s_1,s_3,s_9$ and the affine pairs $p_f p_g$ read a block index $d$ modulo the all-ones codeword. Flipping the three infinity bits gives a cube. A vertex is regular if the even part $E_d$ has dimension 24. If a cube has a regular vertex of each parity then $c=1$ on that cube. This follows by counting joint sign spaces, with no use of a form.

On such a cube $d_1$ preserves all three infinity signs. In fact $s_1$ commutes with $g$, while $s_3,s_9$ each send $g$ to $gz$. Cubing gives $d_1 c$ in the latter cases. The cube is preserved since $d_1$ commutes with the affine pairs.

There are exactly twelve short symbols of character 2167. If one is negative for $q$, the same holds after any rotation. At each of the following turns all twelve lie on cubes of the stated kind. Each needs a partner with the first bit changed and all three infinity signs retained, because $d_1$ is invertible. We only ask that a partner exist somewhere in $E$. All target characters are nonzero, so the symmetric summand cannot help.

| Turns by $U$ | Character | Required partner | Symbols lacking one |
|---:|---:|---:|:---|
| 0 | 2167 | 2166 | 5, 9, 10 |
| 1 | 3012 | 3013 | 0, 2, 7, 8 |
| 3 | 753 | 752 | 1, 2, 3, 4, 5, 6, 7, 11 |

Number the original twelve starting at zero in [the short-label order](fromflag.py). The last column covers all twelve. This is the first certificate in [calculated_sign.py](calculated_sign.py). It proves $q|_E=I$.

## 4. Eight commuting signs on one cube

Take any cube with $c=1$ and write $S_d$ for the negative space of $t$ in $E_d$, and $H_d,J_d$ for the positive and negative spaces in $T_d$. The signs give three 24-spaces,

$$
S_d\xrightarrow{x}H_d\xrightarrow{x}J_d\xrightarrow{x}S_d.
$$

Identify the eight $H_d$ by the commuting translations $p_1,p_3,p_9$. Give $J_d$ the corresponding basis via $p_{12}$, which interchanges $H_d,J_d$. Give $S_d$ the basis from $H_dx^{-1}$. Write $K_d$ for the involution $p_{12}$ on $S_d$ in these bases. As $p_{12}$ inverts $x$, the maps in the displayed cycle are $I,K_d,K_d$ in that order.

Write $d+i$ for flipping the infinity bit $i$. On $S_d$ the point operator $p_i$ preserves the index and the signs. On $H_d,J_d$ it just flips the index. Following $(p_i x)^3$ from $S_d$ gives

$$
p_i|_{S_d} K_{d+i}K_d=I,\qquad p_i|_{S_d}=K_d K_{d+i}.
$$

As $p_i$ is an involution, adjacent $K$ commute. As the $p_i$ commute, so do any two neighbors of a vertex. Thus the four matrices on a face commute.

Following $(x p_3 p_9)^3$ shows that $d_1$ acts on all three spaces at $d$ by

$$
F_d=K_d K_{d+3} K_{d+9}K_{d+3+9}.
$$

For example on $S_d$ the first two steps through the tensor visit $H_{d+3+9}$ and $J_d$. The return contributes $K_d$ and the final two point operations contribute $K_{d+3}K_{d+9}$. The same formula on $H_d,J_d$ follows since $d_1$ commutes with $x$.

On $S_d$ the result of §3 gives $[F_d,K_d K_{d+1}]=1$. All but one required commutation are known. Cancelling them gives $[K_{d+3+9},K_{d+1}]=1$. Varying $d$ gives every opposite pair. Now **all eight matrices commute**.

On $H_d$ and $J_d$ the commutator $q$ acts by $F_d F_{d+1}$, the product over the whole cube. Its positive dimension on either space is $\dim\ker(B-I)$, since $T_d$ carries two copies of $B$ and $p_{12}$ identifies the two restrictions of $q$.

## 5. Zero or eight

Use the cube based at 122. Number its vertices by the three bits for $1,3,9$ in increasing significance. In the original codeword indices these flips add $1,4,256$ by exclusive or.

| Vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Block | 122 | 123 | 126 | 127 | 378 | 379 | 382 | 383 |
| Dimension of $E_d$ | 88 | 24 | 24 | 88 | 88 | 24 | 24 | 24 |

A simultaneous eigenbasis gives 24 strings of eight bits, with a one for each negative $K$. A string $u$ at vertex $j$ gives the four signs

$$
 (u_j,u_{j\oplus1},u_{j\oplus2},u_{j\oplus4})
$$

of $p_{12},p_{12}p_1,p_{12}p_3,p_{12}p_9$ on $S_d$. At the five regular vertices $S_d=E_d$, so the counts of these four-bit readings are known exactly. At the other three vertices use only the requirement that a reading occur in $E_d$.

Here is the second certificate in [calculated_sign.py](calculated_sign.py).

1. Discard each of the 256 strings having a forbidden reading at any vertex. Exactly 54 remain.
2. Choose a reading still required at a regular vertex. Try each remaining string with this reading whose five regular counts are all positive. Subtract one from each of those counts and repeat, allowing repetitions. At zero counts return zero. On the way back add one for each even string and keep the union of possible totals.
3. The result is $\{0,8\}$. Every completion must use one of the tried strings, so this recursion is exhaustive. Choosing a reading with the fewest options takes just 76 distinct count vectors.

Even strings give positive eigenvalues of the product. Thus $\dim\ker(B-I)$ is zero or eight. This space is invariant under $R$. The coordinate rotation has order thirteen and $I+R+\cdots+R^{12}=0$, checked directly. It has no fixed vector over the ternary field. Every nontrivial irreducible constituent has dimension three, since three has order three modulo thirteen. The dimension must be a multiple of three. Only zero remains.

Consequently $q|_T=-I$. Together with §3 this gives $q=z$.

The calculation uses only the supplied labels and rotation. It never instantiates an unknown $x$. Run it from this directory with Python 3.10 or later and NumPy.

~~~sh
python3 -B calculated_sign.py
~~~
