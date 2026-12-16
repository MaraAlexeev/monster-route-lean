# Recovering all 52 stars on the tensor space

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[One commutator](CalculatedSign.md) · [All thirteen lines](Lines.md) · [Finite certificate](tensor_stars.py)

On a line $M=D-j$ the anchor is $-j$, where $D=\{0,1,3,9\}$. Keep the hypotheses of [CalculatedSign](CalculatedSign.md), including the one comparison of two calculated stars. Use the conclusions and notation of [Lines](Lines.md). In particular $e_i(M)$ is the star calculated by omitting $i$ from $M$, and $t_M=z^{P_a M}$ for any $a\in M$. Write $s_i$ for the given stars and put

$$
w_M=z\prod_{i\in M}s_i.
$$

**Claim.** On the tensor space $T$, all 52 stars and all thirteen line signs have their prescribed values,

$$
e_i(M)|_T=s_i|_T\quad(i\in M),\qquad t_M|_T=w_M|_T .
$$

We first recover the three nonanchor stars per line. One block of 24 symbols then determines the remaining star. The argument uses only invertibility.

## 1. A face of a cube detects the difference

Take the marked line $D$ with anchor zero. Put $I=\{1,3,9\}$. By [Lines §1](Lines.md), $zt_D z^{x^{-1}}=1$ everywhere. Thus the eight commuting involutions $K_d$ of [CalculatedSign §4](CalculatedSign.md) exist on **every** cube. Its vertices differ by changes in the three coefficient bits of $I$. Index the vertices by three bits, with $1,3,9$ in increasing order of significance.

Recall the construction. The negative space $S_d$ of $t_D$ on $E_d$ is cycled by $x$ with the positive and negative spaces $H_d,J_d$ on $T_d$, all of dimension 24. Identify the $H_d$ by the three infinity point operations, then use $p_{12}$ to identify $J_d$ with $H_d$ and $x$ to identify $S_d$ with $H_d$. In these bases $K_d$ represents $p_{12}$ on $S_d$, and $K_{d+i}$ represents $p_{12}p_i$ there. Here $d+i$ means flipping bit $i$.

Use a simultaneous eigenbasis. An eigenvector gives a string $u$ of eight bits, one for each vertex, recording a negative sign by one. Every string has odd weight, since the product of the eight $K$ represents $[d_1,p_1]=z$ on $H_d$. For $i\in I$ the action of $e_i(D)$ on $H_d,J_d$ is the product of the four $K$ on the face through $d$ perpendicular to bit $i$. This is the same calculation as for $d_1$ in [CalculatedSign §4](CalculatedSign.md), using the other two infinity bits as the face directions.

Define $\delta_i(u)$ to be the sum modulo two over the face where bit $i$ is zero. The opposite face has the opposite parity. Since $s_i$ acts on $T_d$ by the sign of bit $i$, the discrepancy

$$
h_i(D)=e_i(D)s_i
$$

has eigenvalue $(-1)^{\delta_i(u)}$ on both tensor spaces at every vertex. In particular a zero count of strings with $\delta_i=1$ proves equality on the whole tensor cube.

## 2. Three cubes suffice

At vertex $a$ the four-bit reading is
$$
r_a(u)=(u_a,u_{a\oplus1},u_{a\oplus2},u_{a\oplus4}).
$$
These are the signs of $p_{12},p_{12}p_1,p_{12}p_3,p_{12}p_9$ on $S_d$. Count each reading in the known space $E_d$ to get $m_{a,r}$. Include the 300 symmetric coordinates in the all-zero reading at block zero.

Keep the odd strings giving an available reading at every vertex. For each retained string let $n_u$ be its multiplicity. At every regular vertex, where $E_d=S_d$, we have the exact equations
$$
\sum_{u:r_a(u)=r} n_u=m_{a,r}.
$$

Use these equations modulo 29. Test whether the augmented row
$$
\big((\delta_i(u))_u,0\big)
$$
lies in the row span of the augmented equations. When it does, $\sum_u\delta_i(u)n_u$ vanishes modulo 29. This integer counts at most 24 directions, so it is zero. This calculation concerns integer multiplicities, independent of the ternary field of the action.

The [checker](tensor_stars.py) needs only the following three cubes. The base is the coefficient index at vertex zero, with the coefficients at points $1,3,9,12$ zero. As in [CalculatedSign](CalculatedSign.md), the three flips add $1,4,256$ by exclusive or.

| Base | Regular vertices | Retained odd strings | Certified points $i$ |
|---:|:---|---:|:---|
| 98 | 4, 5, 6 | 24 | 1, 3 |
| 122 | 1, 2, 5, 6, 7 | 31 | 1, 3 |
| 248 | 2, 3, 4, 5, 7 | 31 | 3, 9 |

## 3. The three lines at a point give the same star

Write the point characters of $T$ as thirteen bits modulo simultaneous complementation, with $p_i$ reading the difference between bits $i$ and zero. Each corresponding space has dimension 24. On a cube the affine bits are specified up to simultaneous complementation. With bit zero normalized to zero we can choose either affine representative and all eight infinity readings. This gives sixteen point characters per cube. Indeed the affine point operations already read the affine part of the spin index, and the three independent infinity translations diagonalize by sums and differences.

For each $i\in I$ rotate the certificates for $i$ by $U^{i-1}$ to put the omitted point at 1. The resulting lines are the three on which 1 is a nonanchor. **Character 126 belongs to a certified cube in every one of these frames.** With bit zero normalized to zero, encode point $i>0$ by bit $i-1$ of an integer. A turn $U^j$ subtracts $j$ from the point labels. Undoing the three turns on character 126 gives labels $126,504,508$ respectively. Erasing the three infinity bits gives $122,248,248$, all certified for the required point.

Thus for two such lines $L,M$ the product $e_1(L)e_1(M)$ acts identically on at least one character space. Both factors agree with $s_1$ there, and the second is an involution. By [Lines](Lines.md) the product commutes with all point pairs and all $t_H$. The latter shift the characters by the line masks, which span the entire character space over the binary field. Hence the product acts identically on all of $T$.

By rotation denote the resulting common nonanchor star at point $i$ on $T$ by $a_i$. These thirteen involutions commute pairwise. Indeed given two points, at least one is a nonanchor on their joining line. Use that line to calculate its star and use the intersecting-star commutation in [Lines §4](Lines.md) for the other.

## 4. Three missing points and one square

For each line $L$ through 1 with 1 a nonanchor, $a_1s_1$ commutes on $T$ with

* every $s_j$ with $j$ a nonanchor on $L$,
* the operator $t_L$.

For the first assertion work in the coordinates of $L$. Its calculated nonanchor star is $(x p_b p_c)^3$ with the other two infinity points $b,c$. Conjugating the word inside the cube by the given infinity stars either leaves it fixed or inserts $z$. Cubing cancels the three inserted conjugates by $zt_D z^{x^{-1}}=1$, since $p_b p_c$ fixes all three signs. For the second assertion $a_1$ commutes with every $t_H$ by [Lines](Lines.md), and $s_1$ fixes both $z$ and the rotated copy of $x$ for $L$ by conjugation.

The $s_j$ shift character labels by singleton masks, and $t_L$ shifts them by the mask of $L$. Thus we can shift by any point of the three lines, including the anchors. These lines cover every point except $2,4,10$. Their singleton shifts span the subgroup $V$ of characters with equal bits on $2,4,10$. There are four cosets, since those three bits are read up to simultaneous complement.

Equality $a_1=s_1$ propagates throughout each coset where it holds once. The three nonzero cosets all have witnesses. The first two use base 98 for $i=1,3$ respectively, and the third is the common witness above.

| Character | Obtained from | Set bits on $2,4,10$ |
|---:|:---|:---|
| 98 | 98 unchanged | 2 |
| 4071 | 98 under $U^2$ | 2, 10 |
| 126 | 126 unchanged | 2, 4 |

**One square supplies the last coset.** The label 4 lies in $V$, and the label 6 lies outside $V$. Rotating the result from point 1 to point 2 gives agreement whenever the bits on $3,5,11$ are not all equal. This includes labels 4 and 5. Therefore the three steps
$$
4 \xrightarrow{\ 2\ } 6 \xrightarrow{\ 1\ } 7 \xrightarrow{\ 2\ } 5
$$
agree for the calculated and the given stars. The last step uses the agreement at 5 in reverse, since both maps are involutions. Hence $a_2a_1a_2=s_2s_1s_2$ on the space labelled 4. The calculated stars commute with each other and the given stars commute with each other, so this proves $a_1=s_1$ there. Translating by $V$ fills the last coset. Rotation now proves $a_i=s_i$ on $T$ for every $i$.

## 5. One block gives the anchor as well

At point zero compare the anchor star $F=e_0(D)$ with the star $G=e_0(D-1)$, calculated on a line where zero is a nonanchor. We know $G=s_0$ on $T$.

For each $j=1,3,9$, both $G$ and $s_0$ commute with the move $x^{U^j}$ on $D-j$. For $G$ this is the four-node commutation, since the anchor $-j$ is different from zero. For $s_0$ it is a given commutation after rotation. Thus $G=s_0$ also on the negative space of $t_{D-j}$ in $E$, since this move takes that space into $T$. In particular they agree on every regular block in any of these three frames.

Now look at the regular block $W_{91}$ in the original frame. Its 24 symbols all occur in those three lists. Here are their positions, starting at zero, grouped by the first turn for which the symbol taken back by $U^{-j}$ is regular.

| Turn | New positions |
|---:|:---|
| 1 | 0, 2, 8, 13, 15, 16, 17, 18, 19, 21, 22, 23 |
| 3 | 1, 3, 4, 6, 12, 20 |
| 9 | 5, 7, 9, 10, 11, 14 |

Hence $G=s_0$ on $W_{91}$. The same transfer through $x$ gives $e_i(D)=s_i$ on $W_{91}$ for $i=1,3,9$. The four calculated stars multiply to $zt_D$, negative on this block. The four given stars multiply to $zw_D$, also negative there. Thus $F=s_0$ on this block too.

It follows that $FG$ fixes $W_{91}$ pointwise. Both factors commute with $P_1D=p_1x$ in switch notation, and their product commutes with $p_1$. Hence $FG$ commutes with $x$. It fixes $H_{91}$ and $J_{91}$ pointwise and then the whole tensor cube by the three infinity translations. This includes an entire point character space. As $FG$ commutes with every $t_L$, the same transport as in §3 proves $FG=1$ on $T$.

This proves $F=s_0$ on $T$. Rotation gives all thirteen anchor stars. The line product formula now gives $t_M=w_M$ on $T$ for every line.

## 6. What this proves for the three tests

In the original frame $t_D|_T=w|_T$, so $T\cap Tx$ is the sum of the difference spaces $N_d$. Indeed on $T$ one requires $z=t_D=-1$. Each [given row operation](SignLift.md) permutes the $N_d$ by the indicated shift and signs. Hence **every individual row operation**, and in particular each of the three proposed products, preserves $T\cap Tx$.

The [next argument](EvenStars.md) determines $E\cap Ex$. It would be circular to use the reference action of $x$ on the octad blocks to identify it.

Run the checker in this directory with Python 3.10 or later and NumPy.

~~~sh
python3 -B tensor_stars.py
~~~
