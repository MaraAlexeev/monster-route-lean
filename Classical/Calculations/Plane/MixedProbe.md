# Which changes of basis can alter the sign?

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Flag construction](FromFlag.md) · [Three tests](ThreeTests.md) · [Short symbols](ShortMixing.md) · [Finite checks](mixed_probe.py)

**Claim.** Let $X$ be the reference triality, $U$ the rotation and $p_i,s_i$ the given point pairs and stars. Let $G$ be any invertible ternary matrix commuting with $U$ and all $p_i$. If $x=G^{-1}XG$ commutes with $s_1,s_3,s_9$, then $G$ commutes with every given star.

Thus even a change of basis allowed to mix all summands cannot break the three tests. This gives a separate check in the conjugate case without using [the later argument on $E$](EvenStars.md). This includes mixing symmetric and short coordinates. The claim does not require $G$ to be an isometry or $x$ to fix the diagonal units.

In particular $z^x=w$ and $z^{x^{-1}}=zw$, with $w=\widehat T_\Omega$. The given row operations commute with $w$ by their action on the singleton, sum and difference spaces. The point and line equations and the product of the thirteen calculated stars are already preserved by simultaneous conjugation fixing the point pairs and rotation. The claim gives more here. Each calculated star is individually unchanged.

## Why the change of basis preserves the split

The local powers, line comparisons and ordered product hold for the reference action and survive conjugation by $G$. The product gives the one-pair comparison. The assumed three commutations give the remaining hypotheses of [the commutator calculation](CalculatedSign.md), which needs only invertibility. For the reference action $[d_1(X),p_1]=[s_1,p_1]=z$. For the new action the same word gives $z$. But the second evaluation is $G^{-1}zG$. Hence $G$ commutes with $z$, even when we allow arbitrary changes of basis across the original split.

## 1. Compare the two sets of stars

Use right actions $g^h=h^{-1}gh$ and indices modulo thirteen. Write $I=\{1,3,9\}$, $D=\{0\}\cup I$, $X_j=U^{-j}XU^j$ and

$$
b_i=G s_i G^{-1},\qquad h_i=b_i s_i.
$$

Both star lists rotate by decreasing the index. The commutators of $b_i$ with the point pairs are the same powers of $z$ as those of $s_i$, since $G$ commutes with $z$. Thus $h_i$ commutes with all point pairs. Both $b_i$ and $s_i$ commute with $X$ for $i\in I$, so $h_0$ commutes with $X_j$ for $j\in I$.

For the **reference** $X$, the four words $(p_a X p_b p_c)^3$ give $s_i$, where $a<b<c$ are the other members of $D$. The checker verifies these on the local blocks. Rotation expresses all stars on $D-j$ using just point pairs and $X_j$. The three lines $D-j$ for $j\in I$ cover exactly the ten indices outside $I$. Consequently

$$
[h_i,s_k]=1 \quad\text{if } k\notin i+I.
$$

In particular $h_0$ commutes with $s_0$, and it commutes with $b_i$ for $i\in I$. Indeed $h_i$ commutes with $s_0$ since $-i\notin I$, hence $b_i=h_i s_i$ does too, and all $b_i$ commute. For $k=2,5,6$, neither $k$ nor $-k$ belongs to $I$. Expanding $h_0,h_{-k}$ and commuting each factor past the two opposite factors gives

$$
[h_0,h_{-k}]=1.
$$

## 2. One tensor restriction has just five free entries

On $T$ the joint characters of the point pairs have multiplicity 24. Label them by thirteen bits $\xi$ modulo simultaneous complementation, with $p_i$ acting by $(-1)^{\xi_i+\xi_0}$. The affine point pairs are diagonal in the original spin basis and taking sums and differences in the three infinity bits diagonalizes the remaining pairs. The star $s_i$ flips just bit $i$ of the character and acts as the identity on the 24-coordinate factor.

In this basis $h_0$ acts by a matrix on each character. The matrices agree whenever the readings on $I$ agree up to complementation, because $h_0$ commutes with all $s_i$ outside $I$. Let $A$ be its matrix at the trivial character. Thus $A$ also applies whenever the three bits of $I$ are equal.

For $j\in I$ bring $h_0$ into the frame of $X_j$. The operator $U^j h_0 U^{-j}$ commutes with $X$. Its matrix when the bits on $I+j$ are equal is $R^j A R^{-j}$, where $R$ is the coordinate rotation. Indeed $U$ sends $\xi$ to the character with entries $\xi_{i+1}$, and the scalar spin factors cancel. The three positions $I+j$ are all affine. Thus this same matrix acts on both $M_d$ and $N_d$ whenever the coefficient bits of $d$ on $I+j$ are equal. Taking sums and differences on infinity bits or replacing $d$ by $d+\Omega$ preserves that condition.

Triality takes $M_d$ to $N_d$ by the coordinate sign matrix $E_d$ up to a scalar. Consequently $R^j A R^{-j}$ commutes with every such $E_d$. Its entries can join only positions with identical signs on these 1,024 codewords. The only repeated pattern is the triple of point positions listed in the table.

| $j$ | Positions allowed to mix | Dimension for $A$ after this and preceding tests |
|---:|---|---:|
| 1 | $P_2,P_4,P_{10}$ | 30 |
| 3 | $P_4,P_6,P_{12}$ | 6 |
| 9 | $P_5,P_{10},P_{12}$ | 5 |

For reproducibility, each test space is spanned by the outer products of rows $a,b$ of $R^j$ with $a=b$ or both in its triple. Intersect these row spaces after flattening each outer product to length 576.

The trivial character is fixed by rotation. On it the commutations at the end of §1 give

$$
[A,R^{-k} A R^k]=1 \qquad(k=2,5,6).
$$

Here the test is equality of the two matrix products. Of all $3^5=243$ candidates, only the three scalars pass. Invertibility excludes zero.

The same scalar acts on every tensor character. To see this, start at the trivial character and use $s_i$ outside $I$ and $b_i$ inside $I$. Each flips its specified bit by the point commutators, and each commutes with $h_0$. They reach all the characters. Rotation gives this scalar for every $h_i$ on $T$. Since $\prod b_i=\prod s_i=1$ and thirteen is odd, the scalar is $+1$.

## 3. One pass through the octads reaches all singletons

Write $W$ for the original singleton space. Since $h_0$ fixes $T$ pointwise and commutes with $X_j$ for $j\in I$, it fixes $WU^j$ pointwise for each of these $j$. Indeed $X_j$ takes $WU^j$ into $T$. Rotation permutes the short symbols up to sign, giving 84,480 known fixed symbols.

Use an octad block in any of the three rotated bases. Each known fixed row has fixed image under the corresponding $X_j$. Subtract the terms in known positions, then project onto one joint point character by multiplying the projections $(1\pm p_i)/2$. These operations keep the vector fixed by $h_0$. Thus if the resulting row span contains a coordinate vector, that symbol is fixed as well. This reasoning never assumes that $h_0$ preserves the block or even the short summand. Row and column signs of the rotated Walsh matrix do not change which coordinate vectors are in the span.

The checker uses just the initial known positions in each block, with ternary row reduction for each point character.

| Unresolved symbols | Initially | After one pass |
|---|---:|---:|
| All short symbols | 13,800 | 1,704 |
| In $W$ | 6,144 | 0 |

So $h_0$ fixes $W$ pointwise. For $i\in I$ the same holds for $h_i$ by rotating the initial assertion about $WU^i$. On $W$ all four $b_i$ for $i\in D$ therefore agree with $s_i$, since $s_i$ preserves $W$ and $b_i=h_i s_i$.

## 4. Return to the given stars

The product of the four $s_i$ on $D$ is $zw$. Its negative space inside $E$ is exactly $W$. The conjugate product $GzwG^{-1}$ also negates $W$ by §3. Hence $WG=W$. If $G$ is an isometry this also preserves the orthogonal complement of $W$ in $E$. For a general invertible $G$ apply the same argument to $(G^*)^{-1}$, where $*$ is adjoint for the given form. Inverse adjoint is a group automorphism fixing all reference isometries, so the hypotheses still hold. This gives preservation of the same complement by $G$.

Thus $G$ commutes with $w$ on $E$. It also commutes with $w$ on $T$ by §2 and the product formula. Rotation and $[G,z]=1$ now give commutation with every product of stars on a line $D-j$. The thirteen line indicators have binary rank twelve, so they span the even masks. Since the product of all thirteen stars is one, every star is also an even product. This proves the claim.

**Limit.** This excludes every counterexample obtained by such a simultaneous change of basis. The equations do not supply a conjugacy to the reference action.

Run `python3 -B mixed_probe.py` with NumPy, `fromflag.py` and `test_sign.py` available on the import path. The script uses the reference local star formulas and finite arithmetic. It never computes words in an unknown $x$.
