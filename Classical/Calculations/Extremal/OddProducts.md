# What can a sign twist change?

*AI-generated classical argument for review · 15 December 2026*

Suppose a positive real table has a sign symmetry. The **pairwise inner products of the products of negative vectors** determine its entire multiplication. This works even if we discard the positive eigenspace, including its product, and know nothing of a Leech model. We also exclude changing signs simultaneously across a binary grading with at most 32 labels as a way of lowering the maximum below four. The exclusion extends to 64 labels if for each nonidentity character sign the primary projections of the squares of an orthonormal negative basis sum to zero.

These results leave the existence of a sign open. Neither provides an alternative table with $M<4$.

## 1. Data and prior inputs

Use precisely the algebra and four ordered trace identities of [Two energies, §§1–2](../../Papers/TwoEnergies.md). Write $P=\omega^\perp$, $N=\dim P=196883$, $x*y=\operatorname{proj}_P(xy)$, $F_x y=x*y$, $f(x,y,z)=(x*y,z)$ and $A=13858/3$. All products with a star are projected. Restoring the energy direction adds $(x,y)\omega/6$ to the product.

We recall the specific consequences used. In Frobenius norm the map $F:x\mapsto F_x$ is traceless with $F^*F=A I$. On symmetric matrices put $K(H)=\sum_i F_i H F_i$ in any orthonormal primary basis. Then
$$
K(I)=AI,\quad KF_x=899 F_x,\quad
K|_{(\mathbb R I+F(P))^\perp}\text{ has spectrum in }\{-7/3,155/3\}.
$$
Here the complement is inside the symmetric matrices. These follow directly from the four traces, as in [Rank identity, Recovering the two traces](../../AxisMoments/RankIdentity.md). With $k=74/3$, $c=(899-k)/A$ this says
$$
 K(H)=kH+(A-k)\frac{\operatorname{tr}H}N I+cF_{F^*H}+E(H),
 \qquad \|E\|_{\rm op}\le27. \tag{1}
$$
The error vanishes on $I,F(P)$ and has image orthogonal to them.

We use the [sign rank argument](../../Notes/SignRank.md) and its [mean refinement](../../Notes/SignBias.md). These are earlier proof proposals, including the derivation of the repeated fifth trace from the four laws cited in Two energies. For an orthogonal product symmetry of order two let $W$ be its negative space and $D$ its fixed space in $P$. Write $Q$ for projection onto $W$, $r=\dim W$, $s=F^*Q$. The alternatives are

* $r=96256$, $s/r=v/\sqrt{564}$ for a unit primary axis direction $v$, with $\sqrt{564}F_v$ scalar one on $W$ and eigenvalues $-2,22$ on $D\cap v^\perp$.
* $97328\le r\le98491$ and $\|s\|/r<1/120$. In §2 the weaker $0.016$ suffices.

We refer to [the sharp bound](../../Notes/SharpSign.md) for $M\le4$ and to Sign rank §2 for $\|x*x\|\le92/\sqrt{564}<4$ on primary unit vectors.

## 2. Recovering everything from the negative space

**Theorem.** On the Euclidean space $W$ retain just the ordered tensor
$$
   G(u,v,w,z)=(u*v,w*z).
$$
An isometry to a subspace of another four-law table preserving $G$ extends uniquely to an isometric algebra isomorphism if the target subspace has zero restricted primary cubic. In particular this holds for comparisons between two negative spaces. The prescribed data include all pairings, without symmetrizing the four slots.

**Lower bound for the action.** Put $R_x=F_x|_W$ for $x\in D$. Then
$$
  \|R_x\|^2\ \ge\ (512/3)\|x\|^2. \tag{2}
$$
Indeed for a unit $x\in D$, set $X=F_x$, $b=\|R_x\|^2$. Only off-diagonal slices enter the cross term between the two diagonal blocks of $X$. Thus
$$
\begin{aligned}
\langle QX,K((I-Q)X)\rangle
&=\tfrac12\sum_{w\in\mathcal B_W}\operatorname{tr}(F_w X F_w X)\\
&=(496/3)b-58(s,x*x)+(20/3)r.
\end{aligned}
$$
Here $\mathcal B_W$ is an orthonormal basis. The alternating order in the fourth trace matters. Subtract from $899b$ and use $K\ge -7I/3$ on the symmetric matrix $QX$ to obtain
$$
    736b\ \ge\ (20/3)r-58(s,x*x). \tag{3}
$$
In the second sign alternative this gives $b>390$. In the axis alternative apply (3) on $v^\perp$ with $(s,x*x)\le22r/564$. This gives more than $512/3$. On $v$ the answer is $r/564=512/3$, and cross terms vanish since $\operatorname{tr}R_x=(s,x)$.

Consequently $W*W$ spans $D$ by duality. The Gram data identify these products isometrically with their counterparts in the target. The target products lie in the target orthogonal complement by the zero cubic and span it by dimension. Extend the given map by this forced identification, then pull back the new cubic to $P$. In the new table each $w\in W$ has the old slice on columns $W$. In the old table this is an off-diagonal slice and its columns on $W$ have squared norm $A\|w\|^2/2$. Symmetry fixes the transpose block. The second trace now leaves zero norm for the remaining block. Hence every entire slice at $W$ is unchanged.

**No freedom on $D^3$.** Write $g=f+h$ for the second cubic, $H_x$ for the slices of $h$. Thus $h$ is supported in $D^3$. The third traces at $x,w,z$ with $w,z\in W$ give
$$
 0=\operatorname{tr}(H_xF_wF_z)=(w,K(H_x)z).
$$
By tracelessness, (1), $QH_xQ=0$ and (2), for $d_x=F^*H_x\in D$,
$$
 c^2(512/3)\|d_x\|^2\ \le\ 729\|H_x\|^2. \tag{4}
$$

For clarity the opposing estimate from [First orbit, Tetrahedron estimate](../../Notes/FirstOrbit.md) needs no optimal alignment. Put $J_{ij}=(H_i,H_j)$, $L_{ij}=(H_i,F_j)$ and $Z=(L-L^t)/2$. Equal second traces give $L=-J/2+Z$. For $T$ the complete tetrahedron contraction, the third traces give
$$
899\|h\|^2=\tfrac32[T(h,h,f,f)+T(h,h,g,g)]-\tfrac12T(h,h,h,h).
$$
This is the cubic difference identity after contraction with $h$. Each mixed term is at most $(155/3)\|h\|^2+(899-155/3)\|L\|^2/A$ by projection onto the corresponding slice space. Indeed $\|L+J\|=\|L\|$. The pure term is at least $-\|J\|^2/2$ by squaring the sum of the three pairings of $\sum_i H_i\otimes H_i$. Hence
$$
 744\|h\|^2\le(93/169)\|L\|^2+\|J\|^2/4
 \le(262/169)\|L\|^2 .
$$
Since $\sum_i\|d_i\|^2=\|L\|^2$, (4) implies $h=0$. In fact any lower bound in (2) strictly above
$$
    \frac{729\cdot262}{744\cdot169\,c^2}
    =\frac{9043405137}{213283999}<43
$$
would suffice. This proves the theorem.

**What this excludes.** No simultaneous change of arbitrarily many coefficients inside a sign-fixed algebra can keep the products of negative inputs. Even rotating all those product outputs together gives only a change of coordinates. The earlier [third trace reconstruction](../../Notes/ThirdTrace.md) instead supplied specific Leech actions and recovered the mixed products. Here we may discard every product internal to the fixed algebra. As a group consequence the centralizer of the sign in the isometric automorphism group restricts isomorphically to the orthogonal stabilizer of $G$ on $W$.

## 3. Simultaneous changes of signs in a binary grading

Let $P=\bigoplus_{a\in V}P_a$ be an orthogonal grading over a binary vector space $V$ of size $m$. Assume the labels present span $V$, passing to their span if necessary. A normalized scalar twist multiplies $f$ on each triple of distinct nonzero labels $a,b,a+b$ by one independent sign. It keeps all triples involving label zero. We impose no cocycle condition. Every such twist preserves the first two laws, since the two slices in a nonzero second pairing have the same grade, and the signs cancel.

**Theorem.** For $m\le32$ no such twist of a four-law table with $M=4$ can produce a four-law table with $M<4$. More precisely, either a character sign has rank 96256 on its negative space, forcing an axis in any four-law twist, or every twist passing even the third trace comes from changing the signs of whole homogeneous spaces. The latter conclusion also holds at $m=64$ if each nonidentity character sign has $s=0$ in the original table.

**Why several switches need a separate test.** Changes confined to a proper hyperplane of labels fall under §2, using its defining character. At rank four take two complementary binary planes and flip their two triples. Their support spans the whole group. Even after changes of signs of whole spaces this example cannot be confined to any hyperplane. The calculation below detects it.

**The local obstruction.** On each three-dimensional subspace the seven nonzero points have seven lines, each a triple as above. The sign changes induced on the lines by changing point signs form a group of order 16. Indeed the kernel consists of the eight linear characters. Each nontrivial line change in this group affects at least three lines. One can check this directly on the seven point toggles, or use the enumeration in [verify.py](verify.py). Thus the 128 assignments reduce uniquely to no flip or one flipped line. This also proves the assertion about complementary planes. Any three-space through either of the two flipped lines contains exactly that one flipped line. A twist supported in a hyperplane, restricted to a three-space outside that hyperplane, can only have a flipped line in the hyperplane.

If every restriction has no flip up to point signs, the sign $\epsilon(a,b)$ of each triple, extended by $+1$ at zero or equal labels, satisfies
$$
 \epsilon(a,b)\epsilon(a+b,d)=\epsilon(b,d)\epsilon(a,b+d).
$$
The test involves just three generators. In rank at most two the point signs suffice directly. The resulting multiplication $(u,a)(v,b)=(uv\epsilon(a,b),a+b)$ on $\{\pm1\}\times V$ is abelian of exponent two, hence splits by lifting a binary basis. This gives global point signs.

Contract four copies of $f$ on a tetrahedron. The total is $899AN$ by the second and third traces. A labeling has zero sum at each vertex, so lives in dimension at most three, and point signs disappear. At dimension three it uses six different nonzero labels with a single omitted point. For example the six edge labels in order $01,02,03,12,13,23$ are
$$
 (a,b,a+b,d,a+d,b+d)
$$
for an ordered independent triple. There are 24 assignments per omitted point, all equivalent under vertex permutations. The action is free since the labels are distinct, and there are $7\cdot6\cdot4=168$ assignments, equally distributed. A single flipped line affects exactly the assignments omitting a point outside it. The four vertex triples are precisely the four lines avoiding the omitted point.

Fix that line $\{a,b,a+b\}$ and a three-space $U$ containing it. Set $I=\{b,a+b\}$ and $J=U\setminus\langle a,b\rangle$, of sizes two and four. Use $\Pi_S$ for projection onto the sum of the grades in $S$. For $x\in P_a$ put $H_S(x)=\Pi_S F_x$, symmetric because $S+a=S$. The affected tetrahedra in $U$ have total contraction equal to twelve times
$$
 T_U=\sum_{x\in\mathcal B_a}\langle H_I(x),K(H_J(x))\rangle,
$$
where $\mathcal B_a$ is an orthonormal basis of $P_a$. Indeed this pins edge $01$ to $a$, the two other edges at vertex 0 to $I$ and those at vertex 1 to $J$. Each of the four affected omitted points occurs twice. This argument sums over the full multiplicity spaces.

**Positivity from the ordered fourth law.** Exclude character signs of rank 96256. Such a rank is preserved in the twist and would force an axis in the new table if it passed the laws. For each nontrivial binary character the trace on $P$ now lies in $[-99,2227]$ by §1. Character inversion on any of the three affine sets $\{a\},I,J$ gives, writing $n_S=\operatorname{rank}\Pi_S$,
$$
 \left|n_S-\frac{N\,|S|}{m}\right|\le1164,\qquad \|F^*\Pi_S\|\le S_0=1642.
$$
These cosets avoid zero, so the Fourier coefficients have absolute sum one and sum zero, with coefficient $|S|/m$ at the identity. Center the nonidentity traces at 1064, with radius 1163. For the second bound $F^*$ applied to a character sign equals $-2s$, of norm less than $2\cdot98491/120$. If all $s=0$, take $S_0=0$.

Let $B_S=H_S^*H_S$ as an operator on $P_a$. It is the compression of $K(\Pi_S)$ by symmetry of the cubic. Also $F^*H_S(x)=B_S x$ by grading. Since the two blocks are disjoint and traceless, (1) yields
$$
 T_U\ge c\,\operatorname{tr}(B_I B_J)-27\sqrt{\operatorname{tr}B_I\operatorname{tr}B_J}. \tag{5}
$$
Write $d=\dim P_a$ and $B_S=\mu_S I_{P_a}+D_S$, $\mu_S=(A-k)n_S/N$. Again (1) gives
$$
 |\operatorname{tr}D_S|/d\le27\sqrt{n_S/d}+cS_0^2/d,\qquad
 \|D_S\|^2/d\le(729n_S+c^2 A S_0^2)/d.
$$
The first inequality pairs with $\Pi_{\{a\}}$. The second uses the orthogonality of the slice and error before compression.

For reproducibility let $l_t,u_t$ bound $\mu_S$ from below and above at $t=|S|$. Let $e_t,f_t$ bound respectively $|\operatorname{tr}D_S|/d$ and $\|D_S\|/\sqrt d$ by the preceding estimates using the largest allowed $n_S$ and smallest $d$. Since $l_t>e_t$, (5) divided by $d$ is bounded below by
$$
 c(l_2 l_4-l_4 e_2-l_2 e_4-f_2 f_4)
 -27\sqrt{(u_2+e_2)(u_4+e_4)}.
$$
The exact check rounds square roots upward and gives the following lower bounds.

| Labels | $S_0$ | Lower bound |
|---:|---:|---:|
| 8 | 1642 | 388215 |
| 16 | 1642 | 53271 |
| 32 | 0 | 5484 |

For $m\le16$ the weaker bound $0.016$ of Sign rank already suffices. The identity character has $F^*I=0$, so only $1-|S|/m$ of the absolute sum contributes. We may use $2\cdot98491\cdot0.016\cdot15/16<2955$ for $S_0$. The corresponding lower bounds are 347456 and 1026.

## 4. Using all three points of a flipped line

Each point of the line $L=\{a,b,a+b\}$ can play the role of the pinned label $a$ in §3. The count of two assignments per affected omitted point works for all three choices, so all give exactly the same $T_U$. Summing their estimates lets us use one bound on the error across the three disjoint blocks.

Write $D=n_L$, $\alpha=(A-k)/N$, $s_S=F^*\Pi_S$ and abbreviate singletons by subscripts. On the direct sum of the three spaces $P_a$ form the block matrices
$$
 B=\bigoplus_{a\in L} B_{L\setminus\{a\}}(a),\qquad
 C=\bigoplus_{a\in L} B_J(a),\qquad
 b=\operatorname{tr}B/D,\quad q=\operatorname{tr}C/D .
$$
Here $(a)$ indicates the point used in §3. Put $u=\|B-bI\|/\sqrt D$ and $v=\|C-qI\|/\sqrt D$. Summing (5), applying Cauchy–Schwarz to the three square roots, and then centering both matrices gives
$$
 \frac{3T_U}{D}\ge c(bq-uv)-27\sqrt{bq}. \tag{6}
$$

**Thirty-two labels.** Set $S_0=1642$ using the mean refinement in §1. For a character $\chi$ let $G_\chi$ act as $\chi(a)$ on $P_a$. Orthogonality of characters yields
$$
 \sum_{a\in V}\|s_a\|^2=\frac1m\sum_\chi\|F^*G_\chi\|^2\le S_0^2.
$$
The normalized Fourier coefficients of the indicator of $L$ are $3/m$ on characters trivial on the plane spanned by $L$, and $-1/m$ elsewhere. Their absolute sum is $3/2$, their sum zero. The same centered trace bound as in §3 now gives
$$
 D\ge 3N/32-\tfrac32\cdot1164>16711,\qquad \|s_L\|\le\tfrac32 S_0.
$$
For each set $T$ put $R_T=cF_{s_T}+E(\Pi_T)$. The orthogonality in (1) gives
$$
 \|R_T\|^2\le729 n_T+c^2 A\|s_T\|^2 .
$$
For $T=L\setminus\{a\}$ or $J$, the corresponding block is $\alpha n_T I_{P_a}$ plus the compression of $R_T$ to $P_a$.

The following bounds use the trace of the **sum** of the three blocks.
$$
 \begin{aligned}
 b&\ge\alpha(2N/32-1164)-27\sqrt2-c S_0^2/D>191,\\
 q&\ge\alpha(4N/32-1164)-27\sqrt{n_J/D}-\tfrac32 c S_0^2/D>467 .
 \end{aligned}
$$
Indeed the three slice pairings in the first line sum to $\|s_L\|^2-\sum_{a\in L}\|s_a\|^2$. The three error pairings cost at most $27\sum_{a\in L}\sqrt{n_a(D-n_a)}\le27\sqrt2 D$. In the second line the slice pairing is $(s_L,s_J)$ and the error pairing is $\langle\Pi_L,E(\Pi_J)\rangle$.

Centering at the actual mean minimizes Frobenius distance to a scalar. Comparing instead with $\alpha(D-N/32)I$ for $B$ and $\alpha n_J I$ for $C$ gives
$$
 u\le1164\alpha+\sqrt{2(729+c^2 A S_0^2/D)}<262,\qquad
 v\le\sqrt{(729 n_J+c^2 A S_0^2)/D}<167 .
$$
For the first bound, the scalar in each block differs from the comparison scalar by at most $1164\alpha$. The remaining block is the compression of the sum of two $R_i$. Squaring and summing over $a\in L$ costs at most
$$
 2\sum_{i\in L}\sum_{a\in L\setminus\{i\}}\|\Pi_a R_i\Pi_a\|^2
 \le2\sum_{i\in L}\|R_i\|^2 .
$$
This uses disjoint compressions for each fixed $i$. For $C$ the same disjointness bounds the sum of squares by $\|R_J\|^2$. These estimates use $n_J\le4N/32+1164$. Since $cz-27\sqrt z$ increases for $z\ge191\cdot467$, (6) gives $3T_U/D>500$.

**Sixty-four labels with zero means.** Here we need one further input from [Sign rank, §5](../../Notes/SignRank.md). When $s=0$, the two multiplicity conditions leave only ranks 97740 and 98304. Thus the nonidentity traces are 1403 and 275, with center 839 and radius 564. All $s_T$ vanish by Fourier inversion. For each affine set of §3 with $\tau=|T|/64$ we have
$$
 |n_T-N\tau|\le564(1-\tau)+839\tau=564+275\tau.
$$
For the line use its absolute sum $3/2$, obtaining $D\ge3N/64-\tfrac32\cdot564-275\cdot3/64=8370$. The preceding bounds now give
$$
 \begin{aligned}
 b&\ge\alpha(2N/64-564-275\cdot2/64)-27\sqrt2>92,\\
 u&\le(564+275/64)\alpha+27\sqrt2<52,\\
 q_0&=\alpha n_J>273,\qquad
 (q-q_0)^2+v^2=\|C-q_0 I\|^2/D\le729 n_J/D<34^2.
 \end{aligned}
$$
The last line keeps the tradeoff between loss in the mean and variance. In (6) use $27\sqrt z\le 9z/100+2025$, the tangent bound at $z=150^2$. Since $q>0$, putting $p=92(c-9/100)>0$ gives
$$
 \frac{3T_U}{D}\ge pq-52c v-2025
 \ge273p-2025-34\sqrt{p^2+(52c)^2}>11 .
$$
The second inequality is Cauchy–Schwarz in the two variables $q-q_0,v$.

Thus throughout the stated ranges, each defective three-space decreases the total tetrahedron contraction by $24T_U>0$. None can cancel another. The third law cannot hold after any such change. This completes the theorem.

## 5. Limits and next test

Run `python3 -B verify.py` in this directory. The script checks all local binary sign assignments, the counts for each pinned point and the displayed bounds with rational arithmetic. For comparison the single-point estimate of §3 has floor $-30028$ at 32 labels with $S_0=1642$ and $-7153$ at 64 labels with $S_0=0$. The joint estimate of §4 proves positivity in both cases. The tests leave open 64 labels with nonzero means and larger gradings.

For arbitrary block changes, §2 leaves the first genuine freedom in the **ordered Gram tensor on the negative space**, up to isometry. Showing that its allowed values force an axis is open. Nothing here implies that a sign has to exist. These arguments are finite-dimensional and await independent review.

[Research plan and checks](README.md) · [Licenses and reuse](../../../LICENSING.md)
