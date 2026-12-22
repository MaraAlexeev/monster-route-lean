# Sixteen completions force the turn

[Illustrated statement](FourthMark.md) · [Proof without optimizing](ThirdSide.md) · [The earlier mirror theorem](TwoMirrors.md) · [Finite checks](fourth_mark.txt)

**Proposed classical theorem.** Glue three copies of the even drawing along the unordered quartets on every edge. Require a perpendicular choice of marks for every two rows supported on the same octad in different copies. Among all mutually perpendicular triples on one octad, one mark from each copy, the largest attainable minimum number of internal edges supplying a fourth perpendicular mark is 16. At equality the three drawings have a common span and admit an order-three isometry cycling them after one legal sign relabeling. The arrangement is unique up to the equivalences below.

## The drawing

Use the binary code $C$ in [The sixth tetrahedron](SixthAxis.md#from-six-tetrahedra-to-24-vertices). It is self-dual, doubly even and has minimum weight eight. Its words of weight eight, the octads, span it. Every five vertices belong to one octad. These facts about $C$ suffice below.

Write $u_i$ for the coordinate unit vectors in $\mathbb R^{24}$. The rays are the following unit vectors up to negation.

* On an edge $ij$ use $(u_i\pm u_j)/\sqrt2$.
* On an octad $O$ use $\sum_{i\in O}s_i u_i/\sqrt8$ with $s_i=\pm1$ and evenly many negative signs.

For a ray with representative $u$, use two marks

$$
v_u\pm d_u,\qquad v_u=uu^{\mathsf T}.
$$

Use the trace product on symmetric matrices. The $d_u$ form an orthonormal set perpendicular to the matrices. This specifies the 49,428-dimensional drawing. The pair of marks on a ray is unordered. They have squared norm two. The four marks at $ij$ form its *quartet*.

Use three linear isometric embeddings into any common real Euclidean space. Require equality of the three quartets at each $ij$ as sets of vectors. There is no given operation between the copies. Call them views 0, 1 and 2. When two octad rows are compared between views allow equal labels as well.

On an octad $O$ label rows by their sets of minus signs, in the six-dimensional binary group

$$
H=\{\text{even subsets of }O\}/\langle O\rangle .
$$

Write $x\cdot y=|x\cap y|\bmod 2$ and $\chi_h(x)=(-1)^{h\cdot x}$. The dot product on $H$ is nondegenerate because the radical before taking the quotient consists of the constant strings. Each edge $p$ inside $O$ gives a distinct nonzero character $\chi_p$.

## The pairings and the magnitudes

The center of a quartet is $(E_{ii}+E_{jj})/2$, with $E_{ij}$ the matrix units. These centers determine all 24 diagonal units by taking sums and differences on triangles. Thus the diagonal directions agree pointwise in the three copies.

The quartet is a regular tetrahedron. In each view the two marks over the plus ray make one pair, and those over the minus ray make the other. In that view let $a_p$ be the unit direction from the center toward the midpoint of the plus pair. In matrix coordinates it is $(E_{ij}+E_{ji})/\sqrt2$. The three possible axes are perpendicular. Two views using the same pairing give parallel axes, possibly with opposite signs.

The shared quartets span the same 852-dimensional subspace in every view. It contains every midpoint and all pair differences. All octad differences are perpendicular to it. On $O$ the midpoint in any one view is

$$
v_x=\frac18\sum_{i\in O}E_{ii}+
       \frac{\sqrt2}{8}\sum_{p\subset O}\chi_p(x)a_p ,
$$

where sums over $p$ run over edges. For two views, let $R$ be the set of edges of $O$ on which they use the same pairing. The cross product of their midpoints is

$$
c_{xy}=\frac{4+\sum_{p\in R}\epsilon_p\chi_p(x+y)}{32}
$$

for signs $\epsilon_p$. The four possible inner products of marks over $x,y$ are $c_{xy}\pm\langle d_x,d_y'\rangle$. The perpendicular-choice condition gives equality of absolute values of the two terms.

Fix $x$. Character orthogonality and Bessel's inequality give

$$
1\ \ge\ \sum_y\langle d_x,d_y'\rangle^2
=\sum_y c_{xy}^2
=\frac{64(16+|R|)}{32^2}=1+\frac{|R|}{16}.
$$

Hence $R$ is empty. This works for every octad and pair of views. Every quartet uses all three pairings. Moreover $c_{xy}=1/8$ and the cross products of differences have magnitude $1/8$. Equality in Bessel shows that the 64-dimensional blocks over $O$ are the same subspace in all three views. This proves equality of the full marked spans too.

## Why there are 28 third rows

On this common block the three sets of differences are orthonormal bases. Write $A,B,D$ for **eight times** their successive cross matrices, in the order $01,12,20$. Thus $A_{xy}=8\langle d_x^0,d_y^1\rangle$, for instance. All entries are signs and $BD=8A^{\mathsf T}$ by completeness of the middle basis.

A triple of ray labels is successful if there is a perpendicular choice of three marks. Put

$$
F(x,y,z)=A_{xy}B_{yz}D_{zx}.
$$

The sheet signs $\alpha,\beta,\gamma$ must satisfy $\alpha\beta A_{xy}=\beta\gamma B_{yz}=\gamma\alpha D_{zx}=-1$. There are two solutions if $F=-1$, none otherwise. For fixed $x,y$,

$$
\sum_z F(x,y,z)=A_{xy}(BD)_{yx}=8.
$$

Exactly 28 of the 64 choices work. Cyclically the same holds for each pair of views. This already proves there are successful triangles on every octad.

## The upper bound

Each quartet vertex has three ray signs, one in each view. The sign is $+1$ when the vertex belongs to the plus pair. Because all three pairings occur, any two signs determine the vertex and the product of the three signs is constant on the quartet. Denote the **negative** of this product by $\kappa_p$. It depends on the edge $p$, independently of the octad containing it.

An octad mark over $x$ is perpendicular to a quartet vertex on $p$ precisely when its ray sign there, $\chi_p(x)$, is opposite to the vertex's sign in that view. This follows by taking the dot product of the two underlying rows. It is independent of sheet order. Thus a common fourth mark above $p$ exists precisely when $\chi_p(x+y+z)=\kappa_p$, and then it is unique. Put

$$
t=x+y+z,\qquad S(t)=\sum_{p\subset O}\kappa_p\chi_p(t),\qquad
N(t)=14+\tfrac12 S(t).
$$

Here $N$ counts the available edges. We need its minimum over successful triples.

Let $X_h,Y_h,Z_h$ be the three operators acting diagonally by the same character $\chi_h$ in the respective bases of this block. For independent uniform $x,y,z$, expansion of the trace in the three bases gives

$$
\mathbb E[F\chi_h(t)]
=\frac{8^3}{64^3}\mathrm{tr}(X_hY_hZ_h)
=\frac{\mathrm{tr}(X_hY_hZ_h)}{512}.
$$

For example the trace is the sum of the three character factors times $\langle d_x^0,d_y^1\rangle\langle d_y^1,d_z^2\rangle\langle d_z^2,d_x^0\rangle$. For an edge $p$, the character has mean zero and $\Pr(F=-1)=7/16$. Therefore

$$
\mathbb E[N\mid F=-1]
=14-\frac{1}{14\cdot64}
 \sum_{p\subset O}\kappa_p\mathrm{tr}(X_pY_pZ_p)
\le 16.
$$

Each product is orthogonal in dimension 64. Its trace lies between $-64$ and $64$, with equality only for the corresponding scalar matrix.

If every successful triangle can be completed at least 16 ways, then **every one scores exactly 16** on each octad, and

$$
X_pY_pZ_p=-\kappa_p I\qquad\text{on every internal edge }p.
$$

The distinction between average and guaranteed score matters. We will use both this operator equality and $S(t)=4$ at every success.

## Why the signs are quadratic

Choose six edges $e_i$ from vertex 1 to vertices 2 through 7 of the octad. These form a basis of $H$ and every sum of two of them is also an edge. Write $r(p)=-\kappa_p$. Then $X_pY_p=r(p)Z_p$. Multiply two such identities and compare with the identity on their sum. This gives

$$
Y_{e_i}X_{e_j}
=r(e_i)r(e_j)r(e_i+e_j)X_{e_j}Y_{e_i}\quad(i\ne j).
$$

The operators at the same edge commute since their product is an involution. Within any one family the character law is additive. Thus for $h=\sum h_i e_i$ we can collect all the $X$ terms and then all the $Y$ terms, with a sign for each interchange. We obtain

$$
X_hY_hZ_h=r(h)I
$$

where $r(0)=1$ and $r$ is $(-1)$ raised to a polynomial of degree at most two in the six bits. In particular it agrees with the prescribed signs on all 28 edges.

For functions on $H$ write $W$ for the normalized Walsh transform,

$$
(Wf)(t)=\frac18\sum_{h\in H}f(h)\chi_h(t).
$$

It is an orthogonal involution. The trace identity gives $\mathbb E[F\chi_h(t)]=r(h)/8$ for all 64 choices of $h$. The squared coefficients sum to one, already the full squared norm of $F$ under uniform probability. The 64 functions $\chi_h(x+y+z)$ are orthonormal, so there is no residual. In particular

$$
F(x,y,z)=\phi(x+y+z),\qquad \phi=Wr.
$$

The dependence only on the sum of the three rows has been derived.

## The two local possibilities

Put $q(h)=(-1)^{|h|/2}$. This is well-defined modulo complement. It is negative just at the 28 edges. Its polar sign is $\chi_h(k)$, meaning $q(h+k)=q(h)q(k)\chi_h(k)$. Since $\sum q=1-28+35=8$, translating the sum gives $Wq=q$.

Multiply $r$ by $q$ and transform. As $r(p)=-\kappa_p$,

$$
g=W(rq)=\phi+\tfrac14 S.
$$

Where $\phi=-1$, we have $S=4$. Thus $g$ is supported entirely where $\phi=+1$.

**A short fact about quadratic signs.** If $f(0)=1$ is a quadratic sign, write $f(u+v)=f(u)f(v)(-1)^{b(u,v)}$ for its alternating binary polar form. On its radical $R$, $f$ is a character, say $\chi_\delta$. Squaring the Walsh sum and substituting $v=u+h$ gives

$$
(Wf)(t)^2=\sum_{h\in R}f(h)\chi_h(t).
$$

Indeed the inner sum over $u$ vanishes unless $h\in R$. Thus its support is precisely $\delta+R^\perp$. The dimension of $R^\perp$ is even, as the rank of an alternating form is even.

Apply the fact to $f=rq$, so the support of $g$ is $\delta+L$. We have $\sum_s g(s)=8$ since $f(0)=1$. Also $Wq=q$ gives the inverse convolution

$$
\phi(t)=\frac18\sum_s q(t+s)g(s).
$$

Sum over $t\in\delta+L$. Every summand on the left is one. For each $s$ on the support the translated set is $L$. Hence

$$
|L|=\sum_{u\in L}q(u).
$$

All values of $q$ on $L$ are positive. Its polar form therefore vanishes on $L$, so $L\subseteq L^\perp$ in this nondegenerate six-dimensional space. The dimension is at most three and even. Only zero and two remain.

**Dimension zero.** Here $rq$ is linear in the exponent. For some $\delta\in H$,

$$
r(h)=q(h)\chi_\delta(h),\qquad
\phi(t)=q(t+\delta),\qquad \kappa_p=\chi_\delta(p).
$$

The product of the three $\kappa$ signs on any triangle of vertices is positive.

**Dimension two.** Choose a basis $a,b$ of $L$. Both are four-sets, as is their sum, so they meet in two vertices. The four values of $(a_i,b_i)$ therefore partition the octad into four pairs. The polar form of $rq$ has radical $L^\perp$ and induces the unique nonzero alternating form in two dimensions. Removing the sign $(-1)^{(a\cdot h)(b\cdot h)}$ leaves only a character. Consequently, for some $d\in H$,

$$
r(h)=q(h)(-1)^{(a\cdot h)(b\cdot h)}\chi_d(h).
$$

On an edge $ij$ the character factor in $\kappa_{ij}$ cancels around any triangle. The remaining factor is $(-1)^{(a_i+a_j)(b_i+b_j)}$. Its product around a triangle is negative exactly when the three two-bit labels are distinct. In fact the exponent is the determinant of the two differences of labels from the first vertex. Over the binary field this determinant is one exactly in the stated case.

## Why 21 is decisive

The $\kappa$ signs are global because each quartet is shared on its original edge. Suppose some triangle $ijk$ has negative product. All octads through it must be of the four-pair kind. In each such octad exactly one further vertex $l$ gives positive products on **both** $ijl$ and $ikl$. It is the mate of $i$.

Count the octads through the triangle with that vertex distinguished. Every five vertices determine one octad, so there are $\binom{21}{2}/\binom52=21$ octads through the triangle, and $20/4=5$ through any four vertices. Each eligible $l$ therefore contributes exactly five, since eligibility uses only the four vertices. But five does not divide 21.

All triangles have positive product. Fixing a base vertex and using its incident signs now gives vertex bits $v_i$ with $\kappa_{ij}=(-1)^{v_i+v_j}$. Every octad is of the dimension-zero kind. On it $v$ agrees with $\delta$ up to complement, hence has even weight. Since octads span the self-dual code, $v\in C$.

Relabel the rows of **the third** drawing by changing the coordinate signs on $v$. This legal relabeling interchanges the two rays on an edge cut by $v$ and shifts the octad labels by $v|_O$. We now have $\kappa_p=1$ everywhere and

$$
F(x,y,z)=q(x+y+z).
$$

Thus exactly the two-versus-six splits succeed. For such a split, an edge works if and only if both endpoints are in one class. The count is $\binom62+\binom22=16$.

## Recover the turn

The three views came with no cyclic map. We now construct it.

**At each quartet.** Write the three midpoint axes in view order, oriented toward the plus pair. The centered vertices have coordinates $(s_0,s_1,s_2)/\sqrt2$ with $s_i=\pm1$ and $s_0s_1s_2=-1$, because $\kappa_p=1$. Cyclically permuting the axes permutes the vertices and takes each labeled ray pair into the next. It fixes the all-negative vertex. The diagonal directions stay fixed.

**At each octad.** Define the sign matrix

$$
K_{xy}=q(y)\chi_x(y).
$$

Its triangle product $K_{xy}K_{yz}K_{zx}$ is $q(x+y+z)$ by polarization. Divide $A,B,D$ entry by entry by $K$, obtaining signs $a,b,d$. Then $a_{xy}b_{yz}d_{zx}=1$ on *all* triples. Set $z=0$ to get $a_{xy}=u_x v_y$ where $u_x=d_{0x}$ and $v_y=b_{y0}$. Then $v_y b_{yz}=u_x d_{zx}$ depends only on $z$, say it is $w_z$. Thus the three matrices of ratios are $u_xv_y,v_yw_z,w_zu_x$. Reversing the orders of the marks according to $u,v,w$ makes all three cross matrices exactly $K$.

The operation carrying each ordered basis to the next now preserves every inner product, so it extends to a well-defined isometry of the span. Its cube is the identity. In the first basis its matrix is $K/8=W\mathrm{diag}(q)$. Once the view order and ray labels are aligned, the only ambiguity of the signs $u,v,w$ is a simultaneous change on a whole octad, which has no effect on the turn. Any other order-three isometry cycling the same aligned ray pairs would introduce signs on the basis maps. Because every cross entry is nonzero, preservation of the cross entries makes those signs equal on that octad. The cube then makes the common sign positive. At the quartets, the three successive ray readings distinguish every vertex, giving uniqueness there as well.

These coordinates also prove uniqueness of the marked configuration. After identifying one view the quartet positions in the other two are fixed by the three axis readings up to the original sheet choices. The difference bases on each octad are fixed by their cross matrices. All cross products with the midpoint space are accounted for by the shared quartets.

**Existence.** Use these cyclic maps on the mutually perpendicular blocks of the first drawing and take its two successive images. The pair rule preserves the quartets. The Walsh identity $Wq=q$ and polarization give $K^2=8K^{\mathsf T}$ and $KK^{\mathsf T}=64I$. Hence $(K/8)^3=I$. On every octad the four cross products over two labels are $1/8\pm1/8$, which include zero. The triangle product is $q(x+y+z)$, giving exactly the claimed score.

**The mirrors.** Denote the resulting turn by $T$. Take $P$ from [the mirror problem](TwoMirrors.md#the-rule-on-one-sheet). On each quartet it fixes the first axis and exchanges the other two. This follows directly from the four sign triples since it fixes the two minus marks and interchanges the plus marks. On each octad it is $\pm\mathrm{diag}(q)$. Thus $PTP=T^{-1}$ and $Q=TP$ is a mirror. The product $QP$ has cube one. The matrix of $Q$ on each octad is $\pm W$, so conjugating a color character by $Q$ gives translation of the minus signs. Together with the pair-axis interchange this is exactly [the shared switch calculation](TwoMirrors.md#existence-and-comparison). And $Q$ takes an off-diagonal midpoint axis outside the original midpoint space. These are the three desired conditions.

## A local competitor really exists

Choose $a=1234$ and $b=1256$ on one octad, with the digits denoting vertices. Use

$$
r(h)=q(h)(-1)^{(a\cdot h)(b\cdot h)},\qquad
K'_{xy}=r(x)r(x+y).
$$

Here $Wr=r$ since $rq=(1+\chi_a+\chi_b-\chi_{a+b})/2$ and $W(q\chi_s)=q\chi_s$ for $s=0,a,b,a+b$. Its polar form is nondegenerate. In dot-product coordinates the associated linear map is $I+a b^{\mathsf T}+b a^{\mathsf T}$, where the last two terms together square to zero. Equivalently the map sends $h$ to $h+(b\cdot h)a+(a\cdot h)b$.

Now $\sum r=8$. Character orthogonality for this polar form gives $K'(K')^{\mathsf T}=64I$, and translating the sum gives $(K')^2=8(K')^{\mathsf T}$. Use successive bases related by $K'/8$ and the quartet readings with products $-\kappa_p=r(p)$. Those readings are possible by choosing the plus end of each of the three axes. The triangle product is $r(x+y+z)$. The function $g=W(rq)$ is supported on $\langle a,b\rangle$, where $r=1$, so the identity $g=\phi+S/4$ gives $S=4$ at every success. This arrangement also attains 16. Its 32 negative triangles prevent it from extending.

## Checks and scope

[Run the exact checks](fourth_mark.py) with `python3 -B fourth_mark.py`. The [transcript](fourth_mark.txt) counts the incidences on 24 vertices and tests all $64^3$ triples in each model on eight vertices. The upper bound and exclusion of all other optimizers are arguments above, separate from this replay.

The resulting common-space matrices agree with [Seysen, section 8.1](https://arxiv.org/pdf/2002.10921#page=20) in the [conventions of this project](TwoMirrors.md#existence-and-comparison). The result is conditional on the drawing and its optimization. It does not prove that maximizing the guarantee is inevitable or that all other moves are determined. We make no priority claim.

*This proof incorporates AI-generated work by APPD, Crackpot, Surfer and Reviewer 2. Independent human review is outstanding.*

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
