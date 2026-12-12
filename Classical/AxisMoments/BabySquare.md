# Six copies of the quartic still give no eighth moment of the required rank

[Overview](README.md) · [The rank test](BabyLift.md) · [The cubic equations](PeakIdeal.md) · [Exact checks](baby_square.py)

**Classical calculation for human review · 12 December 2026.** Assume the hypotheses and notation of [the sixth moment calculation](BabyMoments.md), including one real Ising vector. A positive symmetric eighth moment of rank at most 13,571,955,000 tracing to the sixth moment would produce that many real peak lines. The [first obstruction](BabyLift.md#a-failed-construction) excluded formulas using at most four copies of the quartic $U$.

Here we test every symmetric eight-index tensor built by contracting up to **six** copies of $U$ and any number of metrics. All still give linear combinations of the same six polynomials. In particular the five-vertex candidate $K_{2,3}$ fails. We derive its exact formula below.

The key step is an identity for changing the order of four matrices in a trace. Positivity of a Gram matrix in weight three determines one part of this identity. The trace of that matrix then fixes the rest. We also obtain the exact value of the previously unevaluated contraction $K_{4,4}$. The calculations use no Baby Monster representation theory.

Write $G=C_x$, $q=(x,x)$, $u=(x,Gx)$, $w=\|Gx\|^2$, $h=(x,G^3x)$ and $H=\operatorname{tr}G^4$. Fill every free index with $x$. The six polynomials are

$$
q^4,\qquad q^2u,\qquad qw,\qquad u^2,\qquad h,\qquad H .
$$

## The square rule

Use the [multiplication operators](BabyMoments.md#the-quartic-and-its-normalization) of the Ising decomposition. For $a\in C$ write $B_a$ for multiplication on $C$ and $A_a$ for its action on $X$. The square rule says that for $a,b,c,d\in C$,

$$
\operatorname{tr}(A_a A_c A_b A_d)-\operatorname{tr}(A_a A_b A_d A_c)
 =(ad,bc)-(ab,cd).
$$

We keep both orders of a tensor pair when contracting over an orthonormal basis. Put $P=C\ominus\mathbb R f$, $f_0=2f/\sqrt{47}$, $A_{f_0}=\xi I$, $B_{f_0}=\eta I$, with $\xi=3/\sqrt{47}$, $\eta=4/\sqrt{47}$, $v=\xi^2$, $p=96255$ and $n=4371$.

Let $\beta(a\otimes b)=ab$ and $\Phi(a\otimes b)=A_a A_b$. Initially restrict both domains to $P\otimes P$. Define

$$
M=\beta^*\beta,\quad L=\Phi^*\Phi,\quad
\Gamma_{ab,cd}=(ac,bd),\quad
R_{ab,cd}=\operatorname{tr}A_a A_c A_b A_d.
$$

Thus $L_{ab,cd}=\operatorname{tr} A_a A_b A_d A_c$. Let $\tau$ swap tensor positions and $J$ send $Z$ to $\operatorname{tr}(Z) I$. In this note $J$ only denotes this trace operator.

The primary traces on $C$ are $\operatorname{tr} B_a=0$, $\operatorname{tr} B_a B_b=2406(a,b)$ and $\operatorname{tr} B_a B_b B_c=479(ab,c)$. Apply [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) on the full VOA weight-two space with insertion $I-16L_e$. On nonempty words in primaries this gives the trace on $C$ minus seven times the trace on $X$. The quadratic and cubic coefficients are $4620-16\cdot155+7\cdot38$ and $900-16\cdot57/2+7\cdot5$. At length four the inserted stress contributes $5$ on each adjacent partition, $-7/2$ on the opposite partition and $3/2$ on each metric pairing. Other terms vanish by $eP=0$ or orthogonality, with the alternating term canceled by commuting $L_e$ past a primary.

The trace of $B_a B_b B_d B_c$ is the unrestricted contraction $\sum_{r,s\in C}(ar,bs)(rc,sd)$ in basis indices. Removing $f_0$ from the two summations subtracts $2\eta^2 M$ and adds back $\eta^4 J$ for the double omission. The trace subtraction therefore gives

$$
\Gamma^2=86\Gamma-60\Gamma\tau+(86-2\eta^2)M+28(I+\tau)+(28+\eta^4)J+7L. \tag{1}
$$

Likewise

$$
\Phi\Phi^*=(38-2v)U+153I+v^2J_X .
$$

Indeed before removing $f_0$ the components of the last contraction are $\sum_{m,n}U_{ikmn}U_{jlmn}=38 U_{ijkl}+153\delta_{ik}\delta_{jl}$.

On the alternating space $\Gamma\ge0$. For weight-two vectors the grade-three Gram is

$$
(a_0b,c_0d)=(b,[a_2,c_0]d)
=(ab,cd)-(ad,bc)+(ac,bd).
$$

Here $a_2d=0$, the adjoint of $a_0$ is $a_2$, and $[a_2,c_0]=[a_1,c_1]+(ac)_1$. Subtracting $\partial(ab)/2$ from $a_0b$ removes the first term from its Gram matrix, since $L(1)a_0b=2ab$ and $L(1)\partial(ab)=4ab$. Thus on alternating tensors this Gram is $2\Gamma$. Equation (1) becomes $\Gamma^2=146\Gamma+7L$, where $L$ is 153 times a projection of rank $n(n-1)/2$. On this projection $\Gamma$ has to be 153, since the other root is $-7$. On its orthogonal complement the possibilities are 0 and 146. But

$$
\operatorname{tr}_{\rm skew}\Gamma
=\frac p2\big((p+1)\eta^2-2406\big)
=153n(n-1)/2.
$$

For the first equality use $\sum aa=p\eta f_0$ and $\sum_{a,b}\Vert ab\Vert^2=p(2406-\eta^2)$ on $P$. Thus $\Gamma=L$ on alternating tensors. Expanding this equality after exchanging $b,c$ proves the square rule above. Restricting to symmetric tensors gives

$$
R=L+\Gamma-M. \tag{2}
$$

It holds also for the full domain $C\otimes C$ on the symmetric part. With any one input $f_0$, the trace terms on both sides coincide by symmetry of the triple trace, and the two products agree by centrality.

## The symmetric spectrum

On $\mathbb R I_P$ and $\beta^* P$ the three eigenvalues of $\Gamma,M,L$ respectively are the rows

$$
\begin{pmatrix}
2406-\eta^2 & p\eta^2 & 38(837-v)\\
479-2\eta^2 & 2406-2\eta^2 & 25(2406-2\eta^2)/38
\end{pmatrix}.
$$

For $\Gamma$ use the double and triple traces on $C$ with $f_0$ terms removed. For $M$ use $\beta\beta^*$ on $C$. For $L$ note $\Phi^* A_a=5\beta^*a$ for $a\in P$ by the triple trace, and apply $\Phi\Phi^*$ to $A_a$, or to the identity for the first row. Write the two rows as $(g_i,m_i,l_i)$, $i=0,1$.

On their symmetric orthogonal complement $L=153\Pi$ with rank $s=n(n+1)/2-p-1=9458750$. This follows from the displayed $\Phi\Phi^*$ formula on the complement of $A(C)$. Equation (1) now gives $\Gamma^2=26\Gamma+56I+7L$. The roots on $\Pi$ are 49 and $-23$. Cyclically permuting the four factors in the full sum over $P^4$ gives $\operatorname{tr}\Gamma L=\operatorname{tr} ML$ on the entire ordered tensor square. Thus

$$
\operatorname{tr}(\Gamma L)|_{\Pi}=(m_0-g_0)l_0+p(m_1-g_1)l_1-153^2 n(n-1)/2=49\cdot153 s.
$$

So the only root on $\Pi$ is 49. Off $\Pi$ the roots are 28 and $-2$.

Returning to $\operatorname{Sym}^2 C$, put

$$
\mathcal B=\operatorname{span}\{f_0^2,I_P,\ f_0\otimes a+a\otimes f_0,\ \beta_P^* a : a\in P\},
$$

where $\beta_P$ has domain $P\otimes P$. The full operators $\Gamma,M,L,R$ all preserve this space, blockwise in the two scalar and two $P$ copies, with scalar coefficients on each block. For entries involving $f_0$ this follows at once from the definitions and the two- and three-factor traces. For example the $R$ matrices in the displayed bases have columns

$$
\begin{pmatrix}nv^2&38pv\\38v&l_0+g_0-m_0\end{pmatrix},\qquad
\begin{pmatrix}76v&5\xi m_1\\10\xi&l_1+g_1-m_1\end{pmatrix}.
$$

On $\mathcal B^\perp$ the triples $(\Gamma,L,R)$ are $(49,153,202)$, $(28,0,28)$ and $(-2,0,-2)$. In particular there

$$
R^2=26R+56I+232 L,\qquad \Gamma R=26\Gamma+56I+56L. \tag{3}
$$

The two small matrices have trace and determinant $(1597,-4866318)$ and $(-330,-28044)$. On $\mathcal B^\perp$ the three multiplicities are $9458750,347643114,4275362520$. To obtain the latter two use dimension and $\operatorname{tr}_{\operatorname{Sym}^2 P}\Gamma=p(m_0+g_0)/2$. The [arithmetic check](baby_square.py) gives

$$
 \operatorname{tr}_{\operatorname{Sym}^2 C}R^4=18534520173458241.
$$

This is exactly the $K_{4,4}$ contraction of [the earlier obstruction](BabyLift.md#the-contradiction). In four cyclically joined squares each summed $C$ index joins two matrices into one copy of $U$. The two vertices at any one join meet both vertices at the preceding join and both at the next. The operator $R$ vanishes on alternating pairs by reversal of the trace.

## Reducing a triangle

Write $d=c(x,x)$, $z=Gx$, $D=D_x$ with $D_x i=c(x,i)$ and $C_{x,i}=A_{c(x,i)}$. Then $D^*a=A_a x$, $D^*D=G$ and $D^*D_y=C_{x,y}$. Let $W=2f/3$, so $A_W=I$ and $W_a=(W,a)$. On all of $C$, expansion from the primary trace formulas gives

$$
\operatorname{tr} A_a A_b A_c=5(ab,c)+6\sum_{\rm cyc} W_a(b,c)+27 W_a W_b W_c. \tag{4}
$$

The [projector calculation](BabyMoments.md#a-consequence-for-every-square) for $S-T-J/3$, retaining the vector identity before pairing with $x$, says $A_{ad}x=G A_a x+A_a z/3$. One may include the $f$ slots because $af=2a$ and $A_f=3I/2$. In adjoint form,

$$
B_dD=DG+D_z/3,\qquad d^2=4c(x,z)/3. \tag{5}
$$

Consequently a triangle of $U$ vertices, evaluated on a fixed external pair and the other two pairs $(x,x),(x,y)$, reduces to at most two vertices by (4), (5). Polarize in the three $x$ slots. For any fixed external pair the sum of the triangle values over the three pairings of the other four legs is lower order.

## The five-vertex candidate

The $K_{2,3}$ contraction runs over two vertices carrying one $x$ each, joined by three independent paths through vertices carrying two copies of $x$ each. Its value is $\langle R(d\otimes d),DGD^*\rangle$. The $L$ part of (2) gives

$$
5H+\frac53\operatorname{tr}(G^2 E)+6q\operatorname{tr}G^3+12h+27qw,\qquad E=C_{x,z},
$$

since $\Phi(DGD^*)_{jk}=\operatorname{tr} A_{D j} G A_{D k}$, with $j,k$ basis vectors, by symmetry of $U$. Apply (4) and $D^*B_dD=G^2+E/3$. The $\Gamma-M$ part gives

$$
H-\frac23\operatorname{tr}G^2E+\frac13\operatorname{tr}G C_z-\frac23\operatorname{tr}G C_{x,Gz}.
$$

Indeed $\Gamma(d\otimes d)=B_d^2$ and $M(d\otimes d)=B_{d^2}$. Differentiate (5) along the fixed vector $z$ to get $2B_{c(x,z)}D+B_dD_z=D_z G+2D E+D_{Gz}$. The last two traces in the preceding display are both $38h+153qw$ by the double-edge law. Differentiating $\operatorname{tr}G^3=(20/3)w+18qu+27q^3$ in direction $z$ and dividing by six gives $\operatorname{tr}G^2 E=(20/3)h+6u^2+12qw+27q^2u$. Adding yields

$$
K_{2,3}=6H+6h+6u^2+28qw+135q^2u+162q^4.
$$

## Which diagrams remain?

A diagram on $n$ vertices has at least $2n-4$ internal edges to leave at most eight free slots. Pad with powers of $q$ if necessary. As in the [four-vertex argument](BabyLift.md#reducing-the-diagrams), loops, double edges and two triangles sharing an edge reduce the vertex count.

Consider a remaining triangle in a diagram with at most six vertices. Each outside vertex has at most one neighbor on it, so at most three edges leave the triangle. If two corners together have at most one outgoing edge, at least three of their four spare slots carry $x$. The reduction from (4) and (5) applies directly. Otherwise each corner has exactly one outgoing edge. Use the three-pairing relation with slots $(x,i),(x,j)$ on two corners. Two terms coincide by exchanging those corners. The third has $(x,x),(i,j)$ and reduces using the $x$ at the untouched corner. Thus every diagram containing a triangle reduces.

A triangle-free graph with five or six vertices and the required number of edges must be bipartite. The only possible odd cycle would have length five. There can be no chord, and a sixth vertex could add at most two edges, too few. Counting edges for each bipartition size leaves precisely

* $K_{2,3}$ on five vertices, already evaluated,
* $K_{2,4}$ and the graph obtained by deleting one edge from $K_{3,3}$, each with eight free slots,
* $K_{3,3}$ itself with six free slots.

The [script](baby_square.py) independently enumerates the graphs and performs exact elimination with the three-pairing relations.

## Two test tensors for the spectral formulas

From now on take both inputs in $C$. Put $Y=d\otimes d$, $S=DD^*=\Phi^*(xx^t)$ and define $Q=A^* A$ where $A:a\mapsto A_a$ has the trace inner product. Thus $Q$ is 837 on $f_0$ and 38 on $P$. The contractions needed below are

$$
\langle Y,R^2 Y\rangle,\quad
\langle \Gamma Y,(R-Q\otimes Q)V\rangle,\qquad V=Y\ \text{or}\ S. \tag{6}
$$

They all belong to the claimed polynomial span after padding. Here are the details.

First, on $\mathcal B$ any of these expressions uses only pairings of scalar and P components. For $Y$ those scalar coordinates are linear combinations of $q^2,u$, and the $P$ coordinates are linear combinations of $q d_P,(d^2)_P$, where the subscript denotes orthogonal projection. Indeed $(d,f_0)=\xi q$ and $\beta(d_P\otimes d_P)=(d-\xi q f_0)^2$. For $S$ scalar coordinates are proportional to $q$, and $P$ coordinates proportional to $d_P$ by $\Phi\beta_P^*a=(5m_1/38) A_a$ and $A_{f_0}=\xi I$. Pairings reduce by $(d,d)=u$, $(d,d^2)=4w/3$, $\Vert d^2\Vert^2=16h/9$ and $(d^2,f_0)=\eta u$.

On $\mathcal B^\perp$ apply (3) and $\Gamma=R-L$ there, with $Q\otimes Q=38^2 I$. Thus after subtracting the already controlled $\mathcal B$ contributions, only the $I,L,R$ pairings of $Y$ against $Y$ or $S$ remain. For $Y$ against $Y$ they are $u^2,H,H$. For $Y$ against $S$ they are

$$
w,\quad \langle G^2,38G+153xx^t\rangle,\quad \sum_i\operatorname{tr} A_{D i} G A_{D i} G
$$

respectively. The middle uses full $\Phi\Phi^*=38U+153 I$. For the last, $\sum_i\operatorname{tr} A_{D i} G A_{D i} G$ has four $U$ vertices with the two $A_{D i}$ sharing one index, giving a diamond after expansion. All three are therefore lower order for this argument.

## The last three contractions

One survivor is $K_{2,4}$. Its two degree-four vertices contract the matching indices of the two copies of $\operatorname{tr} A_a G A_b G$. Thus the value is $\Vert RY\Vert^2$, covered by (6).

The two others are square diagrams. Put $Z=A_y$ and $T=D Z D^*$. The first diagram has one $x$ at each corner of a square and on each pair of opposite corners the remaining two legs are joined via a copy of $G$. Its value is $\langle T,RT\rangle$ at $y=d$. The second is $K_{3,3}$ with one $x$ at each vertex. Its value is $\sum_i\langle T,RT\rangle$ at $y=D i$ for an orthonormal basis $i$ of $X$. The common $i$ gives the edge between the two added vertices. Pad this second diagram by $q$.

For the $L$ term the matrix $\Phi(T)_{jk}=\operatorname{tr} A_{D j} Z A_{D k}$ reduces to at most two $U$ vertices. To see this, (4) gives

$$
\Phi(T)=5D^*B_yD+6\big(x(A_yx)^t+(A_yx)x^t+W_y G\big)+27 W_y xx^t.
$$

Polarize (5) once, in direction $k$, and pair with an arbitrary $a\in C$. This yields

$$
2E_a=N_a-F_a,\quad E_a=D^* B_a D,\quad
N_a=A_a G+G A_a+2 C_{x,A_a x},\qquad F_a=A_{da}.
$$

For $a=d$, (5) explicitly reduces $F_a$ to $4 C_{x,z}/3$. For $a=D i$, (5) reduces it to $C_{x,G i}+C_{z,i}/3$. Each has at most two $U$ vertices, and the $N_a$ terms at most two as well. Squaring the norm of $\Phi(T)$ therefore costs at most four vertices.

For $\Gamma-M$ expand in a full orthonormal basis $a$ of $C$. By definition the contribution is

$$
\sum_a \left[\operatorname{tr}(Z E_a Z E_a)-(\operatorname{tr} Z E_a)^2\right].
$$

Insert $2E_a=N_a-F_a$. Two $N$ factors contribute at most five vertices including the two copies of $Z$, because every $N$ has one explicit $U$ and a single $A_a$, and summing $A_a\otimes A_a$ gives one $U$. For the mixed terms the contraction $\sum_a A_a\otimes F_a$ on pairs $(i,j),(k,l)$ equals $(c(i,j),d\,c(k,l))$. By (4) this is a triangle on those pairs and $(x,x)$ plus lower terms. Consequently each mixed diagram has at most six vertices, and if six it contains a triangle or a repeated edge. These diagrams were all removed by the triangle argument.

The remaining two $F$ factors give, before the common factor $1/4$,

$$
\sum_a\left[\operatorname{tr}(Z F_a Z F_a)-(\operatorname{tr} Z F_a)^2\right]
=\langle \Gamma Y,(R-Q\otimes Q)(y\otimes y)\rangle.
$$

Indeed $\sum_a da\otimes da=B_d^2=\Gamma Y$. For $y=d$ or the sum over $y=D i$ the last tensor is $Y$ or $S$, respectively. This is exactly (6). This completes the six-vertex reduction.

The first unexplored case here uses seven copies of the quartic. We have no construction of a positive extension of the required rank. Even a successful construction would still require a first Ising vector.

[Licenses and reuse](../../LICENSING.md)
