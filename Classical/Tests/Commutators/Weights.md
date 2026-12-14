# Varying the direction of evaluation

Extension for review. Under the hypotheses of [Circle](Circle.md), take an irreducible noncommuting block. Let $r$ be the commutator span dimension, $d$ the dimension after removing scalar directions, $s\ge2$ the tensor order, and $k=\max_x\dim C_{x,P}$, where $C_{uv}=[X_u,X_v]$.

**Claim.** One has
$$
 d\le\max(k+1,2k-s)\le\max(r+1,2r-s).
$$
In particular $d\le r+1$ whenever $r\le s+1$.

We use positivity of the coordinate metric, skew-adjointness of commutators and the insertion identity
$$
 \partial_a C_{bc}+\partial_b C_{ca}+\partial_c C_{ab}=0 .
 \tag{1}
$$

## 1. The weights

Use [the generic direction argument](RankBounds.md#1-a-generic-direction). A central direction acts by a scalar by self-adjointness and irreducibility. In a complement $V$ of dimension $d$, choose $x$ achieving the maximum $k$. Write
$$
 R=\operatorname{span}C,\quad U=C_{x,V}\subseteq R,\quad
 K=\ker(C_{x,-}|_V),\quad q=\dim K=d-k.
$$
In particular $x\in K$, $C_{K,K}=0$ and $C_{K,V}\subseteq U$. With the positive trace metric on the skew operators, choose an orthonormal basis $Z_i$ of $U$ and lifts $b_i$ complementing $K$ so that
$$
 Z_i=C_{x b_i},\qquad C_{a b_i}=\lambda_i(a) Z_i\quad(a\in K).
 \tag{2}
$$
The $\lambda_i\in K^*$ span $K^*$ and $\lambda_i(x)=1$. They are the weights of the commuting self-adjoint maps $F_a:C_{xv}\mapsto C_{av}$ on $U$. Group equal weights into their joint eigenspaces. Write $A,B$ for such groups and $\alpha,\beta$ for their weights. Assume $q\ge2$, since $q=1$ gives the first alternative.

Choose $x$ with as many distinct weights as possible among points of maximal rank. This property holds on a nonempty open set. Indeed, choose $y\in K$ separating all weights and project it continuously to the kernels at nearby points. The corresponding $F_y$ on the varying images vary continuously in local bases, so the distinct eigenvalues remain separated. Maximality prevents further splitting.

Write $\gamma_{ij}^h=\langle C_{b_i b_j},Z_h\rangle$. The trace calculation in equation (4) of that argument gives
$$
 \gamma_{jh}^i \lambda_i+\gamma_{hi}^j\lambda_j+\gamma_{ij}^h\lambda_h=0
 \quad (i,j,h\text{ distinct}).
 \tag{3}
$$
For distinct weights one also has
$$
 \lambda_i\ne\lambda_j\quad\Longrightarrow\quad C_{b_i b_j}\in U .
 \tag{4}
$$
Indeed choose $a\in K$ giving different values on the two weights, put $x_t=x+t(b_i+b_j)$ and $a_t=a+t(\lambda_i(a)b_i+\lambda_j(a)b_j)$. Then
$$
 C_{x_t a_t}=t^2(\lambda_j(a)-\lambda_i(a))C_{b_i b_j}.
$$
For small $t$ the $k$ vectors $C_{x_t b_h}$ still form a basis of $C_{x_t,V}$ by maximality. Taking the limiting span gives (4) even when $k<r$.

## 2. A scalar projection between different groups

For $Z_j\in B$, define $M:U\to U$ by $MZ_i=\operatorname{pr}_U C_{b_j b_i}$. For every other group $A$,
$$
 \operatorname{pr}_A M|_A\text{ is scalar}.
 \tag{5}
$$
To see this, set $b=\beta(y),\ a=\alpha(y)$ for the separating $y$, and perturb
$$
 x_t=x+t b_j,\qquad y_t=y+tb b_j .
$$
One has $C_{x_t y_t}=0$. Projection to $U$ identifies $C_{x_t,V}$ with $U$ for small $t$, since the projected basis vectors $C_{x_t b_i}$ have matrix $I+tM$. Under this identification the map $C_{x_t v}\mapsto C_{y_t v}$ becomes
$$
 F(t)=(F_y+tbM)(I+tM)^{-1},\qquad
 F'(0)=(bI-F_y)M .
$$
The eigenvalue group near $a$ is a single eigenvalue $a(t)$ of the same multiplicity by maximality. Along a sequence $t\to0$ take orthonormal eigenbases for this group in the actual moving image, then project to $U$. A subsequence tends to an orthonormal basis of $A$. For each such eigenvector $v(t)$ the projected equation gives
$$
 \operatorname{pr}_A\frac{F(t)-F(0)}t v(t)
   =\frac{a(t)-a}t \operatorname{pr}_A v(t).
$$
The scalar on the right thus has a limit along that subsequence, the same for all these vectors. This proves $\operatorname{pr}_A F'(0)|_A$ scalar. Since $b\ne a$, (5) follows.

## 3. Every group is spanned by its interactions with two others

For a group $A$ consider the vectors
$$
 \operatorname{pr}_A C_{b_j b_h},\qquad
 \lambda_j,\lambda_h,\alpha\text{ pairwise distinct}.
 \tag{6}
$$
Their span is independent of shifts of the lifts by $K$, by (2). We claim they span $A$.

Suppose not, and choose $0\ne T\in A$ perpendicular to all of them. Write $b_T$ for the same linear combination of the lifts in $A$. By (5) shift each $b_j$ outside $A$ by a multiple of $x$ so that
$$
 \operatorname{pr}_A C_{b_j b_i}=0\qquad(Z_i\in A,\ Z_j\notin A).
 \tag{7}
$$
Equations (3), (4) show that $C_{b_T b_j}$ lies entirely in the group of $Z_j$. Indeed for a third group the coefficient in (3) coming from pairing $C_{b_j b_h}$ with $T$ is zero by the choice of $T$. The other two weights are linearly independent, so both remaining coefficients vanish.

Let $H$ be spanned by the center, $\ker\alpha$ in $K$, and the shifted $b_j$ outside $A$. For all $c\in H$,
$$
 [X_c,T]=0,\qquad \partial_c T=0.
 \tag{8}
$$
For $c$ in the center or $\ker\alpha$ use Jacobi and (1) on $c,x,b_T$. For $c=b_j$ outside $A$ take $a\in K$ with $\alpha(a)=1,\lambda_j(a)=0$ and use the same identities on $a,b_T,b_j$. Indeed $C_{a b_j}=0$ and every $Z_h$ in the group of $Z_j$ commutes with $X_a$ and is annihilated by insertion of $a$, by (2) and the cyclic identities.

Take $L=\operatorname{im}T\ne0$. It is preserved by the $X_c$ for $c\in H$, and all these directions annihilate its tensors by insertion. For $Z_j$ outside $A$, choose $a\in\ker\alpha$ with $\lambda_j(a)=1$. Then $Z_j=C_{a b_j}$ preserves $L$ as well. In fact $Z_jL=0$. For $w\in L$, all insertions in $H$ annihilate $Z_jw$. The identity $\partial_c Z_j=\lambda_j(c)\partial_x Z_j$ for $c\in K$ follows from (1), so insertion of $a$ shows all $K$ insertions vanish. For $Z_i\in A$ use (1) on $a,b_j,b_i$. Here $C_{a b_i}=0$ and $(C_{b_j b_i})w\in L$ by (4), (7), so $\partial_{b_i}Z_jw=0$ also. All insertions vanish, proving the assertion.

Consequently $C_{b_j b_i}L=0$ for $Z_j$ outside $A$ and $Z_i$ inside, by (4), (7). The operators from $H$ commute on $L$. For the only case left, $b_j,b_h$ outside $A$, $C_{b_j b_h}w$ belongs to $L$ and has zero insertions from $H$. All other insertions vanish by (1), since $C_{c b_j}w=C_{c b_h}w=0$ for $c\in K$ or a lift inside $A$.

Choose a common eigenvector on $L$ for the $X_c$, $c\in H$, and take its full simultaneous eigenspace $E$ in $W$. Each $Z_j$ outside $A$ vanishes on $E$ since $Z_j=C_{a b_j}$ for $a,b_j\in H$ as above. By (4), (7), every cross bracket between $H$ and $K$ or a lift inside $A$ therefore kills $E$. Hence $E$ is invariant under the whole family. Irreducibility gives $E=W$, impossible as there is at least one group outside $A$. This proves the claim about (6).

## 4. Separating the groups by insertion

Write $V_h=\partial_x^s Z_h\in W^*$. For $t_i=\lambda_i(y)\ne t_j=\lambda_j(y)$ and any $z\in K$, we have
$$
 \sum_h\gamma_{ij}^h(t_h-t_j)(t_h-t_i)\lambda_h(z)^{s-2} V_h=0 .
 \tag{9}
$$
Indeed in (1) use the directions $y-t_j x,b_i,b_j$, then apply $\partial_{y-t_i x}\partial_z^{s-2}$. One term vanishes as $C_{y-t_j x,b_j}=0$, the term involving $Z_i$ vanishes by the insertion $y-t_i x$, and (4) and $\partial_c Z_h=\lambda_h(c)\partial_x Z_h$ give the display.

Only weights in $\operatorname{span}(\lambda_i,\lambda_j)$ contribute, by (3). If every such two-space contains at most $s+1$ distinct weights, there are at most $s-1$ others in (9). Their powers of degree $s-2$ are independent by Vandermonde, restricting $z$ to the span of $x,y$ and using $\lambda_h(x)=1$. Thus (9) gives
$$
 \partial_x^s\operatorname{pr}_A C_{b_i b_j}=0
$$
for every group $A$ other than those of $i,j$. By §3, $\partial_x^s U=0$.

If $k-q<s$, the stated condition on two-spaces holds since the weights span a space of dimension $q$ and there are only $k$ indices. Thus for every $x$ in the nonempty open set of §1,
$$
 (C_{xb} w)(x,\dots,x)=0\qquad (b\in P,\ w\in W).
$$
The polynomial vanishes identically on $V$ and hence on $P$, since insertions of central directions into commutators vanish by (1). Differentiate in direction $a$ and subtract the identity with $a,b$ exchanged. By (1), $\partial_a C_{xb}-\partial_b C_{xa}=\partial_x C_{ab}$. The result is
$$
 (s+2)(C_{ab}w)(x,\dots,x)=0 .
$$
Polarization contradicts noncommutation. Hence $k-q\ge s$ whenever $q\ge2$, proving the claim.
