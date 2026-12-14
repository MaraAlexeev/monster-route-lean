# Two independent commutators are impossible

Argument for review. Assume the three tensor identities and positivity in [Circle](Circle.md) for any integer $s\ge 2$. The product has symmetric cubic form. We use the [axis spectrum](AxisCubic.md#1-the-equation) only in the following way. For real $v$ with $v*v=92v$ and $(v,v)=564$, the operator $F_v-46I$ is invertible. We make no assumption about complex solutions.

**Theorem.** If the real span of the commutators has dimension at most two, all commute. More generally, if all operators from a hyperplane commute among themselves and the commutator span has dimension at most $2s-1$, the same conclusion holds. Even without this dimension bound, a commuting hyperplane implies existence of a real axis.

## 1. Two alternating forms

Use $C_{ab}=[X_a,X_b]$. Symmetry of $Y$ gives $\partial_aX_b=\partial_bX_a$, and therefore
$$
 \partial_a C_{bc}+\partial_b C_{ca}+\partial_c C_{ab}=0.
 \tag{1}
$$
Indeed the six terms cancel in pairs. Also
$$
 mX_c=92\partial_c,\qquad
 \operatorname{tr} X_cX_e w=\tfrac{564}{92}\partial_c m X_e w=564\partial_c\partial_e w.
$$
The middle insertion is into the product slot. In particular each commutator has trace-free image. All these identities persist on any common invariant subspace.

Choose orthonormal skew operators $Z,T$ spanning a two-dimensional commutator space, using the pairing $(A,B)=-\operatorname{Tr}(AB)$. Write
$$
 C_{ab}=\alpha(a,b)Z+\beta(a,b)T .
$$
Cyclicity of matrix trace gives
$$
 \operatorname{Tr}(C_{ab} C_{cd}+C_{ac} C_{db}+C_{ad} C_{bc})=0
$$
by factoring out $X_a$ and using Jacobi. Thus
$$
 \alpha\wedge\alpha+\beta\wedge\beta=0.
 \tag{2}
$$
For a one-dimensional span the same formula holds with $\beta=0$, forcing $\alpha$ simple.

In the two-dimensional case the pencil has a basis of real simple forms. Neither form has rank at least six. Otherwise restrict to a six-space where, say, $\alpha$ is nondegenerate. There $\beta^3=k\alpha^3$ for some real $k$, with powers denoting exterior powers. Contract with an arbitrary vector $x$ and use (2) to get
$$
 (\iota_x\beta+k\iota_x\alpha)\wedge\alpha^2=0 .
$$
Wedging one-forms with $\alpha^2$ is injective, since $\iota_y\alpha$ runs over all one-forms and $\iota_y\alpha^3$ vanishes only at zero. Thus $\beta=-k\alpha$, contradicting (2).

If the squares vanish, both forms are already simple. Otherwise both have rank four and the same four-dimensional support in $P^*$, since a rank-four alternating form has the same support as its exterior square. On this support $(u\alpha+v\beta)^2$ is a real scalar quadratic times $\alpha^2$, with values $1,-1$ on the coordinate vectors. It has two distinct real projective zeros. The corresponding nonzero rank-two forms give the required basis.

If the two support planes intersect in a line, all the forms have a common factor, so $X_c$ for $c$ in one hyperplane commute. The same applies for a single simple form. We prove the hyperplane assertion below and then treat disjoint supports.

## 2. A commuting hyperplane

Let $a$ be a unit vector such that all $X_c$, $c\in H=a^\perp$, commute among themselves. Put $k=\dim\operatorname{span}\{C_{bc}:b,c\in P\}$. Inside $H$ the central directions form $D=\ker(c\mapsto C_{ac})$, of codimension $k$ in $H$. Let $B=H\cap D^\perp$. Fix a nonzero joint eigenspace $W'$ of the central directions. Every $X$ preserves $W'$. By simultaneous self-adjoint diagonalization of $H$, write $W'$ as the orthogonal sum of spaces $W_\ell$ characterized by
$$
 X_cw=(c,\ell)w\quad(c\in H),\qquad \ell=\rho+y,\qquad y\in B ,
$$
where $\rho\in D$ is fixed on $W'$. All $\ell$ are real.

Use $z^j$ for the tensor power of a vector. For $w\in W_\ell$,
$$
 Yw=a\otimes X_aw+\ell\otimes w .
 \tag{3}
$$
As $Yw$ is symmetric, it is supported on $\operatorname{span}(a,\ell)$. If $\ell=0$, then $Yw$ is proportional to $a^{s+1}$. Since $mYw=92w$ and $s\ge2$, symmetry forces any nonzero $w$ here to be proportional to $a^s$, and $X_a$ preserves this space. In particular such a space gives a real common eigenvector.

Now suppose $r=\|\ell\|>0$ and put $d=\ell/r$. Since $\partial_dYw=rw$ and $mX_dw=92\partial_d w$,
$$
 \operatorname{tr}Yw=\frac{564}{r^2}\partial_d^2Yw.
$$
Consequently $\partial_a^2Yw=(t^2/r^2)\partial_d^2Yw$, where $t^2=564-r^2$. In the binary tensor the components with $j+2$ copies of $a$ are $t^2/r^2$ times those with $j$ copies. There are two free components.

When $t\ne0$ choose one square root for this center, real or purely imaginary, and set $u_\pm=\ell\pm ta$. The two independent solutions $u_\pm^{s+1}$ of the recurrence give
$$
 \begin{aligned}
 Yw&=A_wu_+^{s+1}+B_wu_-^{s+1},\\
 w&=A_wu_+^s+B_wu_-^s,\\
 X_aw&=t(A_wu_+^s-B_wu_-^s).
 \end{aligned} \tag{4}
$$
The second formula follows by inserting $d/r$, the third by inserting $a$. Applying $mYw=92w$ and using independence of $u_+^{s-1},u_-^{s-1}$, each sign occurring with nonzero coefficient satisfies $u_\pm*u_\pm=92u_\pm$. Both squared norms in the bilinear sense are 564.

If $t=0$, use the two solutions $\ell^{s+1}$ and $\frac{d}{dh}(\ell+ha)^{s+1}|_{h=0}$. Write $A,B'$ for their coefficients. Inserting $d/r$ gives the same coefficients at degree $s$. Put $R(v)=v*v-92v$. The equation $mYw=92w$ becomes
$$
 A R(\ell)\otimes\ell^{s-1}+
 B'\left[(2F_\ell-92I)a\otimes\ell^{s-1}
     +R(\ell)\otimes\frac{d}{dh}(\ell+ha)^{s-1}\big|_{h=0}\right]=0 .
$$
If $B'\ne0$, independence in the last $s-1$ slots gives $R(\ell)=0$, then $F_\ell a=46a$, impossible. Thus only the first solution occurs and $X_aw=0$.


## 3. Separating the mixed centers

For $t\ne0$ call a center mixed if both signs in (4) occur somewhere on $W_\ell$. All other spaces are already preserved by $X_a$. At every mixed center,
$$
 Q(y)=\ell*\ell+(564-\|\ell\|^2)a*a-92\ell=0,\qquad
 P_1(y)=\ell*a-46a=0 .
 \tag{5}
$$
In particular $h=\operatorname{pr}_H(a*a)/46$ has $(h,\ell)=1$ at every mixed center, by symmetry of the cubic.

Choose a real orthonormal basis of $W'$ adapted to the joint spaces, orthonormal for the given metric on $W'$. Then
$$
 K=\sum_w w\otimes Yw
$$
is fully symmetric. It is symmetric in the last $s+1$ slots. Inserting $c$ in the coordinate slot produces $\sum_w w\otimes X_c w$, symmetric under exchange of the two blocks by self-adjointness. Thus $K$ is also symmetric in the first $s+1$ slots. These permutation groups generate all slot permutations. This holds even if the metric on $W'$ differs from the tensor metric.

Write $D_\ell=\sum_{w\in\mathrm{basis}(W_\ell)}A_w B_w$. Symmetry implies
$$
 \sum_{\ell\ \mathrm{mixed}} t^2D_\ell\,q(y)=0
 \quad\text{for every polynomial }q\text{ of degree at most }2s-1.
 \tag{6}
$$
Indeed compare evaluations with one $a$ in each block to those with both $a$ in the second block. Insert arbitrary vectors of $H$ in all other slots. Pure powers contribute equally. For a mixed term the respective factors before the common product of the $2s-1$ linear evaluations on $\ell$ are $t^2(A_w-B_w)^2$ and $t^2(A_w+B_w)^2$, differing by $-4t^2A_wB_w$. Coordinates from $B$ give the linear functions of $y$ and $h$ pads all unused slots by ones. This proves (6).

In particular if there were no real axis, all nonzero spaces here would have purely imaginary nonzero $t$. Indeed a real common eigenvector also gives an axis by the two contractions in [Circle](Circle.md). Then $B_w=\overline{A_w}$, all centers are mixed, and every term for $q=1$ in (6) is strictly negative. This proves the existence assertion without any bound on $k$.

Now assume $k\le 2s-1$ and $k>0$. At every mixed center $y_0$ with real $t$ the combined Jacobian of (5) has rank $k$. Indeed near $y_0$ take a smooth real choice of nonzero $t$. Then
$$
 R(\ell+ta)=Q(y)+2tP_1(y).
$$
If a direction $b\in B$ kills both derivatives at $y_0$, then
$$
 (2F_{\ell+ta}-92I)\bigl(b-(\ell,b)a/t\bigr)=0.
$$
Invertibility at the real solution implies $b=0$ by orthogonality to $a$.

Select $k$ scalar components $f$ of (5) with invertible derivative there. They have degree at most two, so
$$
 f(y)=L(y)(y-y_0)
$$
for a matrix of affine forms with $L(y_0)=Df(y_0)$, for example $L(y)=(Df(y)+Df(y_0))/2$. The polynomial $\det L$ of degree at most $k$ is nonzero at $y_0$ and vanishes at every other mixed center, since $y-y_0$ is then a nonzero null vector. Substitution into (6) proves $D_\ell=0$ for every mixed center with real $t$. Taking $q=1$ now excludes all purely imaginary nonzero roots as above.

Finally on a mixed space with real $t$, the coefficient functionals $A,B_{\bullet}$ in (4) are nonzero and orthogonal in the dual of the given positive inner product, because $D_\ell=0$. They are therefore independent. Hence $W_\ell$ contains both powers $u_+^s,u_-^s$ by (4), and $X_a$ preserves it. Thus $X_a$ commutes with all of $H$ on $W'$ and on every other central joint space. This proves the hyperplane assertion.


## 4. Disjoint support planes

Suppose the two simple forms have disjoint support planes in the dual space. Choose a dual basis $p^1,p^2,p^3,p^4,\ldots$ adapted to those planes with primal basis $p_1,p_2,p_3,p_4,\ldots$. No orthogonality is needed. In this basis the only potentially nonzero commutators up to sign are $Z'=C_{p_1p_2}$ and $T'=C_{p_3p_4}$, both nonzero.

For $j\ge3$, (1) gives $\partial_{p_j}Z'=0$. Thus $\operatorname{im} Z'$ is contained in the symmetric tensors supported on the two-plane annihilated by $p_3,p_4,\ldots$ under the metric. Its trace-free part has dimension two, since in any orthonormal basis of that plane the components two steps apart sum to zero. As $Z'$ is nonzero and skew, its image has exactly dimension two.

Every $X_{p_j}$ for $j\ge3$ commutes with $Z'$ and preserves its image. A real self-adjoint operator commuting with an invertible skew operator on a two-dimensional Euclidean space is scalar there. Let $E$ be the joint eigenspace for these scalars. It contains $\operatorname{im} Z'$, and is invariant under all $X$, since the first two commute with all the others. The restriction of $Z'$ to $E$ is nonzero, since a skew operator is invertible on its image. Yet on $E$ all operators except possibly the first two are scalar. This contradicts the hyperplane assertion for $k=1$, applied to the restricted space with commuting hyperplane $\operatorname{span}(p_2,p_3,\ldots)$.

This exhausts the possibilities. Under the three tensor hypotheses a noncommuting family must have commutator span of dimension at least three. In particular this strengthens the lower bound for the [order-two construction](PairFailure.md). No bound on the commutator span of an arbitrary candidate is obtained.
