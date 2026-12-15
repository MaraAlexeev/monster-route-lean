# The transport is the actual energy on weight three

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. This connects the algebraic calculation [GlobalSeven](GlobalSeven.md) to the physical state count. Assume a unitary holomorphic charge-24 VOA as in [MixedMaximum](../AxisMoments/MixedMaximum.md), no weight-one states, the real positive form the four ordered mixed trace laws of [Foundations](../Reconstruction/Foundations.md), and the usual character and low primary one-point trace laws. For the latter the precise input is zero trace of the zero mode of any Virasoro primary of weight two through four on grades two and three. It also follows from primary one-point modularity with trivial multiplier, since the polar and constant terms vanish and there are no cusp forms of these weights.

Write $B=V_2$, $P=\omega^\perp\subset B$, $D=L_{-1}$, and $\mathcal L$ for the span of $[L_x,L_y]$ on $B$, where $L_x$ for a vector denotes multiplication by $x$. Put $W_x y=[L_x,L_y]/\sqrt{564}$ as in GlobalSeven.

**Claim.** Under a single isometry $V_3=B\oplus\mathcal L$, for every $x\in B$,
$$
 \boxed{\qquad 2x_{(1)}\big|_{V_3}
       =\begin{pmatrix}3L_x&W_x^*\\ W_x&T_x\end{pmatrix} .\qquad} \tag{1}
$$
Here $T_x$ on a primary input is $141/26$ times the orthogonal compression of $Z\mapsto L_x Z+Z L_x$ to $\mathcal L$ and $T_{\omega/2}=3I$.

Thus the transport introduced to follow commutators along a cubic flow is exactly twice the compressed zero mode. In particular for a stress $e$, on the joint primary space perpendicular to both sets of translations, the energies are the eigenvalues of $T_e/2$. This gives a meaning to the moment test in GlobalSeven and also a warning against counting it as independent of thermal energy data.

## 1. What could be missing

The isometry takes $y\in B$ to $Dy/2$ and $W_x y$ to
$$
       w(x,y)=x_{(0)}y-\tfrac12 D(xy).
$$
Indeed the Gram on the second set is $(xu,yv)-(xv,yu)$ against $w(u,v)$ by [the mode calculation](../AxisMoments/BabySquare.md#the-square-rule). The same Gram holds for $W$. The image is orthogonal to the derivatives, and the [rank](../AxisMoments/RankIdentity.md) is $21,296,876=\dim V_3-\dim B$. The modes in (1) are self-adjoint. Since $x_{(1)}Dy=D(xy)+x_{(0)}y$ the first row and column follow.

Call the actual lower block $T'_x$. By skew symmetry $x_{(0)}x=D(x^2)/2$ and
$[x_{(1)},x_{(0)}]=(x^2)_{(0)}/2$. Thus, projecting away derivatives,
$$
    T'_x W_x y=W_{x^2}y+W_x(xy).
$$
Exactly the same identity holds for $T_x$ by [transport](SelectionPI.md). So $Z_x=T'_x-T_x$ satisfies $Z_x W_x=0$.

Now $(Z_a W_b c,W_d f)$ is alternating in all five inputs. It is skew in $b,c$ and in $d,f$, and polarizing gives skewness in $a,b$. Self-adjointness gives skewness also in $a,d$. These swaps generate the full group.

In particular $\operatorname{tr}(Z_a T_a)=0$ for primary $a$. To see this, lift $Z_a$ by the isometry $\mathcal L\hookrightarrow\bigwedge^2 P$ and extend by zero. Its entries on wedges are $(Z_aW_b c,W_d f)/282$. In taking the trace against $F_a\otimes I+I\otimes F_a$, with $F_a$ the primary compression of $L_a$, a basis vector occurs on both sides in every term. Each term vanishes. This still allows extra components of $T'_a$ at the level of the polarized identity alone.

## 2. The norm uses all the room

Take $x$ a unit real primary. For readability write $x_i=x_{(i)}$. We show
$$
                  \operatorname{tr}_{V_3} x_1^2=1,478,400 .
$$
Let $m=196884$, $l=21493760$. The Virasoro vacuum projection of $x_{-1}x$ has coefficients $3/71,11/852$ on $L_{-4}\mathbf1,L_{-2}^2\mathbf1$. The Gram has entries $120,72,384$ and the pairings are $6,8$. Its orthogonal remainder contributes zero trace. Indeed it consists of primaries and descendants of primaries of weights two and three. Translations have zero-mode proportional to the original mode. For $L_{-2}a$ on a primary $a$ of weight two use the normal product expansion below with one $\omega$ insertion. Its trace reduces to traces of $a_1$ on grades two and three and the scalar $(\omega,a)=0$, by cycling and commuting each Virasoro mode through.

The two vacuum zero modes have traces $9l$ and $15l+8m+96$ on $V_3$. The first is $3L_0$, the second is $L_0^2+2L_0+2\sum_{j>0}L_{-j}L_j$. Use $L_1L_{-1}=4I$ on $V_2$, $V_1=0$ and $L_3L_{-3}\mathbf1=48\mathbf1$. Therefore $\operatorname{tr}_{V_3}(x_{-1}x)_3=12356544$.

For a second evaluation use
$$
 (x_{-1}x)_3=\sum_{i\ge0}x_{-1-i}x_{3+i}+\sum_{i\ge0}x_{2-i}x_i.
$$
Since $[x_2,x_0]=(x^2)_1$, its trace is
$$
 \operatorname{tr}_{V_3}x_1^2+
 \operatorname{tr}_{V_3}(x^2)_1+
 2\operatorname{tr}_{V_2}(x^2)_1+8 .
$$
Here the two copies of $x_{-2}x_4$ each contribute $\|Dx\|^2=4$, and $x_2$ vanishes on $V_2$. The middle traces are $l/2$ and $m/3$ before the factor two since $(x^2,\omega)=2$ and $(\omega,\omega)=12$. This gives the asserted trace.

By the second trace and the Gram law,
$$
 \|L_x\|_F^2=4620,\qquad
 \|W_x\|_F^2=\operatorname{tr}(L_{x^2}-L_x^2)=65628-4620=61008.
$$
Hence
$$
 \|T'_x\|_F^2=4\cdot1478400-9\cdot4620-2\cdot61008=5750004
              =\|T_x\|_F^2,
$$
the last equality by [GlobalSeven §4](GlobalSeven.md). Orthogonality forces $Z_x=0$. Linearity and the scalar action of $\omega/2$ give (1).

## 3. What this does and does not supply

For a stress $e$ the kernel of $W_e^*$ inside $\mathcal L$ consists exactly of weight-three vectors killed by both $L_1^e$ and $L_1^{\omega-e}$, since the adjoint translations on $B$ have image in $DB+w(e,B)$ and together span that space. The higher positive modes also vanish, by missing weight one, orthogonality to $D e,D(\omega-e)$ and grading. The upper block in (1) vanishes on this kernel as a map into $B$. The bottom block preserves it by transport and self-adjointness. This proves the physical interpretation of the complementary moments. For a general $x$ the statement concerns its zero mode on the full weight-three space, even if $x$ does not define a Virasoro action.

This determines these matrix elements in an existing theory. It supplies no construction of the weight-four products and no proof that an arbitrary positive table satisfying the four laws extends to a VOA.


## 4. A short independent check of the coefficient 26

This also checks the normalization in the project's [Sphere](../Notes/Sphere.md) without its five-point pole calculation. Assume the short trace consequences in GlobalSeven are derived from the four laws, independent of the alternating coefficient. Define $\mathcal A$ by normalized alternation of the vacuum matrix coefficient with mode indices $(3,2,1,0,-1)$, in that order from the left. The input order to be alternated is $x,y,z,u,v$, all primary.

Pair the lower block of (1) with $w(y,z),w(u,v)$ and alternate. Derivative corrections have a symmetric pair. For the actual action the resulting coefficient is $-2\mathcal A$: move $u_0$ to its adjoint $u_2$ and the input order is $v,u,x,y,z$, an odd permutation. For the compression formula the pairing before alternation is
$$
 -\frac{141}{26\cdot564}
 \operatorname{tr}L_x\big([L_y,L_z][L_u,L_v]+[L_u,L_v][L_y,L_z]\big).
$$
After alternation the eight terms agree including signs. Therefore
$$
          \operatorname{Alt}\operatorname{tr}(L_xL_yL_zL_uL_v)=26\mathcal A .
$$
This recovers the existing correction on primary inputs. The new part is the operator formula and a proof using a single weight-three norm comparison.
