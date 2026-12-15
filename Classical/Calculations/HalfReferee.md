# Independent review of the half bound

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Verdict.** I accept the argument in [Half](Half.md), including its short numerical finish. Under the stated positive real hypotheses and the four mixed primary trace laws it proves $\tau^2>1/2$. In particular there is a whole two-plane circle with the strict inequality. A zero of the cubic on that circle gives $A>1/2$. This leaves the much higher threshold for a perpendicular pair open.

I used the existing derivations of Norton, the cubic bound and the fifth trace on repeated inputs in [Foundations](../Reconstruction/Foundations.md). I did not rederive the graph norm proving the fifth law there. My checks of the mixed fifth moments below start with its cyclic tensor formula, allowing the alternating ambiguity. Every word needed here contains a repeated letter.

## The positive index and defect

The critical point argument in [Antipodal](Antipodal.md) works also when the second eigenvalue has multiplicity. For a simple largest eigenvalue it differentiates the smaller eigenvalue on the fixed two-plane through a chosen second eigenvector. For a multiple largest eigenvalue it uses the entire top space. In that case Norton gives closure of that space once the maximizing argument gives $y^2=\tau y$. The normalized unit of the resulting subalgebra is a strict local minimum of its sphere cubic, so the complementary nonzero idempotents used there exist. This gives $xp=ux$, $p=x^2$ and $p\notin\mathbb Rx$ in both cases.

Use the notation of Half. At this point the sphere gradient of $H^2$ itself vanishes. Thus the Hessian on the smooth quintic cut is the restriction of the sphere Hessian, without a curvature correction from the cut. The cut is smooth since $\nabla g_u=Kv$ and $(Kv,v)=\delta+2uU>0$. The cut tangent space has codimension two in the ambient space. The orthogonal vectors $x,v$ give two positive directions, with no cross term since $Kx=2ux$. This proves the precise index and the bound $\|X\|_{\rm op}=\sqrt u$.

On $x^\perp$, $R\ge lww^t$ and $X^2\ge uvv^t/U$ hold separately by spectral decomposition when $l>u$. The lower comparison on the plane of $w,v$ has determinant $u(l-u)-2lu(w,v)^2/U$ and trace $l$. The index forces the determinant to be nonpositive. For dependent vectors the desired overlap bound is immediate. The positive operator $R-X^2$ sends $v$ to $p^2-up$, giving diagonal entry $\delta$ and mixed entry $(l-u)(w,v)$. The claimed defect bound follows, with the case $l=u$ included. No commutation of $R$ and $X$ is used.

## Independent trace calculation

Use $*$ for projected products and full-space multiplication matrices in the traces. In the scalar and primary splitting the off-diagonal block of $L_z$ is $z/\sqrt3$. In a length-five trace a single scalar visit adds $1/3$ to the adjacent chain coefficient in each cyclic position. Two nonconsecutive scalar visits add $1/9$ to the adjacent metric-cubic coefficient. These change $89/3$ to $30$ and $185/9$ to $62/3$ in the [primary rules](../Notes/Local-algebra-next.md). For the length-four trace the same counting gives the adjacent tree and metric coefficients $166,322/3$, with opposite coefficients $-116,40/3$.

For $J=\operatorname{tr}Z^2V^3$ introduce the three trees
$$
\begin{aligned}
A_1&=(z*y,z*(y*y))=(r+t^2)q-3trh,\\
A_2&=(z*z,y*(y*y))=a-2trh+2t^2q,\\
A_3&=(z*y,y*(z*y))=r^2d-2trh+t^2q .
\end{aligned}
$$
Rotating $z,z,y,y,y$ gives the following counts, using $[12|3|45]$ for $(z_1*z_2,z_3*(z_4*z_5))$.

| Cyclic term | $A_1$ | $A_2$ | $A_3$ |
|---|---:|---:|---:|
| $[12\vert3\vert45]$ | 2 | 2 | 1 |
| $[14\vert3\vert25]$ | 2 | 0 | 3 |
| $[15\vert3\vert24]$ | 2 | 1 | 2 |

The weighted counts are $24,38,-2$. The metric-cubic part is $(62nq+164bh+134rd)/3$. Substitution recovers exactly the displayed $J$. For $Z^4V$ the independent cyclic count gives the trees $12(z*z,y*(z*z))+48(z*z,z*(z*y))$ and metric terms $72nd+48bm$, agreeing with the directional derivative in Half.

I expanded the short words and both test matrices independently over rational polynomials. For the centering test the three terms are $\operatorname{tr}KZ^2$, $(2t/5)\operatorname{tr}KZ$ and $(t^2/25)\operatorname{tr}K$. I get the displayed expression, whose smallest rectangle corner is $4346548/15625>278$.

For the second test, put $e=p^2-up=y*y-(r-1/3)y$. Then $(e,y)=\delta$ and $a=r(r-1/3)^2+2(r-1/3)\delta+\|e\|^2$. Keeping both discarded terms gives the exact identity
$$
\boxed{\operatorname{tr}KBB^t=P+C\delta+1368\|p^2-up\|^2+72\|XVZ\|_{\rm HS}^2.}
$$
Here $1368=36\cdot 38$. The last term is the Hilbert–Schmidt square from $72\operatorname{tr}(X^2VZ^2V)$. The norm in the upper estimate is the operator norm. For clarity I recommend explicitly distinguishing these two norms. The order of the factors in $B$ matters. On the radial vector $B^t x=(6u-1)Zx$, and for the other positive eigenvector one can bound $\|B^t\|_{\rm op}$ using $6l-1$. The upper estimate in Half follows.

## Numerical finish

I checked the new short proof directly. At $u=1/3,1/2$ the two values of $P$ are respectively
$$
456+1032t^2-7200t^4,\qquad 34+7314t^2-21600t^4 .
$$
Separate concavity gives $P\ge34+6400t^2$, including equality at $u=1/2,t=0$. The lower estimate on $CU/2$ is valid, with minimum of the stated minorant $309.76$. The maximum of $D$ is $863.320544$ at $l=2.84$. The square completion costs at most $5041/8650<0.59$ times $D$. Multiplying by $l^2$ gives exactly the five coefficients in Half. The last parenthesis is decreasing and is $2.930656$ at $2.34$. Hence the final comparison is strict.

As a separate check I expanded the original three-variable certificate directly from the trace expressions and used rational de Casteljau subdivision of its Bernstein array of degrees $(6,4,5)$. With coordinates cycled in the order $(u,t,l)$ and lower halves denoted by 0, the seven terminal paths were `0`, `1000`, `100100`, `100101`, `10011`, `101`, `11`. The smallest terminal coefficient was $544109/180000$ on `100100`. The elementary proof suffices on its own.
