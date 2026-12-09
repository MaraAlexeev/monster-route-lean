# Inversion from three holomorphic extensions

*Private alternative for formalization. The main paper uses EMS directly. The first version passed an independent internal review. The last calculation has since been shortened. The independently reviewed [one-cube argument](OneCube.md) reduces the three auxiliary extensions to one when the holomorphic source is given.*

The main [paper](PaperProof.md) uses the published split $S$ matrix. This note derives that matrix at prime order from less modular theory. It trades the Verlinde formula and categorical normalization for three applications of the **same isotropic extension theorem** already needed for subdivision and reflection. This is potentially useful in Lean because the holomorphic one-point transformation is available. It leaves the construction of the extensions open in Lean.

Let $p$ be prime, $D=\mathbb F_p^2$, and $U$ a strongly rational VOA of central charge 24. Suppose its inequivalent simple modules $W_{ij}$ exhaust the simples, have the split fusion rules and weight residues $ij/p$, and only the vacuum has lowest weight zero. All the other lowest weights are positive. Assume the untwisted axis is quiet, as it is in §6. Write $C_{ij}(v,\tau)$ for the ordinary one-point traces with the $-1$ shift and put

$$
F_{ab}(v,\tau)=\sum_j e(bj/p)C_{aj}(v,\tau),\qquad e(t)=\exp(2\pi i t).
$$

Use row vectors $x=(a,b)$. Translation acts on these labels by right multiplication by $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$, by the weight residues alone. We prove that inversion acts by $S=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.

## Three invariant forms

For $r=2,3$ the tensor power $U^{\otimes r}$ has the product grid, with weight residues given by the sum. The tensor checks are those of §4 of the paper. In particular a tensor simple has positive lowest weight whenever one factor is nonvacuum. For a subspace $B\subseteq\mathbb F_p^r$ use the support

$$
\{(a,j):a\in B,\ j\in B^\perp\},
$$

where orthogonality here uses the dot product. This subgroup is isotropic and has size $p^r$, so it is its own orthogonal complement. [EMS, Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=11) supplies a strongly rational holomorphic extension on this support.

The trace on the extension of a pure tensor insertion is the sum of the products of the corresponding traces. For ordinary homogeneous insertions only terms preserving each separate grade can contribute to a trace, so each factor must act by its zero mode. Extend by linearity. The square grading adds on pure tensors since the inclusions are conformal.

For square-homogeneous $v$ of weight $k$ put $G(v,\tau)=\tau^{-k}F(v,-1/\tau)$. On each **holomorphic extension**, inversion acts on the whole one-point functional by a single scalar, common to every insertion. Apply [Dong–Li–Mason, Theorems 5.4 and 10.1](https://arxiv.org/pdf/q-alg/9703016#page=43) with both automorphisms trivial. The extension is rational and $C_2$-cofinite and has just one simple module. Evaluate the vacuum trace at $i$, which is fixed and gives a strictly positive character. This forces the scalar to be one. Thus the trace sum above is unchanged on replacing every $F$ by $G$.

Explicitly the trace sum is
$$
|B|^{-1}\sum_{a,b\in B}\prod_{s=1}^r F_{a_s b_s}(v_s,\tau)
$$
by character orthogonality. Take respectively the diagonal line in two variables, the diagonal line in three, and the plane $a_3=a_1+a_2$ in three. After clearing the factors $|B|$, the invariant forms on the three independent test vectors $f,g,h$ are

$$
\sum_x f_xg_x,\qquad \sum_x f_xg_xh_x,\qquad
\sum_{x,y} f_xg_yh_{x+y}.
$$

## Why the transformation is linear on the labels

Near the cusp the $F(v,\tau)$ span $\mathbb C^D$ as square-homogeneous $v$ varies. Indeed the simple tops are inequivalent simple modules for the semisimple Zhu algebra by [Dong–Li–Mason, Theorems 7.2 and 8.1](https://arxiv.org/pdf/q-alg/9509005#page=23) with trivial twist. Lift their central idempotents to $U$. Divide each row of the trace matrix by its leading power of $q$. Its limit at $i\infty$ on these lifts is diagonal with nonzero dimensions. Decompose the lifts into finitely many square weights and use the invertible finite Fourier transform. This argument needs insertions because ordinary characters can coincide.

The first, complex bilinear, invariant form gives a unique isometry taking each $F(v,\tau)$ to $G(v,\tau)$. To see this, use a basis of test columns. The images have the same nonsingular Gram matrix and the pairings determine the image of every other column. The second form then implies that this isometry preserves pointwise multiplication. It permutes the primitive idempotents. The third form, tested on those idempotents, says that the permutation preserves addition. At prime order it is linear on $D$.

On a small open disk with one fixed test basis the isometry depends holomorphically on $\tau$, hence is a constant permutation. By the identity theorem there is a single $g\in\mathrm{GL}_2(\mathbb F_p)$ such that $G_x(v,\tau)=F_{xg}(v,\tau)$ everywhere. One-point holomorphy follows from Zhu for $U$ by [EMS, Theorem 2.1](https://arxiv.org/pdf/1507.08142#page=4), using rationality and $C_2$-cofiniteness. We used no transformation law for its individual modules.

## Which permutation?

The slash action at the integral weight of each test and spanning give $g^2=(gT)^3$, and $g^2$ commutes with $T$. Write $g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$.

If $c=0$, the horizontal labels $(0,j)$ are permuted. In particular $C_{00}=p^{-1}\sum_j F_{0j}$ is invariant under inversion on vacuum insertions. The character $\sum_j C_{0j}=F_{00}$ is invariant too. Thus the sum over $j\ne0$ is invariant. But every exponent in that sum is strictly positive by integrality, positivity and quietness. Its value at $2i$ is strictly smaller than its value at $i/2$. This excludes $c=0$ even at two and three.

Now $c\ne0$. Commutation of $g^2$ with $T$ gives $c(a+d)=0$, so $d=-a$. Inverting the finite Fourier transform, the coefficient of $C_{00}(\tau)$ in $C_{ij}(-1/\tau)$ is $p^{-1}e((a/c)ij/p)$, with the quotient taken modulo $p$. Indeed only the label $(i,-ai/c)$ maps to the horizontal axis, and its trace contains the vacuum once. At $\tau=it$ multiply by $\exp(-2\pi t)$ and let $t\to\infty$. The left side is positive and the unique vacuum gives the displayed number as its limit. Its modulus is $1/p$, so its phase is one. Taking $i=j=1$ gives $a=d=0$.

Finally apply $(gT)^3=g^2$ to $(1,0)$. The two results are $(bc^2,bc(b+c))$ and $(bc,0)$. Since $bc\ne0$, we get $c=1$ and $b=-1$, also at two. Hence $g=S$. Fourier inversion now gives precisely

$$
C_{ij}(-1/\tau)=p^{-1}\sum_{k,l}e(-(il+jk)/p)C_{kl}(\tau).
$$

## Two useful refinements in Lean

The [pointwise argument](VOAProof/PointTests.lean) gives spanning everywhere. A dependence on all insertions at a point would give a linear combination of analytic blocks vanishing there. The differential equations determine the block globally from those values. [Independence](VOAProof/DistinctTests.lean) then kills each coefficient. This also shows why one needs insertions when distinct modules have identical vacuum characters.

The [axis argument](VOAProof/ForceInversion.lean) can avoid reading a complex phase at the cusp. In row one the absolute value at any Fourier index is bounded by its value at index zero. After inversion and multiplication by the inverse vacuum growth, the limit is one for an image on the horizontal axis and zero otherwise. Since $c$ is nonzero there is an index with horizontal image. The maximum at index zero therefore also has horizontal image. This says $a=0$.
