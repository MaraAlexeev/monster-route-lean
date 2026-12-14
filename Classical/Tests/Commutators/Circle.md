# A single independent commutator is impossible

The [matrix construction](VectorSelector.md) asks for coordinate operators that commute. With a positive inner product, their commutators cannot span exactly one dimension. We give a version that allows any construction of the operators.

## Statement

Use the primary space $P$ from [the cubic calculation](AxisCubic.md). Write $m$ for multiplying two tensor slots, $\operatorname{tr}$ for contracting two with the metric, and $\partial_c$ for inserting $c$ in a single slot without a degree factor.

For any integer $s\ge2$, take a nonzero subspace $W\subseteq\operatorname{Sym}^sP$ with a positive definite inner product, which can differ from its tensor inner product. Let $X_c$ be self-adjoint on $W$ and linear in $c\in P$. For an orthonormal basis $e_i$ of $P$, write $X_i=X_{e_i}$. Assume for all $w\in W$
$$
 Yw=\sum_i e_i\otimes X_iw\ \in\operatorname{Sym}^{s+1} P,\qquad
 mYw=92w,\qquad \operatorname{tr}Yw=\frac{564}{92}m w .
$$
For $s=5$ these hypotheses follow from §5 of the matrix construction with its commutator condition omitted, provided $M$ is positive semidefinite. Use $W=\operatorname{im}M$ with the inner product from §4. To see the trace identity, multiply two disjoint pairs of $Yw$ away from the coordinate slot. The hypothesis on $m m$ gives $(92^2/564)\operatorname{tr}Yw$. Symmetry also allows multiplying the coordinate slot with the next slot first. This gives $92m w$.

**Claim.** If all commutators $[X_a,X_b]$ together span at most one dimension, then they vanish. This applies in particular if $\dim\ker(m|_W)\le2$.

Consequently a real joint eigenvector $w$ exists, say $X_i w=v_i w$. Then $Yw=v\otimes w$ is symmetric and nonzero. Hence $w$ is proportional to $v^{\otimes s}$. The two contraction identities give $v*v=92v$ and $(v,v)=564$. The [three-input test](../ThreeInputs/ThreeInputs.md) leaves exactly 96,256 dimensions missing.

## Reduction to a plane

Symmetry of $Yw$ gives
$$
 m X_c w=92\partial_c w,\qquad
 \partial_a X_b w=\partial_b X_a w.
$$
Thus all commutators have image in $\ker(m|_W)$. Being skew-adjoint, they vanish on its orthogonal complement. Skew operators on a space of dimension at most two span at most one dimension, proving the stated dimension test once the claim holds.

Suppose every commutator is a scalar multiple of a single nonzero commutator $Z$. Put the resulting alternating form on $P$ in orthogonal two-dimensional blocks. If two blocks are nonzero, each basis operator $X_i$ commutes with $Z$, since $Z$ can be expressed as a multiple of the commutator from a block disjoint from $i$. Cyclicity of trace would then give $\operatorname{tr}(Z^2)=0$, impossible for a nonzero skew operator.

Thus a single plane $U$ with orthonormal basis $a,b$ supports the form. For $c\perp U$, all $X_c$ commute with every operator in the family. Choose a simultaneous real eigenspace $W'$ of these central operators on which $Z$ acts nontrivially. It is invariant under every $X_i$. Write $X_c|_{W'}=(c,\rho)I$ for $c\perp U$, with $\rho\in U^\perp$.


## The two trace-free directions

For $w\in W'$ and $c\perp U$,
$$
 92\partial_c w=(c,\rho)m w .
$$
Thus $W'$ is supported on $U+\mathbb R\rho$. The kernel $L=\ker(m|_{W'})$ lies in $\operatorname{Sym}^s U$. Every commutator has trace-free image, since
$$
 \operatorname{tr} X_c X_e w=\tfrac{564}{92}\partial_c m X_e w
 =564\partial_c\partial_e w.
$$
Here the first insertion on the right is in the product slot. The space of trace-free symmetric tensors of order $s$ on a plane has dimension two. In the $s+1$ coordinates indexed by the number of $b$ slots, taking a trace adds entries two places apart, giving $s-1$ independent equations.

Since the nonzero skew operator $Z|_{W'}$ has rank at least two with image in $L$, its image is this entire trace-free space and lies in $L$. Put $z=a+ib$. Its tensor power $z^{\otimes s}$ belongs to the complexification of $L$, so $z*z=0$. Thus
$$
 a*a=b*b=g,\qquad a*b=0,\qquad g\perp U,
$$
where the orthogonality follows by symmetry of the cubic. If $\rho=0$, then $Yw$ is supported on $U$ and the product slot in $mYw$ is perpendicular to $U$. This contradicts $mYw=92w$ on $W'$.

## Why the radius is real

Write $r=\|\rho\|>0$ and $d=\rho/r$. For $w\in W'$ the preceding identities imply
$$
 m w=\frac{92}r\partial_d w,\qquad
 \operatorname{tr}w=\frac{564}{r^2}\partial_d^2 w,\qquad
 \partial_d X_c w=r\partial_c w.
$$
The middle identity follows by inserting $d$ into $\operatorname{tr}Yw=(564/92)m w$, in the product slot on the right.

The same trace identity gives
$$
 m\sum_i X_i^2w=92\sum_i\partial_{e_i} X_iw
 =92\operatorname{tr}Yw=564m w .
$$
The subspace $L$ is proper in $W'$, since otherwise $mX_i w=92\partial_{e_i}w$ would force every $w\in W'$ to vanish. Test the last display on a nonzero $w$ in the orthogonal complement of $L$ within $W'$, taking the inner product in $W$ against the difference before applying $m$. It gives
$$
 (564-r^2)\|w\|_W^2=\|X_aw\|_W^2+\|X_bw\|_W^2\ge0 .
$$

## The forbidden eigenvalue

Write $z^j$ for tensor powers in this paragraph, with $z^0=1$. For any $w\in W'$ expand the two multiplied slots in the basis $a,b,d$ and use the trace formula to get
$$
 m w=
 \left[d*d+(564/r^2-1)g\right]\otimes\partial_d^2w
 +2\sum_{c=a,b}(d*c)\otimes\partial_c\partial_d w .
$$
Take $w=X_a z^s$. Then $\partial_d w=r z^{s-1}$ and $\partial_d^2w=0$. Comparing with $m w=(92/r)\partial_d w$ gives $2(\rho*z)\otimes z^{s-2}=92 z^{s-1}$. Therefore $\rho*c=46c$ for every $c\in U$.

Now take $w=X_a^2 z^s$, so $\partial_d^2 w=r^2 z^{s-2}\ne0$. In the expansion, the mixed sum is precisely the component of $(92/r)\partial_d w$ with first slot in $U$. The remaining term must equal $(92/r)d\otimes\partial_d^2 w$. This yields
$$
 \rho*\rho+(564-r^2)g=92\rho .
$$
For every unit $u\in U$, the real vector $x=\rho+\sqrt{564-r^2}\,u$ then satisfies $x*x=92x$ and $(x,x)=564$. For positive radius this would give an entire circle of axes. To cover radius zero too, set $u=a$. Then $F_x b=46b$, impossible because the [axis spectrum](AxisCubic.md#1-the-equation) is $92,-2,22,1$.

This excludes the single independent commutator. The [order-two construction](PairFailure.md) supplies the three tensor identities in every candidate, but its commutators span [at least three dimensions](TwoForms.md). We lack a construction satisfying all the hypotheses in general. A single unresolved **scalar comparison** in another approach does not mean its commutators span one dimension.
