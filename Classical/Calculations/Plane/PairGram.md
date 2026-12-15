# Recovering the symmetric block from two lines

*AI-generated calculation for independent review · 15 December 2026 · [Main result](LineRigidity.md)*

Use right actions over $\mathbb F_3$. Let $A$ be the symmetric matrices with form $(a,b)=\operatorname{tr}(ab)$, $D$ the diagonal matrices and $F=D^\perp$ the off-diagonal matrices. In this argument $U$ denotes the given rotation, including its action $a\mapsto R^{\mathsf T}aR$ on $A$. Write $a_i$ for the symmetric elementary matrix attached to coordinate pair $i$, and put $b_i=B_i+C_i$, $c_i=B_i-C_i$ for its two short combinations. They all have squared norm two.

Suppose the octads are already normalized, so that $x=V$ agrees with the reference $X$ on the octads and the singleton and tensor cycles. Assume the diagonals are fixed pointwise and the pair cycles have the form
$$
 a'_i\longmapsto b_i\longmapsto c_i\longmapsto a'_i
$$
with $a'_i\in A$. Isometry forces the $a'_i$ to be an orthogonal basis of $F$ with squared norms two. We assume the line commutations for $x$ and the separately checked line commutations for $X$.

**Claim.** There is an isometry $G$ on $A$, extended by the identity everywhere else, with $GU=UG$ and $XG=Gx$. It commutes with all the Pauli operations. No individual orientation or identification of the $a'_i$ is assumed.

## 1. Comparing all the Gram entries

For $1\le j\le12$ put $y=U^{-j}xU^j$ and $p=p_{-j}$. The line commutation $x^{-1}py=y^{-1}px$ says that $x^{-1}py$ is self-adjoint. Thus
$$
 (u x^{-1}p,v y^{-1})=(u y^{-1}p,v x^{-1}).
$$
For any two coordinate pairs $i,k$ choose
$$
 u=b_i+\epsilon c_i,\qquad v=(b_k+\delta c_k)U^j
$$
with $\epsilon,\delta\in\{1,-1\}$ so that $uU^{-j}$ and $v$ are outside the original pair labels. Each is twice a signed short symbol. The choice is possible because the two labels at a pair never both rotate to pair labels under the same nonidentity rotation, as checked in [pair_gram.py](pair_gram.py).

The right side is now entirely prescribed. The left side is
$$
 (a'_i,a'_k U^j)+\epsilon\delta (b_i p,b_k U^j)
$$
since $p$ acts trivially on $A$ and $U$ preserves the original three summands. Compare with the same calculation for $X$ to get
$$
 (a'_i,a'_k U^j)=(a_i,a_k U^j).
$$
This holds also at $j=0$ by isometry. Consequently **all** Gram entries agree on the two lists of rotated bases.

Write $O$ for the orthogonal map $a_i\mapsto a'_i$ on $F$. Let $T_j$ act on $F$ by applying $U^j$ and projecting orthogonally back to $F$. The displayed identities say exactly that $OT_j=T_jO$ for every $j$.

## 2. A single test for the radical

The space spanned by all $FU^j$ is the trace-zero hyperplane $H=I^\perp$ in $A$. It contains $F$ and the diagonal projections of $FU^{-1}$ and $FU^{-2}$ together have rank 23. Every member has trace zero. The radical of $H$ is the line of $I$, since $24=0$ in this field. Gram agreement alone therefore needs an extra argument before it gives a well-defined map.

Put $\Pi=\sum_{j=0}^{12}U^j$ on $A$, let $e$ be the diagonal matrix unit at coordinate 2 and let $h$ be the orthogonal projection of $e\Pi$ to $F$. The following small certificate proves that $h O=\eta h$ for one sign $\eta$.

* On $F$, the left kernel of $T_1+T_5$ is a line. Since $O$ preserves it, $O$ acts on it by one sign.
* Starting with this line as $W$, replace $W$ six times by $W+WT_1+WT_2+WT_3$. The dimensions, including the initial one, are $1,4,13,40,98,146,174$. Commutation shows that the same sign acts on every one of these spaces.
* Adjoining $h$ to the last space leaves the rank at 174.

To check the certificate, put $S=R^j$. The entry of $T_j$ from pair $il$ to pair $km$ is $S_{ik}S_{lm}+S_{im}S_{lk}$. The off-diagonal projection of the diagonal unit $E_{rr}U^j$ has entry $S_{ri}S_{rl}$ at $il$. By adjointness its row, transposed and doubled, is the corresponding column of the diagonal projection of $FU^{-j}$. The script uses these formulas and row elimination modulo three.

## 3. Extending the isometry

Prescribe $fU^j\mapsto (fO)U^j$ for $f\in F$. For a relation $\sum_j f_j U^j=0$, its proposed image $d=\sum_j(f_jO)U^j$ is orthogonal to the full image span $H$ by the Gram calculation. Therefore $d=\alpha I$. Applying $\Pi$ fixes $d$, since $13=1$ in the field. With $f=\sum_j f_j$ this gives
$$
 f\Pi=0,\qquad d=(fO)\Pi.
$$
Now $\Pi$ is self-adjoint, so
$$
 \alpha=(d,e)=(fO,h)=\eta(f,h)=\eta(f\Pi,e)=0.
$$
Thus all relations are preserved. The prescription gives a surjective isometry $G_H$ of $H$ commuting with $U$.

For completeness there is a unique orthogonal extension to $A$. Choose $q$ outside $H$ and solve $(q',vG_H)=(q,v)$ for every $v\in H$. The ambient form is nondegenerate, giving a solution unique up to addition of a multiple of $I$. Since $G_H$ preserves the radical and $(q,I)\ne0$, also $(q',I)\ne0$. Adding $tI$ adjusts the squared norm by $2t(q',I)$, so exactly one choice has squared norm $(q,q)$. Sending $q$ to that choice defines the extension. Uniqueness implies that the extension commutes with $U$.

This extension $G$ acts as $O$ on $F$ and preserves $D$ as a subspace. Both moves fix $D$ pointwise. It follows on each of the three terms of every pair cycle and on all remaining blocks that $XG=Gx$.

## Why the diagonal assumption matters

If the diagonal action is omitted and the proposed pair images may range throughout $A$, even equivalence of representations need not follow from all group identities. For the reference solution the line of $I$ is fixed and isotropic. Replace the full space by the quotient $I^\perp/\langle I\rangle$ in the full representation, together with a trivial hyperbolic plane. This construction preserves every word identity of the reference action, the singleton and tensor action, and the entire octad action. To retain the original $U$ choose a hyperbolic plane in $A$ spanned by $I$ and a $U$-fixed isotropic partner. One obtains the partner by averaging a diagonal unit over $U$ and adjusting by a multiple of $I$ as above. Its orthogonal complement in $A$ realizes the quotient there. The Pauli action is trivial on $A$ throughout.

The reference simultaneous fixed space of $Q,U,X$ is one-dimensional. Indeed $Q$ fixes just $A$, $X$ fixes there just $D$, and the $U$-fixed vectors of $D$ are orthogonal to every $FU^j$, hence belong to $\langle I\rangle$. The new space has at least two simultaneous fixed dimensions. So the two actions are inequivalent even though both satisfy all the same prescribed word identities.
