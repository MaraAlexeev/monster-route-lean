# A test that works when there are no currents

Here is a proposed way to distinguish the rank-48 examples using only closed partition functions. The main difficulty is that a closed surface has no slot for us to specify a favorite direction $u$. We will obtain invariant information about all the directions at once.

## A polynomial for the shortest lines

For a unit vector $u$ take $e=a_{uu^t}$, as in the two-state calculation. Let $s=6$ in rank 48 and set $x=\sqrt{s}\,u$. For each antipodal pair of shortest vectors choose either representative $\alpha$. The energy on this momentum line is $h=(u,\alpha)^2/2$, so
$$
t=2s h=(x,\alpha)^2\in[0,36].
$$
For a shortest $x$, integrality and the minimum applied to $x\pm\alpha$ give $t\in\{0,1,4,9,36\}$. Consequently the polynomial
$$
p_6(t)=t(36-t)(t-1)^2(t-4)^2(t-9)^2
$$
is nonnegative throughout the interval and zero at every allowed value. Its sum over shortest pairs vanishes exactly when $x$ is shortest. For the converse every inner product with a shortest vector has to be an integer, since every term must vanish. The shortest vectors generate the lattice, and unimodularity then gives $x\in L^*=L$.

There is also an elementary way to verify that the zero set has no extra points, applicable in both ranks. For $s=4$ use $p_4^{\mathrm{line}}(t)=t(16-t)(t-1)^2(t-4)^2$ instead. Write
$$
r_s(t)=\prod_{j=0}^{s/2}(t-j^2).
$$
The shortest shell is an 11-design. Indeed, harmonic theta series of positive even degree $j\le10$ have weight $n/2+j$ and order at least $s/2$ at infinity. The valence bound is strictly smaller for both $(n,s)=(24,4)$ and $(48,6)$. Odd degrees vanish by symmetry. This uses the [standard weighted theta transformation](https://arxiv.org/pdf/0706.3082#page=2). The ordinary shell counts also follow by expanding the level-one theta series with the required vanishing of the lower shells.

The sum of $r_s((x,\alpha)^2)$ over antipodal pairs is therefore constant on the sphere of squared radius $s$, since the degree in $x$ is at most eight. At a shortest $x$ only the pair $\pm x$ contributes. The constant is $r_s(s^2)$, strictly positive. Whenever the nonnegative polynomial sum vanishes, this identity forces one $t=s^2$, so $x=\pm\alpha$. In rank 24 this argument applies within the chosen Leech oscillator family.

## What can be read from closed surfaces?

In rank 48 let $W$ be either orbifold and $B=W_2$. Let $P$ be the projection in $W_3$ onto $\ker L_1$ along $L_{-1}B$, where $L_j$ are the modes of the **total** conformal vector. The tensors we need on the real symmetric matrix space $B$ are the multiplication cubic and the polarizations of
$$
T_j(a)=\operatorname{Tr}_{W_3}\!\left(P\,o(a)^j\right),\qquad 1\le j\le8,\qquad o(a)=a_{(1)}.
$$
There is a **single** projection in this trace. The modes can mix the two summands of $W_3$. We make no commutation assumption.

At $a=e$, the momentum states and twisted ground states are killed by $L_1$. Their contributions are unchanged. For the oscillator states, $L_{-1}B$ is the symmetric part of the two indices of $h_i(-2)h_j(-1)\mathbf1$, so $P$ is antisymmetrization there. In a basis adapted to $u$ its diagonal entries are zero for equal indices and $1/2$ for distinct indices. The exact result is
$$
\operatorname{Tr}_{W_3}\!\left(P\,p_6(12o(e))\right)
=342\,625\,614\,336+\sum_{\{\pm\alpha\}} p_6((x,\alpha)^2).
$$
The constant is $\tfrac{47}{2}(p_6(12)+p_6(24))+2^{24}p_6(3/4)$. In particular the minimum of this polynomial **on the rank-one projectors** recovers the shortest lines. The unprojected trace has a different constant.

## Why the tensors can be compared

Assume the two closed sewing series agree at every genus. We explain how to read every complete contraction of the above real tensors and the cubic with the weight-two metric.

1. A pair of weight-two insertions joined by a sewing parameter supplies an inverse metric. Three weight-two fields can be reduced to the scalar $(a_{(1)}b,c)$ by a double pole then a fourth-order pole. Weight two is quasiprimary because $W_1=0$.
2. To obtain a paired quasiprimary weight-three insertion, subtract from the weight-three pair **one quarter of the two endpoint derivatives of a weight-two pair**, one derivative at each end. Indeed $L_1L_{-1}a=4a$ on $B$, and $L_1$ is adjoint to $L_{-1}$ for the invariant form. This removes the inverse metric of the derivative subspace. It avoids treating descendants as quasiprimary fields under inversion.
3. Hold one end of this pair fixed. Bring the successive weight-two fields to that end, selecting each double pole to apply $a_{(1)}$. Close against the other end with a sixth-order pole. Since the closing field is quasiprimary, the scalar is the invariant pairing up to the universal weight-three sign. This also holds if the state being paired with it has a descendant component, by taking the quasiprimary field first in the two-point formula. The result is the displayed projected trace, with symmetrization giving its polarization.
4. Allocate a pair for every tensor contraction and a separate weight-three pair for each trace. Collapse the clusters successively down to scalars. All operations are Laurent coefficients or derivatives on the freely varying sphere points. Equality of all the closed series therefore gives equality of all the complete contractions.

The tensors are real on real symmetric matrices by the oscillator, momentum and twisted descriptions. The [first fundamental theorem for the orthogonal group](https://arxiv.org/abs/1207.5889) expresses invariant polynomials by complete contractions. Such polynomials separate real compact-group orbits. For example, on the union of two disjoint compact orbits approximate a function equal to 0 and 1 respectively by polynomials, then average over the group. Thus one orthogonal map must take the cubic and **all** the displayed tensors to their counterparts simultaneously. Preserving the cubic and metric preserves the algebra. The preceding matrix argument then gives an orthogonal map between the original 48-spaces carrying the shortest lines to the shortest lines. This contradicts nonisometry.

This argument predicts a difference at some finite genus. It does not specify that genus. Eight is the largest number of weight-two operators inside a single trace. A scalar contraction can require many traces, hence many handles. This distinction is a useful point for independent review.
