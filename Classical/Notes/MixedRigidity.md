# The missing products are fixed up to one sign

[Why a rotation matters](ThreePieces.md) · [A failed shortcut](PairingControl.md) · [Research plan](../ResearchPlan.md)

**Proposed classical lemma for independent review.** Assume the common algebra and its actions on the three pieces are already the ones in the Leech construction, at weight two. Then the second, third and fourth trace identities force all the remaining products up to one sign. Reversing one entire piece removes the sign. This gives a way to check the rotation at weight two without using associativity of vertex operators for the missing products.

Here is the idea. Fix a lattice state. Multiplication by it must commute with many already known operators. Only two numbers remain. A length measurement fixes them up to a simultaneous sign. Products of three neighboring states force the signs for different lattice states to agree.

This starts **inside a specified decomposition**. We do not know how to deduce that decomposition for an arbitrary theory. The existence of the triality symmetry in Moonshine is classical. The question here is how much of the table forces it.

## 1. Exactly what is supplied

Use the real weight-two product $uv=u_{(1)}v$ with its positive invariant inner product. Take the orthogonal grading $U,A,B,C$ by the four-group, with $U$ neutral and containing the conformal vector. Assume all products involving $U$ are fixed as in the reference algebra. Invariance fixes the products inside each letter as well, since they land in $U$. Only the tensor $(ab,c)$ for $a\in A,b\in B,c\in C$ is missing.

Compare a second real commutative graded product with the same invariant metric and the same specified data. Require the [Norton trace identities in Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) through four factors in both tables. We use only the following consequence. For inputs in $K=U\oplus A$, traces of products of two, three or four multiplication operators agree. The right sides of those trace formulas involve only products and pairings inside $K$. In fact equality of just the indicated traces below suffices.

Write $W=B\oplus C$. Multiplication by $K$ preserves $K$ and $W$. Its action on $K$ is unchanged, so **the same traces agree on $W$**. Denote multiplication restricted to $W$ by $M$. A superscript 0 marks the reference.

Here are the reference coordinates used in the proof. See [Seysen, §§5, 9 and formulas (10.1.6)–(10.1.7)](https://arxiv.org/pdf/2002.10921#page=33) and the [lattice description](FollowTheTurn.md). Common nonzero normalization factors on individual momentum lines do not affect the proof.

* Let $\Lambda$ be the Leech lattice, $E=\mathbb R\Lambda$, $b$ a frame vector of squared length eight and $L=\{y\in\Lambda:(b,y)\text{ even}\}$. For a norm-four momentum (squared length four) write $v_x$ for a chosen nonzero real vector on its even line. The $v_x$ for $x\notin L$, up to $x\sim -x$, form a basis of $A$. Those for $x\in L$ belong to $U$.
* Write $W=E\otimes S$ with $\dim S=4096$. The real orthogonal matrices $\gamma_y$ on $S$ have labels in $\Lambda/2\Lambda$, multiply up to sign by adding labels, commute up to $(-1)^{(y,z)}$, and square to $(-1)^{(y,y)/2}I$. These are the standard extraspecial group matrices. The two letters in $W$ are the eigenspaces of $I\otimes\gamma_b$. Equivalently this choice of frame sign has character $(-1)^{(b,y)}$ on the inherited momentum lines.
* Oscillators in $U$ act on $W$ by all $H\otimes I$ with $H$ a symmetric operator on $E$. Indeed the rank-one energy in a unit direction $h$ acts by $I/16+P_h/2$, where $P_h$ projects to that line. Summing over an orthonormal basis gives a nonzero scalar and rank-one projections span the symmetric operators.
* For nonzero constants $c_y$ the reference table on every norm-four line is
  $M^0_{v_y}=c_y(I-8P_y)\otimes\gamma_y$.
  Here $P_y=yy^t/4$. For $y\in L$ this is specified data. Outside $L$ only the **reference** is assumed to have this formula.

## 2. A commutator test

Fix $x\notin L$ of norm four and put $D=M_{v_x}$. If a known symmetric operator $J=M_u$ for $u\in U$ commutes with $D^0$, it commutes with $D$. Indeed,

```math
\|DJ-JD\|_{\rm HS}^2=2\operatorname{tr}(D^2J^2)-2\operatorname{tr}(DJDJ).
```

Both traces agree with the reference. Positivity is essential here.

First take all symmetric oscillator operators preserving the line $\mathbb R x$. Commutation with the projection onto that line eliminates the off-diagonal blocks. On its perpendicular space, commutation with all symmetric matrices makes every oscillator direction equivalent. In an orthonormal basis, use the diagonal projections and then the symmetric exchanges. Thus

```math
D=(I-P_x)\otimes Q+P_x\otimes R
```

for symmetric $Q,R$ on $S$. Both anticommute with $\gamma_b$ because $A$ interchanges $B,C$.

Next take all $J=M_{v_y}$ with $y\in L$ of norm four perpendicular to $x$. They commute with $D^0$, since the projections are perpendicular and the signs commute. Their oscillator factors are invertible and preserve the line of $x$. Hence $Q,R$ commute with every such $\gamma_y$.

**The perpendicular momenta span $\langle b,x\rangle^\perp$ modulo two.** Here and below perpendicularity modulo two uses the lattice pairing. In the [frame coordinates](FollowTheTurn.md) write $x=\sum\alpha_i/4-\alpha_k$ with mutually perpendicular roots of squared length two. Orienting roots by the signs of the word of $x$ gives these coordinates without changing the parity condition on the octads. The following vectors all belong to our set.

* Take $\alpha_i-\alpha_j$ for $i,j\ne k$.
* For each octad take $\tfrac12\sum_{i\in O}\pm\alpha_i$. Off $k$ use four signs of each kind if the octad avoids $k$. If it contains $k$, take plus at $k$ and five plus and two minus on the rest. These choices give inner product zero with $x$ and an even number of minus signs.

The first family pairs to zero modulo two with itself. Its pairings with the second family record the differences between positions $i,j$ of the octad indicators. This matrix has binary rank 11. The octads span the 12-dimensional binary Golay code and differences away from $k$ lose just the all-ones word, by even parity. See the [finite check](check_mixed_rigidity.py). Hence the combined span has dimension at least 22. It lies in the indicated perpendicular space of dimension 22, since $(b,x)$ is odd and the lattice is unimodular.

The $2^{24}$ matrices $\gamma_y$ form a basis of $\operatorname{End}(S)$. They have distinct characters under conjugation, by nondegeneracy, and their number is $4096^2$. Thus $Q,R$ lie in the span of the four matrices labelled $0,b,x,b+x$. Anticommutation removes $0,b$. Symmetry removes $b+x$, whose matrix squares to $-I$. We have proved

```math
D=(q(I-P_x)+rP_x)\otimes\gamma_x.
```

## 3. From two numbers to one sign

Use a known oscillator operator $J=zz^t\otimes I$ for arbitrary $z\in E$. Equality of $\operatorname{tr}(DJDJ)$ in the two tables gives, after dividing by $4096$,

```math
\big(q\|(I-P_x)z\|^2+r\|P_xz\|^2\big)^2
=c_x^2\big(\|z\|^2-8\|P_xz\|^2\big)^2 .
```

Two real polynomials with equal squares are equal up to a single sign. Thus $M_{v_x}=\epsilon_x M^0_{v_x}$ for $\epsilon_x=\pm1$.

For two momentum lines of $A$ choose representatives with $(x,y)=2$. Then $z=y-x$ has norm four and lies in $L$. Compare the trace of $M_{v_x}M_{v_y}M_{v_z}$. The reference spin factor is $\pm I$ because the three labels add to zero modulo two. The oscillator trace is

```math
\operatorname{tr}\big((I-8P_x)(I-8P_y)(I-8P_z)\big)
=24-24+64(3/4)-512(-1/8)=112 .
```

Indeed the three signed cosines are $1/2,1/2,-1/2$ in some order. The nonzero trace forces $\epsilon_x\epsilon_y=1$. All lines are connected by these moves, as [changing position and flipping octads](FollowTheTurn.md#from-lines-to-vectors-in-at-most-three-products) shows. So the whole missing tensor agrees with the reference up to one sign. Changing the sign of $A$ preserves all specified products and corrects that sign.

## 4. What this buys for the rotation

Suppose there is an isometry preserving the grading up to a three-cycle and carrying all products involving $U$ to the corresponding products. Pull the multiplication back along it. The two tables have identical specified data and satisfy the trace hypotheses. The proof shows that reversing one letter if needed makes the isometry preserve **every** weight-two product.

**An order-three choice removes even the sign.** Suppose $r$ is a real isometric automorphism of $U$ at weight two, $r^3=1$, and we know complex intertwiners implementing $r$ between consecutive letters for the $U$ actions. These actions are by real symmetric matrices. For an invertible intertwiner $P+iQ$, some real $t$ makes $F=P+tQ$ invertible since its determinant polynomial is nonzero at $i$. The operator $F^t F$ commutes with the source action by symmetry. Thus $F(F^t F)^{-1/2}$ is a real isometric intertwiner.

Choose the first two isometries in the cycle this way and take the inverse of their composite for the third. It implements $r^{-2}=r$. The resulting map $s$ has cube one and carries the common products correctly. Its pullback acts by a common sign on the nonzero mixed tensor, viewed as a symmetric trilinear form supported on the six orderings of $A,B,C$. Applying the pullback three times shows the sign has cube one. Hence it is positive. **Once the common actions cycle, preserving multiplication requires no further choice of signs in this order-three construction.**

For the [example lattice state](FollowTheTurn.md#one-example), the preserved coordinate energies are $9/16$ at one position and $1/16$ elsewhere. They force the oscillator in its twisted image to occupy that one position. The other line labels can be recovered by the commuting tests in that note. This argument fixes the compatibility of the products once the common action has been identified.

The lattice, spin representation, grading and matching actions are inputs. In particular the proof uses the known reference formula in trace comparisons. It does not independently construct Moonshine, force the grading from a general algebra, or extend a weight-two map to a whole vertex algebra. A [second argument](ThirdTrace.md) removes the fourth traces using a weighted graph. For a pullback by the rotation its trace hypothesis follows from the global third trace law. The [seven-dimensional control](PairingControl.md) explains why invertibility alone is much weaker.

[Licenses and attribution](../../LICENSING.md)
