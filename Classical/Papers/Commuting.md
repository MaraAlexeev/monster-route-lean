# From commuting multiplication operators to orthogonal stresses

**Classical research draft · 15 December 2026 · AI-generated for expert review**

## Abstract

For real commutative algebras with the Griess trace data specified below, we compare two maxima. The largest dimension of a subspace whose multiplication operators commute pairwise equals the largest number of nonzero orthogonal stresses summing to the total stress. The proof moves the subspace while preserving commutation and uses a maximum of the cubic to produce the first two idempotents. In particular, two independent commuting primary inputs suffice for a split into at least three parts. The value of the dimension for an arbitrary table satisfying the four laws remains open.

## Hypotheses

Let $B$ be a real commutative algebra of dimension $196884$ with positive invariant inner product and unit $j=\omega/2$ of squared norm three. Write $L_x y=xy$, $P=j^\perp$ and $x*y$ for the projection of $xy$ to $P$. We assume the [four mixed primary trace laws](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) for the projected multiplication operators. We use [their consequences](../Reconstruction/Foundations.md), including Norton's inequality $(x^2,y^2)\ge\|xy\|^2$, the repeated-input fifth trace and the cubic bound $(x^2,x)\le4$ at unit vectors. A stress is a vector $e$ with $e^2=2e$. Its charge is $2\|e\|^2$.

Call a subspace $U\subseteq B$ commuting if $C(y,z)=[L_y,L_z]=0$ for all $y,z\in U$, as operators on **all** of $B$. The vectors need not be idempotents, and their products need not belong to $U$.

**Theorem 1. The maximum dimension of a commuting subspace equals the greatest number of mutually orthogonal nonzero stresses summing to $\omega$.** In primary space the corresponding maximum dimension is one less. More generally, the equality holds inside any unital subalgebra $A$ using its own unit $q$, with stresses summing to $2q$, and commutation still tested on $B$.

The argument turns arbitrary commuting inputs into stress pieces. It need not preserve the original subspace. In particular it makes no claim that every commuting subspace is already in the span of a frame.

## 1. Moving all the inputs at once

The [transport identity, derived in §1 of the determinant paper](SingularSquares.md) implies that for every $x\in B$ there is a linear operator $T_x$ on the skew commutator space such that
$$
 T_x C(x,y)=C(x^2,y)+C(x,xy).
$$
Here $T_x$ is linear in $x$. For primary $x$ use $T_x Z=(141/26)\Pi(L_x Z+Z L_x)$, where $\Pi$ is Hilbert–Schmidt projection onto the span of the $C(y,z)$. Set $T_j=3I$. The scalar extension follows by expanding $x=x_0+t j$.

Polarization gives
$$
  T_x C(y,z)+T_y C(x,z)=2C(xy,z)-C(yz,x)-C(zx,y).
$$
Subtract the cyclic version with $(z,x,y)$ and divide by three. This gives
$$
 C(xy,z)+C(y,xz)
   =\tfrac13\left(2T_x C(y,z)+T_y C(x,z)-T_z C(x,y)\right).
$$
In particular all commutators of a basis evolving by $\dot y=xy$, with $x$ in the evolving span, solve a homogeneous linear system along the path. If they vanish initially, they stay zero. For our use take a basis beginning with $x$ and evolve it by $\dot x=x^2$ and $\dot y=xy$ on all other columns. Local existence and preservation of independence suffice. When the initial span lies in $A$ and contains its unit $q$, then $q+t x(t)$ is the transported image of $q$. Hence the span continues to contain $q$.

## 2. Select the first stress by compactness

Let $k$ be the maximum commuting dimension in a nonzero unital subalgebra $A$ with unit $q$. The case $k=1$ is immediate. Every maximal space contains its unit provided $L_q$ commutes with $L_y$ on the whole table for $y\in A$. This holds because $(j-q)y=0$ and $j-q$ is idempotent, so equality holds in Norton.

Among all commuting $k$-spaces in $A$ containing $q$, and all unit $x$ in them perpendicular to $q$, maximize $(x^2,x)$. This is a closed subset of the flag space, hence compact. Apply the motion above for a short time, then project its first column perpendicular to $q$ and normalize. The new unit vector belongs to the transported space. Its velocity at zero is
$$
 v=x^2-\frac{q}{\|q\|^2}-(x^2,x)x .
$$
The cubic derivative is $3\|v\|^2$, so $v=0$. The plane spanned by $q,x$ is a unital algebra with $x$ satisfying a quadratic relation with two distinct real roots. Thus $q=q_1+q_2$ for two nonzero orthogonal idempotents in that plane.

## 3. Continue on both sides

For each $y$ of the chosen space we have $[L_{q_i},L_y]=0$. Applying this to $q_i$ gives $L_{q_i}^2 y=L_{q_i}y$. Therefore $y=q_1 y+q_2 y$ with $q_i y$ in the subalgebra $A_i=\{z\in A:q_i z=z\}$. These are subalgebras since $L_{j-q_i}$ commutes with multiplication by elements killed by $j-q_i$. They have units $q_i$ and are strictly smaller than $A$.

Elements on opposite sides have zero product and commuting multiplications. Indeed they are at opposite endpoints for $q_1$ in $B$, multiplication by either preserves those endpoints, and their squares are perpendicular. In particular if $y=y_1+y_2$ and $z=z_1+z_2$ commute, then $C(y_1,z_1)+C(y_2,z_2)=0$. The two summands are orthogonal by the fourth-trace formula
$$
 \langle C(u,v),C(s,t)\rangle=564\big((us,vt)-(ut,vs)\big).
$$
Thus each summand vanishes. Each projected subspace is commuting, and their dimensions sum to at least $k$. Induction on algebra dimension now supplies at least $k$ orthogonal nonzero stresses adding to $2q$. In reverse, orthogonal stresses multiply to zero and commute by Norton. They are independent. This proves equality.

## 4. Consequences and limits

* A commuting pair of independent primary inputs is equivalent in existence to a split into at least three pieces. The equality for any number of inputs is stronger than counting the kernel on a single line, since the other inputs also have to commute among themselves.
* For $A=B$, the four laws imply $k\le48$ because every nonzero stress has charge at least $1/2$ and the charges sum to 24. In a unitary VOA, $k\ge35$ forces an Ising piece by the next allowed charge $7/10$. At $k\ge35$ in fact there are at least three Ising pieces, since at most two would cost at least $2/2+33\cdot7/10>24$. Thus 34 independent commuting **primary** inputs suffice for a perpendicular pair.
* In the vertex operator algebra setting, under the additional proposed [signed gap](../AxisMoments/SignedSpectra.md), $k\ge25$ forces an Ising or Potts global maximum since some piece has charge at most $24/25<39/40$. For a first involutory sign in the Potts branch one must also use [Potts rotations](../AxisMoments/PottsRotations.md), which recover Ising vectors and hence a higher global maximum. With these hypotheses, 24 linearly independent commuting primary inputs would suffice for a first involution. Under the stronger inputs of [Few pieces](../Calculations/FewPieces.md), 27 suffice for Moonshine. Counting arbitrary orthonormal inputs with vanishing projected cubic is inadequate by [the cycle example](../Calculations/Frame.md).
* The result gives a way of maximizing the number of pieces, with no guarantee of a large value. Even proving the existence of the first commuting primary pair by this approach is open. The trivial rank-two decomposition at a stationary cubic line is always available.



## References

1. [Independent verification of the transport and induction, §§1 and 5](../Calculations/FlowAudit.md).
2. [The terminal spaces of singular squares](SingularSquares.md).
3. [A conditional application to Moonshine](../Calculations/FewPieces.md), with [review](../Calculations/FewAudit.md). That application has additional vertex-algebra hypotheses.
