# The largest commuting spaces give actual decompositions of energy

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. Assume the positive real algebra and four mixed trace laws of [Foundations](../Reconstruction/Foundations.md). This uses the [transport calculation](SelectionPI.md), in particular its repeated-fifth input. No vertex algebra hypothesis is needed for the first theorem.

Let $B$ be the full weight-two table with unit $j=\omega/2$. Call a subspace $U$ commuting if $C(y,z)=[L_y,L_z]=0$ for all $y,z\in U$, as operators on **all** of $B$. The vectors need not be idempotents, and their products need not belong to $U$.

**The maximum dimension of a commuting subspace equals the greatest number of mutually orthogonal nonzero stresses summing to $\omega$.** In primary space the corresponding maximum dimension is one less. More generally, the equality holds inside any unital subalgebra $A$ using its own unit $q$, with stresses summing to $2q$, and commutation still tested on $B$.

The argument turns arbitrary commuting inputs into stress pieces. It need not preserve the original subspace. In particular it makes no claim that every commuting subspace is already in the span of a frame.

## 1. Moving all the inputs at once

The identity of [SelectionPI §1](SelectionPI.md) implies that for every $x\in B$ there is a linear operator $T_x$ on the skew commutator space such that
$$
 T_x C(x,y)=C(x^2,y)+C(x,xy).
$$
Here $T_x$ is linear in $x$. For primary $x$ use $(141/26)\Pi\{L_x,\cdot\}$, and set $T_j=3I$. The scalar extension follows by expanding $x=x_0+t j$.

Polarization gives
$$
  T_x C(y,z)+T_y C(x,z)=2C(xy,z)-C(yz,x)-C(zx,y).
$$
Subtract the cyclic version with $(z,x,y)$ and divide by three. This gives
$$
 C(xy,z)+C(y,xz)
   =\tfrac13\left(2T_x C(y,z)+T_y C(x,z)-T_z C(x,y)\right).
$$
In particular all commutators of a basis evolving by $\dot y=xy$, with $x$ in the evolving span, solve a homogeneous linear system along the path. If they vanish initially, they stay zero. For our use take a basis beginning with $x$ and evolve it by $\dot x=x^2$ and $\dot y=xy$ on all other columns. Local existence and preservation of independence suffice. If $q$ is in the initial span, then $q+t x(t)$ is the transported image of $q$. Hence the span continues to contain $q$.

## 2. Select the first stress by compactness

Let $k$ be the maximum commuting dimension in $A$. The case $k=1$ is immediate. Every maximal space contains its unit provided $L_q$ commutes with $L_y$ on the whole table for $y\in A$. This holds because $(j-q)y=0$ and $j-q$ is idempotent, so equality holds in Norton.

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
* The four laws imply $k\le48$ by the charge budget. In a unitary VOA, $k\ge35$ forces an Ising piece by the next allowed charge $7/10$. At $k\ge35$ in fact there are at least three Ising pieces, since at most two would cost at least $2/2+33\cdot7/10>24$. Thus 34 independent commuting **primary** inputs suffice for a perpendicular pair.
* Under the additional proposed [signed gap](../AxisMoments/SignedSpectra.md), $k\ge25$ forces an Ising or Potts global maximum since some piece has charge at most $24/25<39/40$. For a first involutory sign in the Potts branch one must also use [Potts rotations](../AxisMoments/PottsRotations.md), which recover Ising vectors and hence a higher global maximum. With these inputs 24 commuting primary inputs would suffice for a first sign. Under the stronger inputs of [Few pieces](FewPieces.md), 27 suffice for Moonshine. Counting arbitrary orthonormal inputs with vanishing projected cubic is inadequate by [the cycle example](Frame.md).
* The result gives a way of maximizing the number of pieces, with no guarantee of a large value. Even proving the existence of the first commuting primary pair by this approach is open. The trivial rank-two decomposition at a stationary cubic line is always available.


## 5. Can a primary square have any kernel at all?

Equivalently one could ask for a nonzero primary $x$ such that $L_{x^2}$ is singular. By [the support lemma](SelectionPI.md), $x$ lies at energy two for a stress $s$ with $s\ne\omega$, and is perpendicular to $s$ since $(\omega-s)x=0$. The unital algebra at this endpoint has dimension at least two. The centered cubic splits $s$ into at least two stresses, giving at least three counting $\omega-s$. Conversely a linear combination of two pieces in a three-piece split can be chosen nonzero and perpendicular to $\omega$. Its square is annihilated by the third piece. Together with §4 this gives three equivalent existence problems. A useful stronger condition is in [Large kernels](LargeKernels.md).

See [independent review](FlowAudit.md) for the proof and an extension to commuting spaces containing a prescribed partial decomposition.
