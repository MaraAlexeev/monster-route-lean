# Why a rotation can mix the two parts of Moonshine

[Classical investigation](../README.md) · [Detailed construction](LeechReason.md) · [How to follow individual states](FollowTheTurn.md)

**A classical argument with a proposed way to read the rotation from products.** AI-generated exposition for review. The symmetry is the triality of Frenkel, Lepowsky and Meurman. Its existence and its action on three large spaces are classical.

The Leech lattice construction of Moonshine starts with two kinds of states. The first come from the lattice and survive inversion. The second come from the twisted sector that is added to complete the construction. Why can any symmetry take a state of the first kind to one of the second?

The useful division is finer. Pick a coordinate frame in the Leech lattice. Part of the first space is common to three descriptions. Call it $U$. In each description one of three further pieces accompanies $U$, while the other two form the twisted sector.

| Description | Inherited from the lattice | Added in the twist |
|---|---|---|
| First | $U,A$ | $B,C$ |
| Second | $U,B$ | $C,A$ |
| Third | $U,C$ | $A,B$ |

Multiplying states in two different letters among $A,B,C$ gives coefficients in the third. Multiplying two states in the same letter gives coefficients in $U$. Each letter also carries an action of $U$. The question is whether rotating the letters preserves the **values** of all these products.

There are two reasons it works. A rotation of three ordinary axes acts on $U$ and cycles exactly the three required kinds of modules. Once the modules match, there is only one possible product for each pair up to scale. Associativity makes it possible to fix the scales simultaneously.

## A short calculation before constructing the rotation

Here is a way to see a consequence of the three-piece structure directly in the multiplication, even before using triality. In the first description choose a shortest lattice vector $x$ whose even momentum state $v_x$ belongs to $A$. Its squared length in the lattice is four. Use the conventional rank-one normalization $v_x=e^x+e^{-x}$, with opposite exponentials paired to one.

**Multiplication by this one state pairs up the entire other two pieces, at every weight.** In mode notation the map is $L(v_x)=(v_x)_1$. It takes $B_d$ onto $C_d$ and $C_d$ onto $B_d$ bijectively. These are isomorphisms of vector spaces. The map need not commute with $U$.

To see why, split the energy along $x$ into two commuting Ising energies. Write $\omega_x=x(-1)^2\mathbf1/8$ for the conformal vector of that direction. The two Ising vectors are

```math
e^\pm=\tfrac12\omega_x\pm\tfrac14 v_x,\qquad
L(v_x)=2\big(L(e^+)-L(e^-)\big).
```

Each Ising energy is an integer plus $0$, $1/16$ or $1/2$. In a twisted state their **sum** is $1/16$ plus a nonnegative half-integer. Exactly one energy must therefore be $1/16$ modulo one. They can never be equal. Their **difference** has no zero eigenvalue. The two energies act semisimply and commute on each finite weight space. This proves invertibility there. Since multiplication by $A$ interchanges $B$ and $C$, it proves the claimed bijections. See [Dong, Griess and Höhn, (3.1) and Lemma 3.1](https://arxiv.org/pdf/q-alg/9707008#page=19) and [Lemma 3.4](https://arxiv.org/pdf/q-alg/9707008#page=22).

At weight two the two possible sums are $1/16$ and $9/16$. The absolute values of the multiplication eigenvalues are $1/8$ and $7/8$. At every weight the eigenvalues on the twisted part are odd multiples of $1/8$. On a lattice state of momentum $y$ the energy sum is $(x,y)^2/8$ plus an integer. That excludes exactly one Ising energy of residue $1/16$, so twice the difference is integral. Thus the original sign, positive on the inherited part and negative on the twist, is

```math
z=\exp\!\big(8\pi i\,L(v_x)\big).
```

This distinguishes the two parts by multiplication alone once $v_x$ is given. It does not yet produce an automorphism exchanging them.

## Where three axes come from

Here are the inputs to the [lattice and fusion calculation](LeechReason.md). Choose a Leech vector $b$ of squared length eight and take the index-two sublattice $L$ on which pairing with $b$ is even. The neighbor $N=L\cup(b/2+L)$ has exactly 24 perpendicular pairs of roots. At each of the 24 positions the ordinary current and two combinations of the opposite root states give the three axes of a copy of $\mathfrak{sl}_2$. Apply the same spatial rotation at each position.

The three half-turns about the axes, together with the identity, form a group of four. The common fixed algebra is $U=V_L^+$. A $120^\circ$ turn cycles the three axes and hence acts on $U$. Call its restriction $r$. The rotation takes place in the neighboring lattice theory. We have to justify extending it to Moonshine.

For clarity, the following is the short argument for that step. The simple $U$-modules have 16 labels. Fusion adds labels in a four-dimensional vector space over the two-element field. The allowed product maps have dimension one. The four labels of the neighbor form a plane $E$, and those of Moonshine another plane $M$. Each nonzero label in $E$ has weight-one states. Moonshine has none, so the planes meet only at zero. The turn cycles the three nonzero members of $E$. Transport a module forward by letting $u$ act as $r^{-1}u$.

In the coset of the lattice label $a=[A]$ modulo $E$, the two integral choices are $a$ and $a+e_0$, where $e_0=[V_L^-]$. The other two shift the momentum by $b/2$ and have half-integral weight. Rotating gives three distinct cosets, since their respective pairs have three different differences $e_0,e_1,e_2$. In particular $a+ra+r^2a$ belongs to $E$. It is fixed by the rotation, so it is zero.

The plane $M$ must select one integral label in each coset. Its first choice is $a$. The other two must sum to $a$. Changing either or both of $ra,r^2a$ changes their sum, since $e_1,e_2$ are independent. This proves that the three labels are cycled. For the module input see [Shimakura, §§1, 2, 4](https://arxiv.org/pdf/math/0610671) and [Abe, Dong and Li, §5](https://arxiv.org/pdf/math/0310425#page=28). One can count the labels directly from four lattice cosets, two signs and the two kinds of modules. No quadratic-form theorem in another rank is needed.

## Why all products agree

Take any invertible maps between the three modules implementing that rotation on their $U$ actions. Call their direct sum, together with $r$ on $U$, the map $f$. Write $0,a,b',c$ for the labels of $U,A,B,C$, so $a+b'=c$. On labels $i,j$ the two products differ by a nonzero number

```math
Y(fu,z)fv=d(i,j) f(Y(u,z)v).
```

There is **one number for the whole field** because the space of intertwining operators is one-dimensional. The maps respect $U$, so $d(0,i)=1$. Skew symmetry makes $d$ symmetric. Comparing the two ways of multiplying three states gives

```math
d(i,j)d(i+j,k)=d(j,k)d(i,j+k).
```

The products used in this comparison are nonzero as maps in the simple extension. A choice of bases for intertwining operators contributes identical associativity factors on the two sides of the comparison. See [Shimakura, Theorem 2.1 and Corollary 2.2](https://arxiv.org/pdf/math/0610671#page=10).

Rescale the maps on $A$ and $B$ so that their own square products agree. This takes two square roots over the complex numbers. Next rescale the map on $C$ so that $A$ times $B$ agrees. Associativity for $A,A,B$ now forces agreement for $A,C$. The triple $B,B,A$ does the same for $B,C$. Finally $A,B,C$ gives the square of $C$. These exhaust all pairs.

The corrected map $t$ is an automorphism. Its cube fixes $U$ pointwise and acts by signs on the three modules. The signs must be equal since the cube commutes with the cycle. The common sign must equal its own square since two different pieces multiply into the third. Hence $t^3=1$.

## What this explains

At weight two the dimensions are

```math
196884=49428+49152+49152+49152.
```

A rotation takes the first set of 49,152 lattice states to a set of twisted states. It moves the original sign $z$ to a different sign. Every symmetry preserving the original division commutes with $z$, so this one lies outside that group. [Follow a particular state](FollowTheTurn.md) to see the oscillator it becomes, and how to recover the individual lines by multiplying weight-two states.

This explains how the group grows beyond the symmetries visible in one presentation. Identifying the generated group as the Monster needs additional group theory, described in [the last section of the detailed argument](LeechReason.md#how-much-follows). The calculation starts with the Leech construction. It leaves open why an arbitrary holomorphic theory at central charge 24 with no weight-one states should admit such a description.

**Attribution and scope.** For classical accounts see [Dolan, Goddard and Montague, §§7–8](https://arxiv.org/pdf/hep-th/9410029#page=58) and [Seysen, §8.1](https://arxiv.org/pdf/2002.10921#page=20). The readings of the sign and individual lines are offered for independent checking. No priority claim is made. [Reuse terms](../../LICENSING.md).
