# Why a perfect pairing need not give a symmetry

[Research plan](../ResearchPlan.md) · [Triality in Moonshine](ThreePieces.md) · [Following one state](FollowTheTurn.md)

**Small algebra for comparison · 11 December 2026.** This elementary example tests one proposed explanation of the extra symmetries. It is a commutative algebra with a positive invariant inner product. We make no claim that it comes from a vertex operator algebra.

In the Leech construction, one lattice state pairs up two large spaces by multiplication. Could a comparable pairing in each direction explain why **one symmetry cycles all three spaces**?

Even if every nonzero state gives an invertible map, the answer can be no. Here are two multiplication tables in dimension seven. They agree on all products involving one chosen state. Only one admits the cycle.

## Change one coefficient

Take three perpendicular copies $A,B,C$ of the Euclidean plane and a unit vector $1$ perpendicular to all three. Make $1$ the identity of the algebra. Within any one plane put $xy=(x,y)1$. The product of vectors in different planes lies in the third. For $\lambda>0$ specify those products by

```math
(ab,c)=(bc,a)=(ca,b)
= a_1(b_1 c_1-b_2 c_2)-\lambda a_2(b_1c_2+b_2c_1).
```

Here $a\in A$, $b\in B$, $c\in C$. Extend by bilinearity and commutativity. The displayed rule determines all mixed products. The trilinear form $(xy,z)$ is symmetric on the whole algebra, so the inner product is invariant.

For $\lambda=1$ the expression is the real part of the product of three complex numbers. Cycling the planes with the indicated coordinates preserves every product.

For every $\lambda>0$, multiplication by $a$ takes $B$ to $C$ by

```math
\begin{pmatrix} a_1&-\lambda a_2\\-\lambda a_2&-a_1\end{pmatrix}.
```

Its determinant is $-a_1^2-\lambda^2 a_2^2$. With $b$ fixed the map from $A$ to $C$ has determinant $-\lambda(b_1^2+b_2^2)$, and the same formula holds with $c$ fixed. The reverse maps are transposes. Thus **every nonzero vector in every plane pairs up the other two planes**. Multiplication by $a=(1,0)$ on the entire algebra is independent of $\lambda$.

## A measurement that rules out the cycle

For a unit $a$, sum the squared lengths of its products with the members of an orthonormal basis of $B$. This number is the squared Frobenius norm of the matrix above, independent of the choice of basis. For a unit $b$, make the same measurement on $C$. The results are

```math
Q_A(a)=2(a_1^2+\lambda^2 a_2^2),
\qquad Q_B(b)=1+\lambda^2 .
```

Any algebra automorphism cycling the planes fixes the unit and preserves lengths on the planes, since $x^2=\|x\|^2 1$ there. It must therefore carry the first measurement to the second. For $\lambda=2$ the first varies from 2 to 8 while the second is always 5. No such cycle exists, even after arbitrary orthogonal changes of basis.

In this family, comparing the measurements detects exactly when the cycle exists. Equality of two measurements is not a general symmetry theorem.

## What to ask of Moonshine

The [Moonshine calculation](ThreePieces.md) gives more information. A rotation already acts on the common algebra and carries the three module types to one another. For each pair of modules the product is then determined up to a scalar, and vertex-operator associativity fixes the remaining compatibility. In the small example the mixed tensor can vary while every pairing stays invertible.

**The first measurement is automatic once the common actions match.** Work on the full real weight-two space, with the conventions $xy=x_{(1)}y$ and vacuum norm one. Suppose we have an orthogonal decomposition $U\oplus A\oplus B\oplus C$ with $\omega\in U$. Assume $U$ acts on each part, each of $A,B,C$ squares into $U$, and two different letters multiply into the third. These are substantial assumptions. We have not derived this decomposition for a competing theory.

Let $L_x$ denote multiplication by $x$. For $a\in A$, self-adjointness pairs the two blocks between $U,A$ and those between $B,C$. Using [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) for the trace gives

```math
4620\|a\|^2=\operatorname{tr} L_a^2
=2\sum_{u\in\mathcal U}\|ua\|^2+2Q_A(a),
\qquad Q_A(a)=\sum_{b\in\mathcal B}\|ab\|^2,
```

where calligraphic letters denote orthonormal bases. Thus the action of $U$ already fixes the sum of the squared lengths of all the mixed products with $a$. An isometry cycling the letters and preserving products involving $U$ must carry this measurement to the corresponding one on the next letter. The obstruction at $\lambda=2$ is excluded.

**Which individual products can still vary?** Set $T(a,b,c)=(ab,c)$. Once the products involving $U$ are fixed, this tensor determines every remaining product by invariance of the inner product. The third trace formula from the same source gives $\operatorname{tr}(L_aL_bL_c)=900T(a,b,c)$. Expanding the trace over the four parts gives a concrete equation.

```math
\begin{aligned}
900T(a,b,c)
={}&\sum_{u\in\mathcal U}
 \left[T(ua,ub,c)+T(ua,b,uc)+T(a,ub,uc)\right]\\
 &+\sum_{i\in\mathcal A,\ j\in\mathcal B,\ k\in\mathcal C}
 T(i,j,c)T(i,b,k)T(a,j,k).
\end{aligned}
```

For example, starting in $U$ the product acts successively through $C,A,U$, giving $T(ua,b,uc)$. Starting in $A$ or $C$ gives the other two linear terms after expanding the intermediate $U$ vector. Starting in $B$ gives the three mixed products along $B\to A\to C\to B$. No associativity of the weight-two product is used.

A concrete question for the known common actions is whether these equations, including the three squared-length identities, determine $T$ up to orthogonal changes of basis in the three letters commuting with $U$. If so, a proposed isometry preserving the common products and cycling the letters could be corrected by those changes of basis to preserve all weight-two products. The transported tensor satisfies the same equations because the traces are invariant under isometries. Even the overall sign must be allowed, since reversing one letter changes $T$ to $-T$.

We have not proved this uniqueness. An inequivalent tensor passing the tests would identify an ambiguity to examine with higher traces or vertex-operator identities. A weight-two symmetry would still need a justification for extending it to the full theory.

From the repository root run `python3 -B Classical/Notes/check_pairing.py`. The [script](check_pairing.py) tests the two examples and checks the block expansions on four small graded tables. The tables are not assumed to obey the VOA trace formulas. The general identities follow from the block calculation above.

[Licenses for reuse](../../LICENSING.md)
