# What the marked elliptic curve contributes

AI-generated check of the Norton words and the suggested elliptic model. Run [incidence.py](incidence.py) beside the existing [five order tables](sensitivity.py). The optional `--direct` check uses mmgroup 1.0.8 and [the two original moves](crayon.py).

## Two tests with the Monster moves

Take $C=\{1,3,9\}\subset\mathbf F_{13}^\times$. Let $S_q$ consist of $a$ for which **some** $U^aXU^iXU^jX$ has order divisible by $q$. Simultaneously multiplying all three exponents by 3 conjugates the word. This follows from $U^H=U^3$ and $X^H=X$ for the multiplier $H$ in the check. Cyclically rotating the three exponents also preserves order. Expanding the five saved tables and checking all the rotations gives
$$
 S_{29}=\mathbf F_{13}\setminus(\{0\}\cup(-C)),
 \qquad S_{41}=\{0\}\cup C\cup(-C).
$$
Their intersection is $C$. This is the only pair among the fifteen primes whose two supports intersect in three elements. The witnesses for the two primes can differ. Nothing here asserts a single order divisible by $29\cdot41$.

Just thirteen products also suffice to recognize $C$.

| $a$ | $0$ | $C$ | $2C$ | $-C$ | $-2C$ |
|---|---:|---:|---:|---:|---:|
| $\operatorname{ord}(U^aX)$ | 3 | 70 | 69 | 50 | 24 |
| Small plane control below | 3 | 13 | 4 | 8 | 6 |

Thus the maximum occurs on $C$ in both groups. Only in the first row is this equivalent to divisibility by 7. Also replacing $X$ by $XH$ or $XH^2$ leaves the set of triple words at each $a$ unchanged, since moving the multipliers to the right permutes the two free exponents and $H^3=1$.

## Why three occupied exponents give a plane

A multiplier-invariant support of size three must be $bC$ for some $b\ne0$. Every such set, with zero adjoined, is a cyclic difference set. For $b=1$ the twelve ordered nonzero differences are exactly $1,\ldots,12$, and scaling permutes them. Thus a plane of translates is automatic. The choice of *which* of the four cosets occurs needs more information.

For an explicit control put $K=\mathbf F_3[\xi]/(\xi^3-\xi-1)$. Multiplication by $\xi$ gives a Singer cycle $U$. Cubing gives $H$, and $T(z)=z-\operatorname{Tr}_{K/\mathbf F_3}(z)$ is a transvection. Set $X=HT$. The line $\operatorname{Tr}(z)=0$ consists of projective points $[\xi^a]$ for $a\in\{0\}\cup C$. The script computes the second row and enumerates $\langle U,X\rangle$ of order 5616 directly, hence the full $\mathrm{SL}_3(3)$. Neither 29 nor 41 divides this order.

## An intrinsic curve and a required marking

Over $\mathbf F_9=\mathbf F_3[i]$ with $i^2=-1$ take $E:y^2=x^3+ix+1$, $P=(0,1)$, $c=1+i$. There are thirteen rational points. In fact $E$ is unique up to $\mathbf F_9$-isomorphism given this count. Complete the square to write $y^2=f=x^3+a_2x^2+Ax+B$. Reducing the point count modulo 3 gives
$$
 13\equiv 1+\sum_x f(x)^4=1-[x^8]f^4=1-a_2^4.
$$
Thus $a_2=0$. The additive map $x\mapsto x^3+Ax$ cannot be onto, which would give ten points. Its nontrivial kernel forces $A$ to be a nonzero square. Scaling by $(u^2,u^3)$ reduces $A$ to 1 or $i$. At 1 the image is $\mathbf F_3$ and the three possible image cosets yield 16 or 7 points. At $i$ the image is $c\mathbf F_3$, yielding 4 points on that coset and 13 on either other coset. Translating $x$ changes $B$ by the image, and scaling by $u=i$ negates $B$. This gives the stated model.

The map $(x,y)\mapsto(x+c,y)$ fixes $O$ and sends $P$ to $3P=(c,1)$ by the chord law. It therefore acts by multiplication by 3 on the rational cyclic group. This is a curve automorphism agreeing with $[3]$ **on rational points only**. The horizontal line $y=1$ gives precisely $P,3P,9P$. Adjoining $O$ and translating gives the plane above. The translated triples do not remain collinear in the original cubic embedding, since the translated sum is $3t$.

The marking matters. Negation interchanges $C$ and $-C$. Even more, the semilinear automorphism $(x,y)\mapsto(i x^3-1, c y^3)$ covers the nontrivial field automorphism, preserves the equation, and sends $P$ to $(-1,c)=-2P$. Its action is transitive on all nonzero points since $-2$ has order 12 modulo 13. The curve alone therefore supplies no distinguished choice among the four blocks. This construction realizes the symmetry of the support test, without deriving the two primes from the elliptic curve.
