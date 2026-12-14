# Five blocks show what the averages miss

[Overview](../README.md) · [The 430-dimensional family](Family.md) · [Shared paths](Shared.md)

The simplest example uses five consecutive blocks of the fourteen-block spectrum. The calculation below needs one strictly feasible starting array, such as [A](final1.py). It does not require the dimension count.

## A change that no listed average detects

Put
$$
 b=(1,-4,6,-4,1,0,\ldots,0).
$$
The five indicated eigenvalues are equally spaced. The fourth finite difference of every polynomial of degree at most three vanishes, so $\sum_i b_i r_i^m=0$ for $m=0,1,2,3$.

For small real $s$, change the squared totals on transverse blocks by
$$
 W_{ijk}(s)=W_{ijk}(0)+s\, b_i b_j b_k .
$$
This changes the total on the very first triple by exactly $s$. What can detect it?

* Fix the first block and sum over the other two with any polynomial in their two eigenvalues of total degree at most seven. In every monomial at least one exponent is at most three. Summing that factor gives zero. This covers every one of the 154 equations, including the degree-six row.
* All pair totals $U,H,H_2$ are unchanged. The same holds if the output is weighted by the cube of its eigenvalue. The projected and signed matrix tests are consequently unchanged when the transverse sums of squares are zero.
* Use exactly the same transverse auxiliary matrices as before. Change the required radial signed entries using the new $W$. In the prescribed sums of those entries the varying terms contain a factor $\sum b_i r_i^m$ with $m\le3$, so the totals stay fixed. The transverse positivity checks have strict margins. The radial checks are sums of squares for any nonnegative array.
* Positivity of the entries and the strict inequalities used to construct a cubic with maximum two persist by continuity.

The coefficients are small enough to write down. The reason for the failure is polynomial degree. On this line the first single-output polynomial weight that can distinguish the totals has degree four. If two slots are averaged at once, a term with degree at least four **in each slot** is needed. This statement is specific to polynomial averages along this variation. Other kinds of information could distinguish the totals much earlier.

For example $\sum_{jk} r_j^4r_k^4 W_{ijk}$ changes by $s b_i(24/15^4)^2$. Whether a new identity constrains this moment is a separate question.

The same idea has a stronger consequence. Using **all fourteen** equally spaced levels, replace $b_i$ by $(-1)^{i-1}\binom{13}{i-1}$. Each moment through degree twelve vanishes. A polynomial averaged over two slots must now have total degree at least **26** to see any change. With degrees thirteen and thirteen it does see a change. This does not establish the validity of any additional equation at the starting point. It says that even a long list of further low-degree polynomial averages would have identical values along this particular interval.

[Exact calculation](finite.py) · [Output](finite.txt)

## The full multiplication laws allow only finitely many answers

This part uses an earlier result of the project. We include the argument to explain why the distinction matters.

1. The space of real primary tensors satisfying the first four mixed identities is compact. It is closed by the equations, and the second trace fixes the squared norm at $196883\cdot13858/3$. By the [earlier separation estimate](../../../Notes/FirstOrbit.md#the-tetrahedron-estimate) different orthogonal orbits are separated by at least $\sqrt{251472/131}$. A compact space contains only finitely many points separated by a fixed positive distance. Choose one representative of each orbit.
2. Fix one table. Our charge-two points $e$ satisfy $e^2=2e$ and $\|e\|=1$. Their prescribed full spectrum consists of $0,2$ and $i/15$ for $1\le i\le14$ with fixed multiplicities. **The eigenvalue one is absent.** The derivative of $z\mapsto z^2-2z$ at $e$ is $2(L_e-I)$, hence invertible. Each such point is isolated. This set is compact because the characteristic polynomial and the defining equations are fixed on the unit sphere. It is therefore finite.
3. Each pair of a table and a point determines just one array. Indeed $W_{ijk}$ is the squared norm of the restriction of the cubic to three eigenspaces and is independent of the choice of orthonormal bases.

Thus even the **first four** full trace identities permit only finitely many arrays on this spectrum. The stronger tests studied here admit a whole interval of arrays and in fact a relatively open set of dimension 430. At most finitely many points of that interval can come from the full laws. This argument does not determine whether that finite set is empty, or whether either rational example belongs to it.

## A criterion for the next experiment

For a proposed new equality, check its change along $b^{\otimes3}$ first. If it vanishes, identify which of the other directions it detects. A promising alternative is to retain the actual factors of a product, imposing the individual identities
$$
 \operatorname{tr}(F_u F_v)=\tfrac{13858}{3}(u,v),
 \qquad \operatorname{tr}(F_u F_v F_w)=899(F_u v,w)
$$
on the same matrices that generate the intermediate products. The first identity fixes all slice angles. The second recovers each product coefficient, with its sign, from the slices. A useful next result would give an explicit obstruction to that factorization on an entire neighborhood. Showing that one arbitrary construction fails these laws would add little.
