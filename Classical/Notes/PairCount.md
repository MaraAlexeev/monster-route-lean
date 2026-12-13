# Counting the possible images of two generators

[Overview](../FiniteSymmetry.md) · [Why two suffice](TwoVectors.md) · [When the symmetry lifts](LiftTable.md) · [Small tests](check_two_vectors.py)

**Proposed classical argument · 13 December 2026.** There is an exact finite question behind the search for a first symmetry. Here we give the test, one way to detect a prescribed prime order, and the obstruction to evaluating it using short traces alone.

## 1. A record for a pair of vectors

Let $P$ be a $d$-dimensional space over a finite field $k=\mathbb F_q$ of odd characteristic $p$, with nondegenerate symmetric form $b$ and symmetric cubic $f$. As usual $b(u*v,w)=f(u,v,w)$. Write $G(k)$ for the group preserving both forms.

Choose $x,y$ and fixed product expressions $w_1,\ldots,w_d$ in two variables whose values at $x,y$ form a basis. Use the same expressions at all other pairs, with the same parentheses. The [two-vector argument](TwoVectors.md) supplies such expressions away from a finite exceptional set for each algebraic model with a positive real realization. One can also test the basis condition directly.

At a variable pair $X,Y$, put $v_i=w_i(X,Y)$. Let $R(X,Y)$ be the list of

$$
b(v_i,v_j),\qquad f(v_i,v_j,v_l),\qquad
 b(X,v_i),\qquad b(Y,v_i)
$$

for all indices. Keep the last two lists even when the inputs are absent from the chosen basis. For example the displayed words of the two-vector theorem are even in $Y$, so just the first two lists would always accept $x,-y$.

**The pairs with record $R(x,y)$ are in bijection with $G(k)$.** Indeed equality of Gram matrices gives a unique isometry carrying the original word basis to the new one. Equality of the cubic entries proves preservation of every product. The last two lists identify the images of $x,y$ by nondegeneracy. Conversely every symmetry gives such a pair, and its action on the pair determines it on the basis.

Consequences for the **integer** count $N$ of pairs in this fiber include the following.

* A second pair exists exactly when the group is nontrivial.
* An even count is equivalent to the existence of an involution. Pair every group element with its inverse. Apart from the identity, the unpaired elements are precisely the involutions. Equivalently, when there is an involution, multiplication by it pairs the whole group.
* For a prime $\ell$, divisibility of $N$ by $\ell$ is equivalent to the existence of an element of order $\ell$ by Cauchy's theorem. One can take $\ell=59$ even when $p\ne59$. The [proposed order-59 argument](Fifty-nine.md) explains why this would be useful.

For $d=196883$, the number of field coordinates in the search drops from $d^2=38762915689$ for a matrix to $2d=393766$ for a pair. The record is large and a direct search still has $q^{393766}$ cases. This is a reduction in the variables, not a practical enumeration.

The test counts rational symmetries. A geometric symmetry is defined over some finite extension. To search over extensions keep the original record and allow $X,Y$ in the larger field. A positive result at a suitable reduction of an actual integral table lifts under the [precise trace and prime hypotheses](LiftTable.md#statement). A negative result over one finite field need not exclude a geometric symmetry.

## 2. An exact cancellation test in the residue characteristic

Write $R_j$ for the individual entries. In the field itself,

$$
\sum_{X,Y\in P}\ \prod_j
 \left(1-\big(R_j(X,Y)-R_j(x,y)\big)^{q-1}\right)
 = |G(k)|\cdot 1_k.
$$

Thus the sum vanishes exactly when the group has an element of order $p$. This equality detects divisibility by the **characteristic only**. For example, it says nothing directly about parity in odd characteristic.

There is another version without the constants $R_j(x,y)$. Under the same basis hypothesis, an order-$p$ element exists exactly when

$$
\sum_{X,Y\in P} H(R(X,Y))=0
$$

for every polynomial $H$ over $k$. The displayed indicator proves sufficiency. Exponents below $q$ in each individual record entry suffice by reduction as polynomial functions.

For necessity, take $g$ of order $p$. All nonfixed pairs cancel in orbits of size $p$, as in the [modular counting argument for graph homomorphisms](https://hpi.de/friedrich/docs/publications/2018/MFCS_a.pdf#page=2). We also have to cancel the **fixed** pairs. Let

$$
U=\ker(g-I),\qquad J=U\cap\operatorname{im}(g-I).
$$

A nontrivial unipotent Jordan block gives $J\ne0$. The space $U$ is a subalgebra. Multiplication by any fixed vector commutes with $g-I$, so $J$ is an ideal of $U$. Orthogonality gives $b(J,U)=0$. Thus on $U$ all scalar entries of the record depend only on the two inputs modulo $J$, including products nested to any depth. Translating the first input by $J$ makes each contribution occur a multiple of $p$ times. This proves necessity.

Without a generating pair, the same cancellation works for any number of input vectors. Taking $d$ of them and prescribing the Gram and cubic entries of a basis gives the converse too.

## 3. Why low degrees are inconclusive

For a scalar variable $s$ in $k$, the sum of $s^a$ is zero unless $a$ is a **positive** multiple of $q-1$. In particular the constant sum vanishes. Expand a polynomial in the coordinates of $X,Y$ and sum one coordinate at a time. Every surviving monomial needs degree at least $d(q-1)$ in each of $X$ and $Y$.

For the specific words $W_{abc}$, each record entry has degree at most six in $Y$. Thus a product of fewer than $\lceil d(q-1)/6\rceil$ entries automatically sums to zero, including on asymmetric tables. At $q=17$ this requires at least 525,022 factors before a nonzero answer is possible. Ordinary traces of a few multiplications are different operations. Proving their identities does not evaluate this finite sum.

The [small script](check_two_vectors.py) checks the counting rule on a symmetric and an asymmetric three-dimensional table. It also tests the false positive obtained by dropping the input pairings. The [full-dimensional example](Asymmetric19.md) shows that two generators and the first three identities together still allow a count of one over a splitting field.

## 4. A second test for a sign change

In odd characteristic there is a simpler exact test **if** one can find a suitable fixed vector $x$. Suppose $F_x$ has distinct eigenvalues over a splitting field. Because $F_x$ is self-adjoint and the metric nondegenerate, its eigenlines are perpendicular and nondegenerate. Choose a nonzero $e_i$ on each line.

An involution fixing $x$ commutes with $F_x$, so it acts on each line by a sign $(-1)^{s_i}$. Conversely solve the following **linear equations over the two-element field**, regardless of the characteristic of the table.

$$
\begin{aligned}
 s_i &= 0 &&\text{if } b(x,e_i)\ne0,\\
 s_i+s_j+s_l &= 0 &&\text{if } f(e_i,e_j,e_l)\ne0 .
 \end{aligned}
$$

Repeated indices are allowed. A nonzero solution gives the required sign change over the splitting field. Indeed these are exactly the conditions to fix $x$ and preserve every cubic entry. A sign defined over the original field must in addition be constant on the Frobenius orbits of eigenlines.

There is a useful exclusion. If $x,F_x x,\ldots,F_x^{d-1}x$ span, any symmetry fixing $x$ is trivial. More generally, for a finite geometric stabilizer all points with nontrivial stabilizer lie in a finite union of proper fixed spaces. A search for a sign should target exceptional $x$. We have no proof that a suitable one with simple spectrum exists. This limitation does not affect the pair count, which allows both inputs to move.
