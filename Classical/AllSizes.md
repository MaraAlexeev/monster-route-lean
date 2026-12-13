# What would keep every construction inside a proper subspace?

[Research handoff](../ResearchStatus.md) · [How to read the diagrams](FirstDirection.md) · [Short proof for review](Notes/OneMissing.md)

**13 December 2026 · AI-generated classical research for human review**

**The general question remains open.** We found a precise way in which one failure of spanning would force a symmetry. We also found an example showing why thousands of successful small tests can be misleading.

## The question

Set aside the energy direction in the weight-two multiplication table. The remaining space $P$ has 196,883 dimensions. Take copies of the multiplication tensor, pair indices using the inner product, and leave one index free. This gives a vector without choosing any input vectors. What is the span of everything we can construct this way?

Every symmetry fixes every such vector. Over a positive real space, [Regts's theorem applied to these diagrams](Notes/OneEnd.md#1-an-exact-test-for-the-first-symmetry) gives the converse as well. The span is exactly the space fixed by all the symmetries. Even **one** missing direction would therefore establish a nonidentity symmetry. Identifying the full Monster would require more.

## One missing direction forces 96,256

Here is a different test, with chosen inputs. It uses the [mixed trace identities](Notes/SharpSign.md#1-statement) for a positive real multiplication table.

1. Choose a unit vector $v$ whose square is parallel to it. Such vectors exist by maximizing the cubic $(v*v,v)$ on the sphere.
2. Diagonalize multiplication by $v$. Remove any one eigenspace, leaving a space $D$.
3. Take every product $a*b$ with $a,b$ in $D$. Allow the products to land anywhere in $P$.

**If these products miss even one direction, they miss exactly 96,256 dimensions.** Their span then equals $D$. Negating the missing directions and fixing the rest preserves multiplication. It follows that every diagram with one free end, however large, lies in the same 100,627-dimensional space.

Why should a sign change work? A product of two retained vectors stays in $D$. Symmetry of the cubic then puts every mixed product in the discarded space. One more trace calculation puts products of two discarded vectors back in $D$. These are precisely the three rules for multiplying signs.

There is a strong restriction on when this can happen. Write $v*v=\beta v$ and let $\alpha$ be the deleted eigenvalue. If a nonzero $z$ is perpendicular to every product in step 3, the matrix identity

$$
(F_v-\alpha I)F_z(F_v-\alpha I)=0,\qquad F_x y=x*y,
$$

expresses that entire condition. Two trace calculations give

$$
(1-564\alpha^2)(25+2343\alpha^2)=0,\qquad
 \beta=92\alpha\quad\text{at the real solutions}.
$$

These are exactly the values at the sharp bound of the cubic. In vertex algebra language they give a vector of central charge $1/2$, an Ising vector. The [one-direction argument](Notes/OneMissing.md) derives the numbers. The [sharp bound and sign proof](Notes/SharpSign.md) explains the dimensions and the multiplication rules. In vertex algebra theory [the sign attached to an Ising vector](https://www.sciencedirect.com/science/article/pii/S002186939690023X) is classical. The question here is what follows from trace identities alone.

**The logical limit matters.** The test succeeds if and only if the table attains the sharp bound, with the specified choice of direction and eigenspace. Even the more flexible search for a subalgebra containing a vector that acts by one scalar on its complement [leads to the very same equality](Notes/OneMissing.md#5-a-consequence-for-arbitrary-subalgebras). We cannot infer attainment from the upper bound. A different symmetry might also suffice for the original question.

## Another approach through curves

For a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24 with $V_1=0$, we can ask the stronger question of whether every one-ended diagram gives **zero**. The [geometric argument](Notes/Hyperelliptic.md) uses a curve made from two spheres joined by tubes. Matching the positions on the two spheres gives a double cover of a sphere, called a hyperelliptic curve.

The proposed calculation makes the weight-two primary one-point function and its first 17 transverse derivatives vanish along these curves in every genus. It uses only genera one and two as starting cases. If the [separate genus-18 argument](Notes/OneMark.md) holds, the same reasoning reaches 81 derivatives. Finite-order vanishing on this locus alone cannot prove the result on arbitrary curves.

The [next test](Notes/Hyperelliptic.md#6-a-collision-criterion) uses the difference $A$ of the stress tensors on two copies. A single identity expressing a power $A^s$ for some $2\le s\le9$ using fewer copies of $A$ and the allowed paired insertions would suffice. The first possible nonzero derivative would have to have order at least $4g+6$. The identity would bound that order by $4g-4$. This contradiction would apply in every genus. The exponent is bounded, while the search for an expression is unrestricted.

**What failed.** The most direct weight-four calculation recovers the square of the sum of the stress tensors. At weight six [eight natural candidates](Notes/OddSix.md) span only seven dimensions in a projection, and adding the desired cube raises the rank to eight. Other expressions are still possible. A [proposed stronger geometric bound](Notes/TripleCollision.md) also failed because the discriminant already contains the required zeros.

## What the independent checks changed

* **A counterexample to extrapolation.** [Two explicit tables](Notes/CyclicPair.md) in the full dimension agree on all closed diagrams through 2,236 junctions. Both give zero on all one-ended diagrams through that size. In one, every such vector always vanishes. In the other, the full span eventually has dimension 196,883. Both satisfy the first two mixed traces and fail the fourth. Neither is proposed as a vertex algebra or as a match to the Moonshine table.
* **A second way to detect an exact symmetry.** [Two iterations of a quadratic map](Notes/Saturation.md) suffice to recognize a symmetry up to sign by preservation of length on just one unit vector for a contraction. One iteration can give a false positive. Finding a solution other than the scalar signs remains open.
* **A comparison with the known example.** [Two tests on the Monster representation](AxisMoments/Closure.md) involve 22 columns and two columns. They would remove one extra comparison in an earlier argument. The character dimensions check out. Both span tests and the underlying transfer of tensors with ten indices are open.

## What to try next

The geometric test could avoid assuming an extremum or a symmetry. First determine whether projecting **all** allowed weight-six expressions gives anything beyond the seven dimensions in the calculation above. A proof of the same bound for the entire span would rule out the cubic relation. An eighth independent image would justify testing the full states. Repeatedly adding descendants already in the seven-dimensional span gives no further information.

On the algebra side, a useful advance would be an independent reason that some deletion in step 2 must prevent spanning. Specifying the numerical eigenvalue in advance risks assuming the equality the test was meant to explain.

## Reproduce the checks

Run these from the repository root with Python 3.9 or later and assertions enabled.

~~~sh
python3 -B Classical/Notes/check_missing.py
python3 -B Classical/Notes/check_ising.py
python3 -B Classical/Notes/check_saturation.py
python3 -B Classical/Notes/check_odd_six.py
python3 -B Classical/Notes/check_cyclic_pair.py
~~~

The scripts check rational identities, projected ranks and finite combinatorics. The [two character-table scripts](AxisMoments/Closure.md#reproduction) also require the indicated GAP table. The arguments received separate AI checks. Human review is still needed, especially for the passage from sewing to the first nonzero derivative in the geometric proof. These proposals are separate from the Lean route theorem.
