# Can two vectors reveal the first symmetry?

[Research status](../ResearchStatus.md) · [Arithmetic tensor geometry](TensorGeometry.md) · [Proof of two-generation](Notes/TwoVectors.md) · [Counterexample](Notes/Asymmetric19.md)

**13 December 2026 · AI-generated classical research for human review**

The primary part of the Moonshine multiplication table has 196,883 dimensions. **Two suitably chosen vectors generate all of it.** Our proposed proof uses a positive real metric and four trace identities. It applies to any table with those properties, before we know whether the table has a single nontrivial symmetry.

This turns the search into a question about two pairs of vectors. Start with a generating pair. Multiply its members in prescribed ways, and record the lengths, inner products and multiplication coefficients, including where the original inputs sit in the resulting basis. **Why should a different pair give exactly the same record?** If it does, the change of basis is a symmetry. We have yet to prove that a second pair must exist.

## Why two vectors suffice

Multiplication by the first vector $x$ is a symmetric matrix. Split the second vector $y$ into components according to its eigenvalues. If every eigenvalue were distinct, one nonzero component on each line would suffice. Repeated eigenvalues are the difficulty.

The fourth identity limits each eigenspace to at most **99 dimensions** for a generic $x$. It also gives a lower bound on the rank of multiplication by any vector in that eigenspace. The two bounds together imply that products of the components of $y$ supply all the missing directions for generic $y$. [The proof](Notes/TwoVectors.md) gives an explicit list of products, including their parentheses.

The argument applies first over the reals. For each algebraic model with such a real realization it then gives two generators over suitable finite extensions at all but finitely many primes. It does not guarantee generation at a particular prime.

## What the finite test tells us

Over a finite field, count every pair giving the same record as a generating pair. Each symmetry occurs exactly once. A count greater than one gives the first symmetry. An even count gives a symmetry of order two. A count divisible by 59 gives one of order 59, which would suffice under the project's [separate recognition argument](Notes/Fifty-nine.md). Returning to the original theory requires the [integral lifting hypotheses](Notes/LiftTable.md) and the [reconstruction argument](Notes/Orbifold-next.md).

This reduces the unknowns from nearly 39 billion matrix entries to 393,766 vector coordinates. Direct enumeration is still far beyond reach. The [counting argument](Notes/PairCount.md) explains why summing low-degree expressions over the field gives zero even when the symmetry group is trivial. It also gives a separate binary linear test for a sign change at a proposed fixed vector.

## A counterexample that passes both early tests

We built a table over the field of 19 elements in all 196,883 dimensions. It satisfies the first three mixed trace identities and admits the same two-vector generation over an extension. Yet it has **no nonidentity orthogonal symmetry**, even over the algebraic closure.

The fourth identity detects the failure at a single basis vector. It requires 4 where the table gives 14 modulo 19. So an argument using the fourth identity only to get two generators, then relying on the first three identities modulo 19, cannot settle the question. The example is an artificial table and does not satisfy all the requirements of a Moonshine candidate. [Construction and certificates](Notes/Asymmetric19.md)

## A different way to look for the first symmetry

In known Moonshine, reducing modulo 59 gives a concrete target. An order-59 symmetry fixes a **3,337-dimensional subspace**. All inner products between vectors in it vanish, and multiplying two of them stays within it. Every multiplication operator from that space has characteristic polynomial equal to a 59th power.

[The subspace argument](Notes/FixedQuotient.md) derives these facts from the known Monster action. It gives linear tests for a proposed subspace, including a way to search all order-59 symmetries fixing it pointwise when the matrices commuting with its multiplications form a commutative algebra. A second [counterexample](Notes/FixedQuotient.md#4-a-control-in-the-same-dimension) shows why the subspace properties alone cannot suffice.

## What to try next

**Follow-up.** [Two fixed vectors](Notes/FixedPair.md) sometimes suffice to recover the proposed space. We give a test and examples showing why the other products still matter. A [separate approach](FirstDirection.md) asks which vectors can be constructed without choosing a pair.

**Can the full multiplication laws pick out such a subspace and force the action on the rest of the table?** A concrete first calculation is to determine all matrices commuting with multiplication by its vectors in a known example. The powers of the symmetry already give 59 independent matrices. We reduced the question of whether these are all of them to [two linear systems](Notes/FixedQuotient.md#5-two-linear-systems-for-the-known-example) on 3,337 by 3,337 matrices. If they are, the commutative test applies, and each possible first coefficient determines at most one symmetry. We checked the reduction on 48 small matrix families. The full calculation remains open.

An argument starting from an unknown theory must justify reduction at 59 or use another prime. It must also derive the subspace without assuming the group or its irreducibility. The example from the known group supplies a test case for either step.

## Verification and reuse

Independent AI checks of the two-vector argument removed an unnecessary operator norm assumption. Review of the graph construction identified a connectivity check, now included. We reproduced the full graph certificate and checked all 47 cyclic components. These arguments await human review. No new Lean verification was undertaken.

Run the first two checks from the repository root with Python 3.9 or later and assertions enabled. The optional C check certifies generation on the asymmetric example.

~~~sh
cd Classical/Notes
python3 -B check_two_vectors.py
python3 -B check_asymmetric19.py
work=$(mktemp -d)
cc -std=c99 -O3 -Wall -Wextra -pedantic check_cyclic19.c -o "$work/cyclic19"
python3 -B check_asymmetric19.py "$work/cyclic19"
~~~
