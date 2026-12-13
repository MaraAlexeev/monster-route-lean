# Can multiplication single out a vector?

[Research handoff](../ResearchStatus.md) · [The two-generator argument](FiniteSymmetry.md) · [Technical notes](Notes/README.md)

**13 December 2026 · Classical research proposals for human review**

**Follow-up.** [What would keep every construction inside a proper subspace?](AllSizes.md) A test with chosen input vectors would force the result for all sizes. The general existence question stays open.

The weight-two multiplication table has a built-in identity. Set aside that one direction and project each product onto the remaining 196,883 dimensions. This is the primary space.

Under the [first four trace identities and a positive real inner product](Notes/TwoVectors.md), two suitably chosen vectors generate this entire space by products and linear combinations. **What can we construct if we have no starting vectors at all?**

For example, take an orthonormal basis, square each vector using the multiplication table, and add up the answers.

$$
s=\sum_i e_i*e_i .
$$

The result is independent of the basis. To see why, take its inner product with any $x$. The answer is the trace of multiplication by $x$, which here is zero. So the first construction gives the zero vector.

There are infinitely many variations. Write the multiplication as an array of numbers $(e_i*e_j,e_k)$. Draw a junction with three ends for each copy of this array. Whenever two ends are joined, give them the same index and sum over it. Leave one end free. Its possible indices give the coordinates of a vector. The example above uses one junction with two of its ends joined together.

## Why this tests symmetry

Every symmetry preserves the multiplication and the inner product. It must therefore fix every vector constructed this way. The surprising fact is the converse. **Every vector fixed by all the symmetries is a linear combination of these outputs.** This is an application of [Regts, Theorem 3](https://arxiv.org/pdf/1106.6197#page=5) over a positive real space.

So there is a nonidentity orthogonal symmetry precisely when the outputs fail to span the space. It would suffice to find one nonzero vector perpendicular to all of them. For the known Monster the outputs are all zero, because its primary representation has no fixed vector. We are trying to explain how much of that cancellation follows before assuming any symmetry.

The [precise argument](Notes/OneEnd.md#1-an-exact-test-for-the-first-symmetry) also gives a useful gap under the trace identities. The outputs span either at most 122,229 dimensions or all 196,883. We have yet to exclude the second possibility. Even the first would establish only that some nonidentity symmetry exists.

## Two independent ways to prove cancellation

### One marked point on a surface

The [proposed geometric proof](Notes/OneMark.md) gives the strongest bound so far. It applies to a strongly rational holomorphic vertex operator algebra of CFT type with central charge 24 and no weight-one states. It needs neither a positive real inner product nor a comparison with Moonshine.

At one point on a surface, insert a weight-two primary state of our choice. The answer depends linearly on the state. A nonzero answer would distinguish states, just as taking the inner product with a nonzero vector does.

Suppose for the first time at some genus this answer were nonzero. Pinch a handle. The constant term comes from the same question one genus lower, so it vanishes. The linear term uses weight-one states, and there are none. This forces a double zero every time a handle pinches. The proposed proof shows that through genus 18 there are too many required zeros for a nonzero answer.

Cutting enough handles opens the surface into a sphere. Multiplication appears when pairs of points on the sphere approach each other. A connected diagram with one free end and $v$ junctions requires $(v+1)/2$ cuts. Thus **every such diagram through 35 junctions gives zero** if the argument holds.

**Where to check the proof.** The [fourth-order collision estimate](Notes/OneMark.md#5-the-collision-that-must-vanish-to-fourth-order) is the delicate part. After cutting three handles, we vary a genus-15 curve with four moving points. If the collision order were only three, the degree of a nonzero section would be at most $-14461/249001$. The arithmetic is exact. The geometric issue is whether all the claimed zeros survive the successive cuts and collisions.

### Short pieces of large diagrams

The [algebraic proof](Notes/OneEnd.md#3-a-result-for-arbitrarily-large-diagrams) starts from a positive real multiplication table. It assumes agreement with the known Moonshine values on closed diagrams up to a stated size. A closed diagram has no free ends and gives just a number.

| Assumed agreement on closed diagrams | One-ended diagrams forced to vanish |
|---|---|
| Through 24 junctions | Any size if built by joining pieces in pairs with at most six ends exposed after each step |
| Through 36 junctions | All diagrams through 25 junctions, with no restriction on assembly |

We can replace a large piece by a linear combination of small ones whenever they have the same exposed ends and the reference calculation gives an identity of sufficiently low cost. Joining two copies of the difference tests its squared length. That number is zero in Moonshine, hence zero in our candidate by the closed comparison. Positivity then gives the identity.

At 25 junctions a [specific graph](Notes/OneEnd.md#3-a-result-for-arbitrarily-large-diagrams) defeats the six-end method. At an eight-end cut the useful observation is that the seven multiplications leading to the output allow us to swap their two inputs independently. After averaging over those swaps we need just **424** independent tensors. The first list gave rank 413 modulo a prime. Adding 27 arrangements of one further graph gave rank 424, enough to prove spanning over the reals. [Calculation and reproduction instructions](Notes/OneEnd.md#5-the-eight-index-computation)

## A different test at the prime 59

The [arithmetic argument](Notes/FixedPair.md) asks what can be recovered if we are given two vectors fixed by a proposed order-59 symmetry. They play the opposite role to a generating pair. Everything obtained by multiplying fixed vectors must remain fixed.

Multiply by the two vectors in one order, then in the reverse order, and subtract the resulting operators. If this difference is cyclic and the symmetry has the block pattern of the known example, it determines the whole **3,337-dimensional fixed space**. We have a symbolic example of the required size. We have yet to find such a pair in the actual Moonshine reduction or force one in an unknown table.

Two [small counterexamples](Notes/FixedPair.md#4-why-the-recovered-space-is-insufficient) show exactly what information is missing. Changing one term of the cubic preserves multiplication by every vector in the recovered space, yet destroys every nonidentity symmetry fixing the pair. Products of vectors outside that space matter.

## What would settle the question?

The first open case for the pointed argument is genus 19, or 37 junctions. The [earlier genus-19 proposal](Notes/Genus19Proof.md) treats surfaces without a marked point. Adding that point changes the degree calculation.

A more decisive goal is to prove that **all** one-ended outputs lie in a single proper subspace, without testing one genus at a time. The [finite comparison proposal](Notes/FusionPaths.md) gives a concrete target. In the known example all 194 irreducible complex representations occur by the eighth tensor power. One could try to reproduce just the linear maps describing what happens when we add one tensor factor, and test how multiplication acts on them. The count in the note rules out a tempting shortcut. There are too few short diagrams to span all the invariant tensors with 15 or 16 free ends.

The missing step is to construct the required maps from the candidate's own multiplication. The character calculation describes what to look for in the known example. Assuming those maps exist in every theory would leave the main question unanswered.

---

These arguments and counterexamples are AI-generated. Separate AI reviews examined the diagram calculation and the pointed proof. The linked scripts test ranks, counts, inequalities and examples. They do not verify the geometric hypotheses. These new results await human review and have no Lean verification.
