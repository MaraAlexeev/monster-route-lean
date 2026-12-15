# Why a tempting pencil does not settle the nine-point test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Exploratory negative test, for independent review. Use [the two genus-two tails of JointReview](JointReview.md) with nine attachments each. The first group of attachments consists of nine ordered pairs of points on a fixed genus-two curve $C$ and a fixed projective line. Can moving those nine pairs together force vanishing by the elliptic two-exit bound?

Consider only this ansatz. Choose a smooth curve $B\subset C\times\mathbb P^1$ through the nine general pairs, of degrees $b$ to $C$ and $a$ to the central line. Require the divisor of the nine pairs on $B$ to move in a base-point-free pencil of degree nine. Suppose the pencil is simply branched, both maps to the parameter line times the respective fixed component are birational onto images with ordinary nodes only, and collisions are transverse after ordering, with no accidental coincidences. The other nine central marks stay fixed in general position. Normalize degrees by the ordering cover. These restrictions are important.

* The moving points contribute $4b-4a$ before collisions by the two canonical classes. Collisions with the other nine central marks cost at most $18a$ after their nonseparating zeros.
* At a branch, two labels meet on both components. The two bubbles with the two old edges between them form a genus-one piece with two exits. The [genus-one two-exit test](../Notes/Genus19Proof.md) gives total exit order at least twelve. It persists under the square extractions in the edges between the bubbles, since they are independent smoothing parameters. The cotangent cost is eight, leaving a credit of four per normalized collision. Riemann–Hurwitz gives $g(B)+8$ such collisions after division by the ordering degree.
* One must include the collisions occurring **only on one component**. The two images have arithmetic genera $10b-8$ and $8(a-1)$ by adjunction. Ordinary image nodes give $10b-8-g(B)$ and $8(a-1)-g(B)$ additional collisions. Each costs at most two after the prescribed zero.

By adjunction $g(B)=1+ab+b-a$. The upper bound from these tests is
$$
 4b+14a-4(g(B)+8)+2(10b-8-g(B)+8(a-1)-g(B))
 =16b+38a-72-8ab .
$$
For $a=4,b=3$ omitting the image nodes gives the attractive but incorrect value $-12$. Their inclusion gives $32$.

In fact this upper bound cannot be negative for any such pencil through general pairs. We have $a\ge2$. At $b\le4$ the expression is nonnegative. At $a\le4,b\ge5$ the inequality $g(B)\le8(a-1)$ leaves just $(a,b)=(4,5)$ with bound zero.

For $a,b\ge5$, the nine general pairs impose independent conditions on the adjoint system $K_{C\times\mathbb P^1}+B$ for **every** choice of line bundle of that bidegree. It is the external tensor product of a line bundle of degree $a+2$ on $C$ and $\mathcal O(b-2)$ on the line. To see uniform independence, specialize the pairs to three groups of three over three distinct points of the line. Interpolation on the line separates the groups and a line bundle of degree at least seven on $C$ separates every triple by Riemann–Roch. The failure locus is closed after projecting away the proper Picard variety, so general pairs work. Restricting adjoint sections to $B$ gives canonical sections. Independent conditions on the canonical system imply by Riemann–Roch that the nine-point divisor does not move on $B$.

This calculation only rules out a negative degree from the indicated estimates for this specific class of pencils. It does not rule out an effective test with additional vanishing, a different family or varying outer curves. It uses no claim about the existence of a genus-20 discrepancy.
