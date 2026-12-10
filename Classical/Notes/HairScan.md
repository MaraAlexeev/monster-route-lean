# Can a cancellation identify Moonshine?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Consider holomorphic chiral theories in the strongly rational sense, at central charge 24, with no weight-one states. On a torus they all have exactly the same partition function. At a particular shape it vanishes. Attach thin handles to that torus and adjust its shape until the amplitude vanishes again.

**The adjustment as the handles change can distinguish Moonshine from every other theory in this class.** A single prescribed variation of the handles suffices. There is even a finite collection of smooth shapes at which one only needs to ask whether the amplitude vanishes. Both conclusions concern exact data. The construction gives no practical precision or small genus.

This combines two private arguments. Their hypotheses are worth separating.

* [The geometry of the zero](HairVacuumReason.md) and its [independent review](HairZeroReview.md) use compactified holomorphic vacuum sections and vacuum factorization. They identify the whole section in a given genus from a local piece of its zero set.
* [A finite genus comparison](HairFiniteGenus.md) identifies Moonshine from that section at one sufficiently high genus. For definiteness use the elementary bound $`g=1+3^{n^2}`$ with $`n=196884`$. No detailed estimate for a generating vector is needed. Factorization down to smaller genera and comparison of the geometric sections with the formal expansions use [Carpi and Codogni, Theorem 8.1(2)](https://arxiv.org/pdf/2605.26972v1). Use their common trivialization for $`i=0`$ at fixed central charge. Proportional sections give proportional ordinary series. Both constant coefficients equal one. Setting unused sewing parameters to zero then gives every lower ordinary series.

The following argument works with any sufficient $`g\ge2`$. For an account of the initial motion at genus two see [the quadratic calculation](HairVacuumReason.md). A difference between theories may enter much later.

## One prescribed variation suffices

Work on a local labeled chart near the torus of modulus $`\tau_*`$ with $`j(\tau_*)=744`$, with $`g-1`$ distinct pairs of points identified. Use $`z`$ for the elliptic coordinate centered at $`\tau_*`$ and $`u=(u_1,\ldots,u_m)`$ for the remaining local coordinates centered here. There are $`m=3g-4`$ of them, including all the independent smoothing parameters. The torus zero is simple. In a local frame write the Moonshine section as $`F`$. Its nearby zeros are the graph $`z=f(u)`$ of a holomorphic function. This follows from factorization at the nodes and the implicit function theorem.

Choose positive numbers $`\alpha_1,\ldots,\alpha_m`$ independent over the rationals, for instance the square roots of distinct primes. Put


```math
u_i(t)=t^{\alpha_i},\qquad 0<t\ll1 .
```


Use signs or nonzero constant factors if the chart requires them. All nodes are smoothed. Consider the actual closed surfaces $`X(t)`$ at $`z=f(u(t))`$.

Suppose a second section $`G`$ of the same compactified line vanishes on these surfaces along **any sequence** $`t\to0`$. Then the holomorphic germ


```math
H(u)=G(f(u),u)
```


is identically zero. Indeed distinct Taylor monomials acquire distinct exponents of $`t`$, and only finitely many exponents lie below any bound. A nonzero series has a first nonzero term. Divide by its power of $`t`$. Absolute convergence at a fixed small $`t_0`$ supplies a summable dominant for the remaining terms for $`0<t<t_0`$. Thus the quotient tends to a nonzero coefficient. This contradicts the sequence of zeros. Independent square roots work by the sign automorphisms of the multiquadratic field.

So $`G`$ vanishes on an open piece of the Moonshine divisor. The divisor is reduced and irreducible. Hence $`G/F`$ extends across it on the normal proper stack and is constant. For normalized vacuum sections that constant is one. The finite comparison now identifies the rival with Moonshine. In particular **each genuine rival would miss every one of these cancellations sufficiently far along the scan**. How far can depend on the rival.

The path uses different noninteger powers deliberately. An ordinary analytic arc through the limiting point need not distinguish several-variable germs. And $`t`$ controls the handle changes, while $`z`$ is the adjustment being measured. We do not know its value from gravity.

## A finite set of yes-or-no tests

There is a further linear argument. Let $`S`$ be the finite-dimensional space of sections of the twelfth power of the Hodge line on compactified moduli in that genus. Evaluate at the surfaces $`X(t)`$, in any choice of nonzero local frames. The simultaneous kernel of these linear functionals on $`S`$ is exactly the line spanned by $`F`$, by the argument above. Pick a basis of their span in the dual. Thus **at most $`\dim S-1`$ fixed smooth surfaces** suffice, chosen from the Moonshine scan independently of the rival. One can restrict the choices to any sequence tending to zero.

We can even specify how to space the tests. Let $`d=\dim S-1`$. For every sufficiently small $`t>0`$ take


```math
X(t),\ X(t^2),\ \ldots,\ X(t^d).
```


Here is the argument suggested in [independent review](HairScanReview.md). Divide the section space by the Moonshine line. The resulting restrictions to this path form a $`d`$-dimensional space of series, in one common frame. Choose a basis in order of strictly increasing first exponents $`\beta_j`$. To do this choose the least exponent present and restrict to the kernel of its coefficient, reducing dimension by one each time. The evaluation matrix in row $`i`$, column $`j`$ has leading exponent $`i\beta_j`$. In its determinant the unique least total exponent comes from putting the largest $`\beta_j`$ against the smallest $`i`$, and so on. Swapping any pair out of that reverse order increases the total. Its coefficient is nonzero. Thus the matrix is invertible for all sufficiently small $`t`$. If $`d=0`$ no tests are needed.

The review gives a further strengthening. Any $`d`$ distinct sufficiently small positive settings work, even if they lie very close together. The proof controls the argument of the complex evaluation determinant under successive divided differences.

A rival passing the tests has section proportional to $`F`$. The common normalization fixes it, as before. We have no numerical threshold for $`t`$, explicit Moonshine root positions at this genus or claim that one shape alone suffices. Requiring exact cancellation is a serious limitation for measurements.

## What a rotation would measure

This interpretation needs extra physical hypotheses. For a fixed finite list we need the following on the same shapes for all the candidates. With only theory-dependent neighborhoods we obtain the comparison along a sufficiently small tail for each rival. Assume nonzero preparations, compatible nonvanishing sewing frames and actual convergent Hilbert sewing throughout the small family used. Capping the extra holes by the vacuum recovers a nonzero annulus state. Use unitary theories with reflected sewing on the finite annuli and their small perforations described in [the half-turn argument](HairHalfTurn.md). Use the corresponding real coordinates above. Their complexifications are local holomorphic coordinates. The common initial zero lies on $`\tau=1/2+iy`$, and the adjusted root is real in the $`y`$ coordinate. The other real parameters can vary independently, so choose the same powers of $`t`$ in them.

For a diagonal theory the difference between the probabilities of even and odd angular momentum on one particular boundary circle is a square. It vanishes precisely at the adjusted root. The difference has a double zero since the chiral factor has a simple zero. The finite tests ask whether both outcomes are equally likely at the chosen shapes. **No comparison of different left and right theories is needed to formulate these tests.**

For mixed left and right theories, the corresponding difference is a product of two real factors. Each factor changes sign at its own root. If the roots separate, odd angular momentum wins strictly between them. A physical law excluding that interval for all allowed mixed pairs would force agreement, provided each candidate could be paired with Moonshine. We have neither premise. In fact [the simplest proposed positive configuration model fails](HairZeroReview.md).

This distinction matters. We can now ask about the shape at which two outcomes are equally likely. Why that shape should be compulsory remains the problem.
