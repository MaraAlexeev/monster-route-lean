# How much freedom is left in Moonshine?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for expert review · 9 December 2026*

Suppose we know only that a strongly rational holomorphic complex vertex operator algebra $`V`$ has central charge 24, is of CFT type, and has no states of weight one. Must it have three independent commuting involutions?

**We still cannot prove that it does.** The question has the full force of Moonshine uniqueness. The [seven-involution argument](Three-involutions.md) shows that if the three exist, one of the seven nonidentity elements they generate recovers the Leech lattice. Conversely the familiar Moonshine construction has many such triples.

There is now a useful restriction on any other answer. The argument below gives **finitely many possible theories**, each determined by an isolated multiplication table. Moreover, every symmetry of that table acts on the entire theory. This puts the search for the three involutions entirely in ordinary finite-dimensional algebra.

## The claim

Let $`B=V_2`$, with multiplication $`ab=a_1b`$ and invariant form normalized at the vacuum. The character $`j-744`$ gives $`\dim B=196884`$. In the class just specified, we propose the following theorem.

1. Only finitely many isomorphism classes of $`B`$ occur.
2. Every isomorphism of two such algebras extends uniquely to an isomorphism of their vertex operator algebras.
3. Consequently only finitely many $`V`$ occur. Each has finite automorphism group and a model over a number field.

The first two assertions have separate proofs. Neither assumes unitarity, a frame, an involution or a previously constructed path to the Leech lattice. Combined with the [classification of the 70 cases with nonzero weight one](https://msp.org/ant/2024/18-10/ant-v18-n10-p04-p.pdf), Theorem 5.28, the conclusion would give finiteness for the entire strongly rational holomorphic class at central charge 24. The precise number in the zero-current case is still unknown here.

## Why the table cannot vary continuously

Write $`f(a,b,c)=(ab,c)`$. This symmetric cubic records the table. The trace of a product of multiplication operators is a contraction of copies of $`f`$ around a polygon. [Norton's identities as proved and extended by Matsuo](https://arxiv.org/pdf/math/0007169#page=16) allow us to open polygons of lengths two through five into simpler expressions. At five there is an alternating term. Adding two equations that interchange adjacent inputs cancels it.

Why can we use identities often associated with a large symmetry group before finding even one symmetry? Modular invariance supplies the needed vanishing. The one-point trace of a primary of positive weight below twelve is a cusp form. The vacuum gives no pole and weight one gives no constant term. There is no such nonzero form. The [details of the vacuum projection](Orbifold-next.md) matter here.

Now let the table change infinitesimally by $`h`$. Fix the metric and the stress vector. Contracting two indices of $`h`$ with two of $`f`$ produces a matrix. The second trace makes it skew. The fourth trace lets us remove that matrix by a unique infinitesimal rotation of coordinates.

What freedom remains? Differentiate a polygon identity. On the polygon this puts one copy of $`h`$ at each possible vertex in turn. Attach a few more copies of $`f`$, leaving three free ends. Ordinary polygons can still be opened, and a double edge between $`h`$ and $`f`$ is now zero. Six such comparisons give


```math
137417280\,h=0.
```


The full-space calculation (additional notebook, Lifting.html) gives all six comparisons with integer coefficients. A [second calculation](Local-algebra-next.md) splits off the stress direction first.

This argument works at **every** solution of a fixed finite list of polynomial equations. Each tangent is just a change of coordinates, and the only infinitesimal rotation fixing a table is zero. Thus each stabilizer is finite. All orbits therefore have the same dimension. An orbit boundary would have smaller dimension, so each orbit is closed. The tangent count makes each special orthogonal orbit an entire irreducible component. There are only finitely many components.

The difference between isolation and uniqueness is decisive. Two isolated solutions could obey exactly the same trace identities.

## Why the table determines the theory

Here the alternating term in the fifth identity is useful. Take two theories with the same table. Compare their sphere correlation functions of weight-two primaries. At a first disagreement, all poles of order two or more cancel. The vacuum pairing and the multiplication account for them, since there is nothing of weight one.

Multiply the difference at $`n`$ points by the Vandermonde product


```math
\prod_{i<j}(z_i-z_j).
```


What remains is a polynomial of degree at most $`n-5`$ in each coordinate, by the decay of a field of weight two at infinity. Four points are settled at once. At five the only possible difference in the numerator is a constant alternating in the five inputs. The [direct fifth-trace calculation](Sphere.md) measures exactly this ambiguity. Its coefficient is 26. The arXiv version of Matsuo prints 52 with the same normalization. An [independent check on five explicit matrices](Review-reconstruction.md) distinguishes the two values. Since the tables agree, it too vanishes.

For the induction, the crucial dimension calculation is that **two weight-two insertions, together with Virasoro descendants, span every state through weight four**. The ranks needed in weights three and four are 21296876 and 842609326. Both follow from the fourth trace.

Now bring any three points together. Their contributions through weight four agree, since pairing the triple against a spanning test uses at most five insertions, and replacing the triple by that span shortens the remaining function. The difference can have at worst a simple pole as the triple collapses. The Vandermonde supplies three zeros. The numerator therefore vanishes to order at least two there.

Set $`z_1=z_2=t`$. Each of the other $`n-2`$ points demands a double zero in $`t`$. But


```math
2(n-2)>2(n-5).
```


So the numerator vanishes whenever two points coincide. This removes every remaining pole of the difference. Decay at infinity finishes the induction.

Weight two generates the theory. One short proof considers the first weight $`h`$ missing from the generated subalgebra. A vacuum identity in Zhu's algebra would force


```math
h(124h^2-434h+374)=0,
```


impossible for an integer $`h\ge3`$. Since all vacuum pairings of words in the generators agree, nondegeneracy identifies all their relations. The specified map on the table therefore extends uniquely.

See the [reconstruction proof](Orbifold-next.md) for generation, both rank calculations, and the treatment of collisions. The earlier [Dong–Griess–Lam recognition theorem](https://arxiv.org/abs/math/0506321) already covers identification with the known Moonshine table. Comparing two arbitrary candidates is important here.

## Arithmetic consequences

Choose coordinates with the stress vector first and metric $`\operatorname{diag}(12,1,\ldots,1)`$. The polynomial equations for the table then have rational coefficients. Each of the finitely many geometric components has an algebraic point. Hence we can choose a basis in which the table, stress vector and form are defined over a number field $`K`$.

In fact the whole theory descends to that field. Apply any field automorphism of $`\mathbb C`$ fixing $`K`$ to the structure constants in graded bases. All identities used in reconstruction are algebraic and survive, including the trace identities, generation, dimensions and nondegeneracy. Sphere functions here can equally be read as formal expansions of rational functions. Thus the reconstruction argument identifies the conjugate theory by the identity on the chosen generators. Every vacuum pairing of mode words in them is fixed by every such automorphism, so lies in $`K`$. In each weight choose a basis of words. Its invertible Gram matrix and the pairings against it give coordinates in $`K`$ for every word. Iteration then gives all products over $`K`$. This argument requires no choice of compatible bases in advance beyond weight two.

There is also a way to look for a symmetry using finite fields. At a prime $`p\ge17`$ where the table and stress vector are integral and the form stays nonsingular, **every symmetry of these reduced data lifts uniquely over the completed local ring**, after extending the residue field as needed. In fact reduction preserves the entire geometric symmetry group of the table with its metric and stress vector at every such prime. At each successive power of the prime, the error is an infinitesimal change of table. The same six comparisons remove it by a unique rotation because their final coefficient and the other required divisors are units. See the lifting proof (additional notebook, Lifting.html).

## The remaining question in one multiplication table

It suffices to find a nondegenerate subalgebra $`A\subset B`$ of dimension **98580** containing the stress vector, such that


```math
A^\perp A^\perp\subseteq A .
```


Invariance of the form supplies the mixed products. Negating $`A^\perp`$ is then an algebra involution of trace $`98580-98304=276`$. Reconstruction extends it. The trace argument (additional notebook, Trace-276.html) identifies the resulting orbifold with the Leech theory and the original theory with Moonshine. Conversely a trace-276 involution supplies exactly such an $`A`$.

The same search can be made in a good reduction. One must keep track of the integer dimensions there. We have no proof that every table arising from a theory contains this subalgebra. In particular, finiteness gives no lower bound on the size of a stabilizer. Equivalently, one could try to show that all the tables realized by actual theories lie in a single orthogonal orbit. Some solutions of the polynomial equations might fail to come from theories at all.

## Checks and scope

These are classical research arguments submitted for scrutiny. The [full-space](full_trace_check.py) and [primary-space](check_local_rigidity.py) calculations evaluate the same six graph identities in different coordinates and agree up to the indicated sign convention. They are exact arithmetic checks. They cannot establish the applicability of the trace identities on their own. Independent AI reviews examined rigidity and reduction (additional notebook, Review-rigidity.html) and [reconstruction](Review-reconstruction.md). The latter caught the normalization issue above. The arguments still need human review. No claim of priority is intended.

One intermediate question is whether there must be even a single involution. The last observation in the rigidity review (additional notebook, Review-rigidity.html) reduces that to a sufficient parity test on invariant vectors. That parity is unknown, and one involution alone could have the wrong trace.

The [next investigation](Fifty-nine.md) obtains recognition from a single order-59 symmetry. The multiplication test (additional notebook, Three-primes.html) identifies the remaining obstacle in terms of joining two diagrams.

The separate higher-genus investigation (additional notebook, Higher-genus-next.html) explores a different way to distinguish a second table. Its proposed estimates are independent of the finiteness proof.
