# The graph of meeting families already determines the Monster

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Take one vertex for each movable family in [the three-family description](HairAxisGeometry.md). Join two distinct vertices when their families meet. Forget the stresses, the labels, all the distances and even which triples meet together.

**The resulting simple graph has full automorphism group the Monster.** It also determines a canonical copy of the finite metric space of meeting stresses, up to isometry. There is a classical construction of the graph independent of Moonshine from three finite local groups with specified overlaps.

The identification of the graph of stresses uses the three-family description. The group calculations apply unconditionally to the classical graph defined below. They use substantial published theorems. A single Leech chart with its marked frames would leave the global gluing undetermined.

## Which involution geometry?

Write $`M`$ for the Monster, $`x`$ for a conjugate of the FLM sign, and $`Q_x=O_2(C_M(x))`$ for the largest normal 2-subgroup of its centralizer. These signs are precisely class $`2B`$. In the usual Leech centralizer $`2^{1+24}_+.\mathrm{Co}_1`$, the extraspecial group $`Q_x`$ has center $`\langle x\rangle`$. Its quotient by this center is $`\Lambda/2\Lambda`$, acting on the untwisted fixed theory by momentum signs. In particular $`Q_x`$ fixes the entire chart of square stresses at $`x`$. See the [Leech construction](LeechReason.md) and [Seysen, §§4–9](https://arxiv.org/pdf/2002.10921) for the local groups and modules.

In the classical graph the vertices are the $`2B`$ involutions. Distinct $`x,y`$ are adjacent just when $`y\in Q_x`$. This is the **perpendicularity** relation. A line consists of $`x,y,xy`$ for such a pair. These are the singular Klein fours with the identity omitted. In particular the definition includes a specific 2-core condition in addition to purity. The graph also differs from the graph on $`2A`$ involutions sometimes called the Monster graph.

Here are the exact local group facts we use. [Dietrich, Lee, Pisani and Popiel, Propositions 3.1 and 3.3 and the proof of Theorem 3.8](https://users.monash.edu/~heikod/files/monster_subs_const.pdf#page=12) give the first two from Meierfrankenfeld and Shpectorov and check the last action explicitly.

* Perpendicularity is symmetric. Any set of pairwise perpendicular $`2B`$ involutions generates a singular elementary abelian group, meaning that all its nonidentity elements are pairwise perpendicular $`2B`$ involutions.
* The possible nonzero ranks are one through five. There is one conjugacy class in each rank below five, and two at rank five. A line stabilizer has shape $`2^{2+11+22}.(M_{24}\times S_3)`$.
* For a type 2 rank-five subgroup $`U`$, the normalizer has shape $`2^{5+10+20}.(S_3\times L_5(2))`$ and induces all of $`\mathrm{GL}_5(2)`$ on $`U`$.

To match the two graphs, use the last part of [the explicit rotation](LeechReason.md). For a norm-eight frame at $`x`$ the two companion signs restrict to the momentum sign of its class modulo $`2\Lambda`$, and differ by $`x`$. These are exactly the two lifts in $`Q_x`$. Indeed those lifts have that restriction, and the kernel of restriction on the centralizer is $`\langle x\rangle`$ by the two-summand extension. Thus one meeting triple is a singular line. The same argument gives a line at every exceptional frame. By the three-family description these exhaust meetings. Conversely all singular lines are conjugate, so the exhibited meeting realizes every line by transport. Each line has precisely 24 shared positions.

As a check, the line stabilizer permutes its three points as $`S_3`$, already seen from triality and extraspecial conjugation. Its intersection with $`C_M(x)`$ projects to the signed frame stabilizer $`2^{11}{:}M_{24}`$ in $`\mathrm{Co}_1`$. Thus the number of lines through $`x`$ is $`8{,}292{,}375`$, and its degree is $`16{,}584{,}750`$.

## Recovering triples from edges

For each edge intersect the vertex sets of **all cliques of size 31** containing that edge. The intersection is exactly the desired triple.

Indeed any such clique fills the nonidentity part of a rank-five singular group, by the rank bound. It contains the product of its two chosen points. A type 2 clique through the edge exists by conjugacy of singular lines. Fix one with group $`U`$. The intersection in question is invariant under the whole stabilizer $`N`$ of the line, since the cliques through the edge are exactly those through the line. Inside $`N_M(U)`$, the stabilizer of the line is transitive on the remaining 28 points of $`U`$, by the full linear action. So a larger intersection would be the entire clique of $`U`$. This would put $`N`$ in $`N_M(U)`$, impossible since 11 divides the order of $`N`$ and does not divide the order of $`N_M(U)`$.

This argument never needs to distinguish the two types of large cliques from the unlabelled graph.

## The exact presentation theorem

Introduce a letter $`s_v`$ at each vertex. Impose just

```math
s_v^2=1,\qquad s_u s_v s_w=1\quad\text{for each recovered triple }\{u,v,w\}.
```

The order of the three letters is immaterial since the relations make the three commute. [Ivanov, Pasechnik and Shpectorov, *Non-Abelian Representations of Some Sporadic Geometries*](https://doi.org/10.1006/jabr.1996.0132) prove that this universal representation group for the Monster's 2-local parabolic geometry is $`M`$. See also [Ivanov and Shpectorov, Theorem 7.1.3 and Table V](https://doi.org/10.1017/CBO9780511550249.008). To check the precise line convention, [Ivanov, *Y-groups via transitive extension*, Lemma 3.9](https://math.nsc.ru/conference/g2/g2s2/exptext/A.%20A.%20Ivanov-%281999%29-Y-groups%20via%20transitive%20extension.pdf#page=22) states the result directly with the $`2B`$, 2-core and product conditions above.

The map taking letters to actual involutions is onto by simplicity, hence is an isomorphism. In particular the letters remain distinct. Every graph automorphism now acts faithfully on the presented group by permuting its letters. The [Monster has trivial outer automorphism group](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/). Conversely its entire conjugation action preserves the graph and is faithful. This proves the assertion for both the graph and its triple system, without any extension argument to higher-rank flags.

There is a distinction about what is being permuted. If one lists the 24 stresses separately but records only the families containing each, each block admits an independent $`S_{24}`$ of extra permutations. The graph result concerns permutations of families. The next construction equips each block with a canonical set of positions.

## From the graph to the metric

The following reconstruction is finite, though enormous. It uses ordinary character theory and avoids a choice of coordinate identifications between charts.

For a line $`L`$ take its stabilizer $`N`$ in the recovered group. Divide by the solvable radical. The result is $`M_{24}`$. Define the 24 positions over $`L`$ to be the 24 subgroups of index 24 in that quotient. The [Mathieu subgroup list](https://brauer.maths.qmul.ac.uk/Atlas/spor/M24/) gives a single class of such subgroups, the point stabilizers $`M_{23}`$. Indeed every proper subgroup has index at least 24.

These positions agree equivariantly with the actual stresses. For $`x\in L`$ the stabilizer $`N_x`$ acts on the shared stresses as the natural $`M_{24}`$ on the coordinate axes. The image of its index-three overgroup $`N`$ in $`S_{24}`$ contains this simple group with index dividing three. The action on these at most three cosets kills the simple subgroup, so the subgroup is normal. Its normalizer in $`S_{24}`$ is itself by trivial outer automorphisms and trivial centralizer (double transitivity). Hence the full action also factors through exactly the displayed quotient. Sending each stress to its stabilizer there identifies the two sets.

Let $`X`$ be the union of all these blocks, with its recovered permutation action. Put $`d=196883`$ and take the unique ordinary irreducible character $`\chi`$ of that degree, using the [classical character table](https://arxiv.org/abs/2412.12182). It is afforded over the reals by the primary space $`P`$. **It occurs exactly once in the permutation representation on $`X`$.** To see this, fix one marked position and let $`K`$ be its stabilizer. For an incident family $`x`$, we have $`Q_x\le K`$. The space $`P^{Q_x}`$ is the traceless symmetric square on the 24 Leech directions. The central sign excludes the twisted summand, and the momentum signs exclude every nonzero norm-four momentum since none lies in $`2\Lambda`$. Removing the total stress removes the trace.

Inside $`K\cap C_M(x)`$ the projective frame action contains the Golay code signs and the coordinate stabilizer $`M_{23}`$. The signs separate every pair of coordinates (there is an octad containing one and missing the other). Thus only diagonal matrices survive. Transitivity on the other 23 coordinates leaves just one traceless diagonal direction. The centered stress itself is nonzero and $`K`$-fixed. This proves $`\dim P^K=1`$. Transitivity on $`X`$ and Frobenius reciprocity give the claimed multiplicity.

Compute the orthogonal projector in the permutation representation $`\rho`$,

```math
E=\frac d{|M|}\sum_{g\in M}\chi(g^{-1})\rho(g).
```

The Gram matrix of the actual centered stresses is a positive equivariant operator with image a copy of $`P`$, since the centered stresses span $`P`$. Multiplicity one and Schur's lemma force a scalar multiple of $`E`$. The diagonal is $`23/48`$ and $`\operatorname{tr} E=d`$, so the answer is

```math
B=\frac{23|X|}{48d}E,\qquad
\operatorname{dist}(u,v)^2=\frac{23}{24}-2B_{uv}.
```

Thus **even distances across unrelated charts** are recoverable. The [distance reconstruction](HairDistances.md) then gives the full product. In particular there is no choice of independent permutations inside the blocks in this prescription. An arbitrarily prelabelled set of 24 indistinguishable copies still needs identification with the canonical positions.

One can also recover the continuous families once the product and action are restored. Adjoin the total stress as in the distance argument. In weight two take the subspace fixed by $`Q_x`$. It is the entire symmetric square by the same calculation with the trace retained. In the normalization $`Q(A)=\tfrac12\sum A_{ij}h_i(-1)h_j(-1)\mathbf1`$, ordinary free contractions give $`Q(A)_1 Q(B)=Q(AB+BA)`$ and $`(Q(A),\omega)=\operatorname{tr}(A)/2`$. Hence the real solutions there of $`e_1e=2e`$ and $`(e,\omega)=1/2`$ are precisely the rank-one projectors of that family.

## A construction independent of the stress algebra

For input smaller than the whole graph, use [Ivanov's construction of the Monster amalgam](https://www.sciencedirect.com/science/article/pii/S0021869305007209) or [Chapter 2 of his monograph](https://doi.org/10.1017/CBO9780511576812.003). Use the three actual finite groups and their specified overlap embeddings. They are the local stabilizers $`C,N,F`$ of a point, a singular line and a singular Fano plane in one flag. Their shapes are

```math
2_+^{1+24}.\mathrm{Co}_1,\qquad
2^{2+11+22}.(M_{24}\times S_3),\qquad
2^{3+6+12+18}.(3.S_6\times L_3(2)).
```

Take their universal completion $`G`$ by retaining the multiplication tables and identifying each overlap by its two embeddings. [Ivanov's preface, pp. xii–xiii](https://assets.cambridge.org/97805218/89940/frontmatter/9780521889940_frontmatter.pdf#page=9) states the universal completion result explicitly. Use left cosets $`G/C`$ as vertices and translates of $`\{nC:n\in N\}`$ as triples. This constructs the graph and hence the metric above. The global identification uses the classical amalgam theorem. Existence of this construction does not give a new elementary proof of that theorem.

For a recognition test inside a proposed faithful completion, [Ivanov, *Geometry of Sporadic Groups* I, Theorem 1.10.4](https://doi.org/10.1017/CBO9780511525933.002) gives a convenient exact criterion. The three subgroups must generate. $`C`$ has the stated extraspecial-by-Conway shape with $`C_C(O_2(C))\le O_2(C)`$. The quotients of $`N,F`$ by their 2-cores must be $`S_3\times M_{24}`$ and $`L_3(2)\times 3.S_6`$, respectively. The indices required are

```math
[N:N\cap C]=3,\quad
[F:F\cap C]=[F:F\cap N]=7,\quad
[F:F\cap N\cap C]=21.
```

The conclusion identifies the group. For an unrelated realization, the singular graph can then be constructed intrinsically on its $`2B`$ class by perpendicularity. Using the standard amalgam gives the indicated coset identification directly. Stating abstract subgroup shapes alone would omit the overlap and existence issues. The two-group free product with amalgamation of $`C`$ and $`N`$ over their proper intersection is infinite by reduced words.

There is thus a shorter specification if efficiency is irrelevant. Enumerate finite group tables by increasing size, testing triples of generating subgroups against exactly the preceding recognition conditions. The classical existence result guarantees a hit. Inside the first hit select **all** involutions whose centralizer has order $`2^{25}|\mathrm{Co}_1|`$ and test perpendicularity. The two involution classes have different centralizer orders. This recovers the same unlabelled graph without first supplying any embedding choices.

Finally, even exact local Leech charts and the three-way matchings on every individual frame do not by themselves specify a unique global incidence system. Take two copies of the connected bipartite point-line incidence graph and exchange sheets across one incidence on a cycle. This gives a connected double cover. Copy the local charts and pull back each matching along its incidence. Every star and every frame matching is preserved, while the number of charts doubles. This counterexample concerns abstract gluings. It supplies no global Euclidean realization in the prescribed dimension. The additional plane relations in the amalgam construction are real extra information. The universal representation theorem starts with the correct global graph.
