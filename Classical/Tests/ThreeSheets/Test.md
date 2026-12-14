# A test at a single branch value

**New proposal for review.** This is a way to challenge the missing step in the three-sheet argument. The count below is a geometric observation. The proposed implication from quantum field theory remains open.

## What a contradiction would look like

Suppose the genus $g$ difference $F_g$ of vacuum sections vanishes on trigonal curves, meaning curves with a degree-three map to the sphere. We want to know whether its first derivative can point out of this family. Fix a smooth simply branched cover $f:C\to\mathbb P^1$, with $g\ge5$, where the trigonal locus is smooth. Choose a frame at the curve. Since the value is zero, the derivative is well defined up to an overall nonzero scalar. By duality it is a holomorphic quadratic differential $Q$ on $C$.

At an ordinary value of the map we can choose any one of three sheets to leave out of the handle construction. Use the **same target coordinate** $z$ on each sheet. Divide the coefficient of the sewing parameter by the value of the sewing unit, so all three answers use the chosen lower-genus frame. Subject to the one-node identity, the three answers are the coefficients $r_i=Q(p_i)/(dz)^2$ at the three preimages. We may also define them directly from $Q$, independent of sewing.

Their sum is zero. Simultaneous Schiffer variation on all three sheets is the pullback of a change on the base and stays tangent to the trigonal family. Consequently an average is useless for detecting $Q$. Two contrasts $r_1-r_2$ and $r_2-r_3$ suffice to recover the three answers. Even one contrast as a function on the space of ordered fibers is worth testing.

## Why the exponent is one half

Write $A=f^*\mathcal O(1)$. A conormal quadratic differential has the form

$$
Q=df\cdot u,\qquad u\in H^0(C,K_C-2A).
$$

This follows by dualizing the infinitesimal deformation of the map. See [Beorchia, Pirola and Zucconi, Lemma 3.3 and Remark 3.4](https://arxiv.org/pdf/1812.09248#page=5). In particular $Q$ vanishes at every ramification point. At simple ramification choose $z=x^2$ and write $u=h(x)\,dx$ in the local frame induced by $z$. Then

$$
Q=2x h(x)(dx)^2,\qquad
r_\pm(z)=\frac{h(\pm\sqrt z)}{\pm 2\sqrt z}.
$$

The two sheets give opposite leading terms. Their difference has a term $h(0)/\sqrt z$ if and only if $u$ is nonzero at the ramification point. Here we leave one of the two ramifying sheets out of the handle construction. Leaving the unramified sheet out gives a regular response. The differential on the curve itself is regular throughout. The possible singularity occurs in the response **in the target coordinate**.

**A simple bound.** Riemann–Hurwitz gives $2g+4$ ramification points. A nonzero $u$ has $2g-8$ zeros counted with multiplicity. Thus a nonzero first derivative would produce the inverse-square-root term at **at least twelve** branch values. In particular, if a separate argument forced boundedness at all but eleven, the derivative would vanish.

**Stronger proposed bound on a general cover.** At least $g+9$ such values would be required. The conormal space has dimension $g-4$. Evaluation of $u$ on the ramification divisor is injective by the degree bound. Some $g-4$ rows of this evaluation matrix are independent. Why should every subset of that size work generically?

Keep a fixed target and order the branch values. Analytic continuation in the space of simply branched degree-three covers permutes these labels as the full symmetric group. Indeed an adjacent half twist acts on the corresponding monodromy pair by $(a,b)\mapsto(b,b^{-1}ab)$, in one convention for [Hurwitz moves](https://arxiv.org/pdf/math/0509154). Here $a,b$ are transpositions of three sheets. The pair returns after one move for $a=b$ and three moves otherwise. In either case the odd power exchanges the two branch labels and returns the cover. These adjacent exchanges generate every permutation. This argument works on the simply branched component under consideration, before quotienting by changes of target coordinate.

Hence the ordered-label cover of that component is connected. Restrict to its smooth irreducible open. For each subset, independence is an open rank condition. Relabeling takes a nonempty good open for one subset to one for any other subset. Intersect the finitely many opens. On a general cover a nonzero $u$ can then vanish at at most $g-5$ ramification points. Subtracting from $2g+4$ gives $g+9$. This argument uses genericity across covers. It makes no assertion that an individual curve has those label permutations as automorphisms.

## The first calculation to do

Take three copies of a candidate theory. At an ordinary base value bring together two extra branch insertions carrying the same transposition. Repeat, changing which sheet is left out. Keep the normalization of the smoothing parameter fixed by the target coordinate. First extract its linear coefficient. Only then approach an existing simple branch value. Compare the two choices for which of the merging sheets stays out.

The question is whether a **separate field-theoretic identity** cancels the $z^{-1/2}$ term in this difference when lower values agree. [Gui’s correspondence](https://arxiv.org/abs/2111.04662) relates specified permutation-twisted blocks to blocks on the covering curve. [Lunin and Mathur](https://arxiv.org/abs/hep-th/0006196) explain the covering construction in physics. Neither statement alone gives the cancellation. One must identify the block, account for its coordinate factors and keep the order of the two limits fixed.

**Control that must fail.** The local choice $h(x)=1$ produces perfectly regular $Q=2x(dx)^2$ and two opposite unbounded responses. Any argument using just regularity upstairs, exchange symmetry or the averaged response also accepts this control. A second control is the local equation of the trigonal divisor in genus five, where the conormal has dimension one. For a global example of a modular form detecting precisely that divisor see [Grushevsky and Salvati Manni](https://arxiv.org/pdf/0809.1391#page=4). The rank-16 lattice theories in that comparison have weight-one states.

If a derivation of cancellation assumes that the lower surface already agrees to first order, it is circular. If a consistent local field calculation allows the term even after using the absence of weight-one states, record the additional input needed and stop that approach. An allowed local term alone would not produce a rival Moonshine theory.
