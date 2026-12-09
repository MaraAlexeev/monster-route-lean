# Independent mathematical specification

## 1. Independence and scope

I can see no earlier proposed answer, research update, project-specific instruction suggesting a mathematical answer, or previous assessment of this question. I have no such exposure to report. I have used only the supplied question and ordinary mathematical knowledge.

This review specifies the problem and the obligations a solution would have to meet. It does not attempt to determine the optimal parameters or identify a terminal VOA.

## 2. Objects and equivalence

Work with complex vertex operator algebras \(V\) satisfying the following conditions.

- \(V\) is simple.
- \(V\) is of CFT type, so
  \[
  V=\bigoplus_{r\geq 0}V_r,\qquad V_0=\mathbb C\mathbf 1.
  \]
- \(V\) is self-contragredient.
- \(V\) is rational and \(C_2\)-cofinite.
- \(V\) is holomorphic, meaning that \(V\) itself is its only irreducible ordinary module up to isomorphism.

These conditions make explicit the intended meaning of strongly rational holomorphic in this problem. Some authors incorporate simplicity, self-contragredience and CFT type into their definition of strong rationality.

An isomorphism must preserve the VOA structure, including the conformal vector. Write \([V]\) for the resulting isomorphism class.

For each positive integer \(m\), the designated starting object is

\[
L_m=V_{E_8^{\oplus m}},
\]

with its standard lattice conformal structure and central charge \(8m\).

Define

\[
G(V)=\operatorname{Aut}_{\mathrm{VOA}}(V).
\]

This is the full group of complex-linear conformal VOA automorphisms. No generating set, distinguished subalgebra, lattice realization, grading beyond the conformal structure, or construction history must be preserved.

The success predicate is

\[
F(V)\iff |G(V)|<\infty.
\]

In particular, \(F(V)\) holds when \(G(V)\) is trivial.

## 3. Legal operations

A move from \(V\) begins with an automorphism \(g\in G(V)\) of exact finite order \(n>1\).

The following conventions specify the intended cyclic orbifold construction.

### Type zero

Let \(V(g)\) be the irreducible \(g\)-twisted module and let \(\rho_g\) be its lowest conformal weight. Require \(g\) to have type \(n\{0\}\), equivalently

\[
\rho_g\in\frac1n\mathbb Z
\]

under the usual cyclic orbifold type convention.

This is a condition on the automorphism acting on the current VOA.

### Positivity

I interpret positivity as the standard positivity condition on \(V^{\langle g\rangle}\). Every irreducible module of the fixed-point VOA other than its vacuum module must have strictly positive lowest conformal weight.

In the usual cyclic orbifold setting, this can be expressed through the conformal weights of the nonidentity twisted sectors. If that formulation is used, the condition must cover all relevant nonidentity powers of \(g\).

Checking only the generator requires justification, especially for composite orders.

### Orbifold output

Use the standard type-zero cyclic orbifold extension

\[
V^{\operatorname{orb}(g)}
=
\bigoplus_{i\in\mathbb Z/n\mathbb Z}W^{(i,0)}.
\]

Here the \(W^{(i,j)}\) are the irreducible fixed-point modules in the conventional normalized cyclic labeling, with

\[
W^{(0,0)}=V^{\langle g\rangle},
\qquad
q(i,j)=\frac{ij}{n}\pmod{\mathbb Z}.
\]

The output carries the conformal VOA structure supplied by the cyclic orbifold construction.

This prescription matters because several different extensions of a fixed-point algebra can exist. Merely collecting integral-weight summands does not specify the required extension in general.

The move has label \(n\). Write

\[
[V]\xrightarrow{n}[U]
\]

when such an automorphism exists and its orbifold is conformally isomorphic to \(U\).

The construction must remain within the stated class of VOAs and preserve central charge.

### Meaning of nontrivial

My primary reading is that the acting cyclic group must be nontrivial. I allow the resulting VOA to be isomorphic to the input.

An alternative reading also forbids such self-loops. This changes the collection of legal routes, but deleting self-loops preserves endpoint reachability and cannot worsen the shortest-route objective. The distinction therefore appears immaterial to the requested answers.

## 4. Routes and quantifiers

For each \(m\), let \(\mathcal R_m\) be the collection of all finite routes

\[
R\colon [L_m]=[V_0]
\xrightarrow{n_1}[V_1]
\xrightarrow{n_2}\cdots
\xrightarrow{n_k}[V_k].
\]

Allow \(k=0\). Allow repeated vertices and repeated orders.

Every edge must be justified independently on its current source VOA. There is no requirement that successive automorphisms commute, descend from the original lattice, or belong to a previously specified subgroup.

Define

\[
\ell(R)=k,\qquad
a(R)=(n_1,\ldots,n_k),\qquad
e(R)=[V_k].
\]

The successful routes are

\[
\mathcal S_m=\{R\in\mathcal R_m:F(V_k)\}.
\]

Only the final VOA is subject to the finite-automorphism requirement.

There is no upper bound on \(m\), route length or automorphism order. Intermediate VOAs need not be lattice VOAs.

## 5. Optimization and endpoint questions

### First objective

Determine whether any successful route exists.

If so, define

\[
m_*=\min\{m\geq1:\mathcal S_m\neq\varnothing\}
\]

and then

\[
k_*=\min\{\ell(R):R\in\mathcal S_{m_*}\}.
\]

Both minima exist once the corresponding sets are nonempty.

Let

\[
\mathcal T
=
\{R\in\mathcal S_{m_*}:\ell(R)=k_*\}.
\]

All subsequent shortest-route comparisons take place within \(\mathcal T\).

### Simultaneous minimization of orders

Equip the set of attainable order lists

\[
A=\{a(R):R\in\mathcal T\}
\]

with the product order

\[
a\preceq b
\iff
a_i\leq b_i
\quad\text{for every }1\leq i\leq k_*.
\]

For each position define

\[
d_i=\min_{R\in\mathcal T}a_i(R).
\]

The question is whether

\[
d=(d_1,\ldots,d_{k_*})\in A.
\]

Equivalently, does \(A\) have a least element?

Each coordinate minimum exists independently. Their simultaneous attainability is a separate mathematical assertion.

If \(d\in A\), define

\[
\mathcal T_*=\{R\in\mathcal T:a(R)=d\}
\]

and

\[
E_*=\{e(R):R\in\mathcal T_*\}.
\]

Determine whether \(|E_*|=1\). If so, identify the full automorphism group of a representative of its unique class, up to group isomorphism.

If several endpoint classes occur, identifying their respective groups would also be informative.

For \(k_*=0\), the empty order list is the unique attainable list.

### The detour question

Define the entire successful endpoint set at the minimum \(m\) by

\[
E_{\mathrm{all}}
=
\{e(R):R\in\mathcal S_{m_*}\}.
\]

When \(E_*=\{[U]\}\), the detour question asks whether

\[
E_{\mathrm{all}}\setminus\{[U]\}\neq\varnothing.
\]

This quantifies over **all finite successful routes at \(m_*\)**. Neither the shortest length nor the least order list remains a constraint.

If the simultaneous minimum fails to exist, or its endpoint is nonunique, the natural unconditional version of the detour question is whether

\[
|E_{\mathrm{all}}|>1.
\]

A slightly different question, when \(E_*\) exists but is nonunique, is whether any successful endpoint lies outside \(E_*\). Those questions should be distinguished.

## 6. Criteria for checking another formalization

A proposed formalization should be tested in both directions.

### Soundness

Every route admitted by the formalization must correspond to a legal mathematical route with the same starting parameter, length, ordered list of exact symmetry orders and terminal conformal isomorphism class.

Its success test must imply finiteness of the full terminal automorphism group.

### Completeness

Every legal mathematical route must have a representation in the formalization preserving those same quantities.

Its success test must recognize every terminal VOA whose full conformal automorphism group is finite.

A representation may merge equivalent choices of automorphism when that merger preserves the relevant route data and all subsequent possibilities.

A weaker representation can suffice for a particular objective if a theorem proves that discarded possibilities cannot change that objective. Such a reduction requires a separate justification for the detour question.

## 7. Ambiguities and possible sources of bias

| Choice | Mathematical concern |
|---|---|
| Restricting to lattice-induced automorphisms | Can exclude legal symmetries of intermediate VOAs. |
| Restricting to prime or small orders | Can change reachability and the coordinate minima. |
| Requiring all intermediate VOAs to be lattice VOAs | Can remove valid routes. |
| Comparing orders lexicographically | Can select a winner when no componentwise least list exists. |
| Sorting each order list | Erases the position of each symmetry in the route. |
| Minimizing the product of orders | Introduces a different optimization problem. |
| Testing finiteness of a distinguished subgroup or quotient | Can misclassify an infinite full automorphism group. |
| Identifying endpoints by character or weight-one algebra | Can merge distinct conformal isomorphism classes without a uniqueness theorem. |
| Applying shortest-route restrictions to the detour question | Can conceal additional successful endpoints. |
| Treating orbifold edges as automatically reversible | Requires the appropriate inverse-orbifold theorem and verification of admissibility. |

Another potential bias is to build a conjectured endpoint or automorphism group into the search criterion. The stated success condition supplies no such preference.

## 8. Useful controls

These controls test the formulation independently of difficult VOA classification results.

1. **Zero-length control.** In a test instance whose starting object already has finite automorphism group, the minimum route length must be zero.

2. **Incomparable-orders control.** If the attainable shortest order lists are exactly \((3,8)\) and \((4,5)\), the simultaneous-minimum answer must be negative. Adding \((3,5)\) changes it to affirmative.

3. **Endpoint multiplicity control.** Two routes with the same least order list and nonisomorphic endpoints must defeat endpoint uniqueness, even if their automorphism groups are abstractly isomorphic.

4. **Detour control.** A unique shortest optimal endpoint together with a different successful endpoint reachable only by a longer route must give an affirmative detour answer.

5. **Deliberately invalid orbifold variant.** Replace the specified cyclic extension with the sum of every integral-weight fixed-point module. For \(n=4\), both \((1,0)\) and \((2,2)\) have integral quadratic value, while their sum \((3,2)\) does not. The proposed selection fails even the expected closure test.

6. **Deliberately invalid success predicate.** Declare success whenever a finite subgroup of the terminal automorphism group exists. Every group contains the trivial subgroup, so this destroys the intended endpoint condition.

The abstract route controls are logical tests. They make no claim that their particular graphs occur among VOAs.

## 9. Where substantive mathematics first enters

The first theorem needed is already implicit in the starting objects. Standard lattice VOA results establish that the designated \(L_m\) satisfy the required hypotheses.

The first substantial theorem governing the moves is the cyclic orbifold theorem. It must justify the twisted-sector description, normalized fusion labeling, existence and appropriate uniqueness of the extension, preservation of the required VOA properties, and preservation of central charge.

Further reductions require their own mathematical support. In particular, replacing

\[
|\operatorname{Aut}(V)|<\infty
\]

with a condition on \(V_1\) requires a theorem connecting the full automorphism group, its identity component and the relevant weight-one structure under the stated hypotheses.

Likewise, any claim that a finite catalogue exhausts the possible intermediate or final VOAs requires an applicable classification or reachability theorem.

I have not established any of those results here or checked their precise published hypotheses.

## 10. What would constitute an informative answer?

A complete answer should distinguish the following kinds of evidence.

- **Existence.** Explicit legal routes and verification of terminal finiteness.
- **Minimality.** Exclusion of every smaller \(m\), followed by exclusion of every shorter route at the minimum.
- **Order optimality.** Lower bounds at each position across all shortest successful routes, together with simultaneous attainment or a proof of incompatibility.
- **Endpoint rigidity.** A conformal isomorphism argument covering every route attaining the least list.
- **Group identification.** An argument determining the full automorphism group.
- **Detour rigidity or failure.** Either a second reachable successful isomorphism class or an exhaustive argument excluding one.

The negative detour assertion has a particularly broad proof obligation. Exhausting a collection of short routes cannot establish it without a theorem reducing arbitrary routes to that collection.

## 11. Assessment of the question's scope

The formulation is mathematically coherent under the standard cyclic orbifold conventions. I find no intrinsic defect in the optimization order or the use of componentwise comparison.

The starting family, characteristic-zero setting, holomorphicity, positivity and type-zero restrictions are substantive mathematical choices. They provide a specific framework in which the construction and its symmetries can be studied. Their suitability as a model of forced finite symmetry is a separate question from the accuracy of the formalization.

In particular, the problem minimizes the starting parameter, route length and acting symmetry orders. It does not minimize the order of the final automorphism group or maximize its size.

A unique successful endpoint even after arbitrary detours would therefore be substantially stronger evidence of forced symmetry within this framework than uniqueness among optimal routes alone.

The only clarification I would recommend is to specify the unconditional interpretation of the detour question if the earlier uniqueness question fails. The remaining uncertainties concern mathematical theorems and their applicability, rather than an apparent contradiction in the question.