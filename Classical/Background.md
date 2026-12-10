# Background and earlier attempts

**Earlier research notes · 9 December 2026**

Start with the [current research handoff](README.md). It incorporates the first-return calculation, the sensitivity to the energy cutoff, the smaller genus bound and the next questions. This earlier account preserves the reasoning behind the alternative approaches.

[One-minute guide for a human reviewer](ForReview.md) · [Proofs and objections by topic](Notes/README.md) · [Earlier route theorem](../PaperProof.md)

## What would count as an answer?

Find a question that someone might reasonably ask before hearing of the Monster, and show why its answer has that group of symmetries. Give particular weight to an explanation of **where the extra symmetries come from**. A proof that identifies an already specified algebra is useful only insofar as it helps answer that question.

Our strongest explanation so far starts with a distinction from mechanics. One can divide kinetic energy along different perpendicular axes even when hardly any rotation preserves the interactions. Can a quantum theory have only finitely many symmetries and still allow a continuously adjustable part of its energy? How small could that part be?

In the class below the minimum possible size appears to be one. Attainment would force the even products of a free current. Comparing the two periods of a torus recovers the missing current in a related theory. That theory is the Leech lattice theory. Its inversion orbifold gives Moonshine. A simultaneous rotation in a neighboring lattice construction preserves multiplication while mixing the inherited and added states. This supplies symmetries outside the subgroup preserving the original lattice decomposition. [The explicit rotation](Notes/LeechReason.md) is worth understanding even if all the proposed selection arguments fail.

**The central question remains open.** Why should even one such division be possible? Neither pure gravity nor the multiplication axioms have been shown here to require it. A good alternative would derive the same geometry by a different argument. Feel free to leave this approach entirely.

## Scope and evidence

* The default class is a simple, unitary, strongly rational, holomorphic vertex operator algebra of CFT type. A current is a weight-one state. Holomorphic means the only irreducible ordinary module is the theory itself. Take absence of currents as an explicit assumption. Some notes discuss replacing it by finite symmetry. Some comparison theorems deliberately drop hypotheses.
* Among nontrivial members without currents the smallest central charge is 24 by classical low-charge results and the FLM example. The character fixes the weight-two dimension at 196884. The stress direction accounts for one dimension. Neither count alone supplies multiplication or irreducibility.
* FLM existence, the Monster identification, Leech covering, and the finite presentation cited below are classical inputs. The linked exploratory deductions are **proposed classical arguments**. Reviews in this directory are independent AI checks on specified steps, sometimes on earlier drafts. No general human endorsement, priority claim or formal verification of these deductions is implied. Check the versions and hypotheses of recent preprints.
* The repository's earlier [route theorem](../Question.md) has a separate [Lean record](../QuietChecks/monster-verification.txt). It singles out Moonshine among specified cyclic paths, even with detours. It proves neither unrestricted uniqueness nor the results in this directory. Lean work is paused. Leave it paused unless requested.
* The [Carpi–Codogni manuscript](../CarpiCodogni/README.md) is already available for human review. Preserve that version for correspondence. This directory is a separate snapshot. Keep the project private. Do not contact readers, change permissions or publish without authorization.

## 1. The shortest promising route

Read [the energy argument](Notes/HairMoving.md), then try to prove the next two statements from their hypotheses before reading the proofs.

**Local step.** A nonisolated real charge-one Virasoro vector in a unitary current-free VOA forces a compatible copy of the even rank-one oscillator with that very stress. Below charge one a moving family would require a forbidden Virasoro weight-one tangent. At one an analytic arc gives a tangent of bidegree (1,1). The third-order condition, combined with a four-point identity, is supposed to produce a pure (4,0) primary. In the discrete extension theorem of Carpi, Gaudio and Giorgetti this gives an invariant spin-two tensor. A simple eigenline suffices. Check separation of the two coordinates and the two crossed contributions. [Proof](Notes/HairSingleFlex.md) · [Adversarial review](Notes/HairArcAudit.md). A weaker infinitesimal test fails in a wider class, as explained at the end of the proof.

**Global step.** In our smallest class, one even oscillator suffices. Fusion gives a possible sign on the half-moded sectors. A torus two-point calculation permutes four boundary signs and forces such sectors to occur. The reverse extension has weight-one states, all odd under the dual sign, so their bracket vanishes. This is where Leech enters. Verify that the calculation never inserts an unavailable current as an ambient field. [Proof](Notes/HairOneAxis.md) · [Pole audit](Notes/HairPoleReview.md) · [Locating the original direction](Notes/HairAxisGeometry.md).

**Stronger, more expensive proposal.** Even one isolated real solution of



```math
e_1e=2e,\qquad (e,e)=1/2
```



may suffice. The [Fourier argument](Notes/ForceMotion.md) forces a positive square primary. Exceptional finite rotation groups complicate the rest. See [the single-vector route](Notes/One.md), [lifting](Notes/Unfold.md) and the [first](Notes/Review-OneStart.md) and [later](Notes/Review-One.md) checks. Keep these dependencies separate. The short moving proof does not need that case analysis.

## 2. An independent route through loss of information

Start with a complete theory with currents and retain a simple conformal subalgebra missing a current. In the precise setting of the [one-bit theorem](Notes/HairSign.md), at most half of the high-grade states can survive asymptotically. A missing oscillator injects retained states into discarded states one grade higher. The striking proposed converse is that equality of the limiting upper fraction gives an **exact sign automorphism at every grade**. The proof passes from approximate ranks to a fixed nonzero coefficient via a vacuum pairing. [Check the estimates](Notes/HairSwitchReview.md).

When all currents disappear and equality holds, their brackets must vanish. At the smallest charge the source is Leech and the other completion is Moonshine. Dropping equality breaks the argument already for the Virasoro subalgebra in the $`E_8`$ example. Dropping simplicity has [its own control](Notes/HairHalfAudit.md). There is a more speculative [thermal version without currents](Notes/HairBeyondCurrents.md). The hard question is why retaining the largest fraction would be a natural requirement in an independent physical problem.

## 3. The strict energy window

[How sparse can an infinite spectrum be?](Notes/HairSparseLine.md) is a priority for independent verification. Split the stress into two commuting nonzero parts. Give the second less than one unit of energy, the cost of a descendant. Through total grade $`N`$ count first-part highest states with multiplicity. Require infinitely many.

The proposed least leading count, in the sense of the lower limit after division by $`\sqrt N`$, is



```math
\tfrac12+\tfrac1{\sqrt3}.
```



It selects Moonshine and a direction of squared length **six**. At equality the two positive sequences are $`4j^2`$ and $`3k^2`$. The unexpected reason for six is elementary once in Leech. Cover the line with balls of radius $`\sqrt2`$ centered at lattice points. Any apparent step of squared length eight between centers can be replaced by two shorter steps, except in a frame direction where the multiplicities themselves are too large. [Independent checks](Notes/HairTubeReview.md).

[The spectral argument](Notes/HairEnergyReason.md) gives a related trichotomy counting **occupied levels**. Below charge one only finitely many occur. At one their number grows on the square-root scale. Above one every sufficiently high integer occurs. The proof uses two temperatures, with a uniform minor-arc estimate to rule out isolated omissions. [Audit](Notes/HairEnergyAudit.md). A separate, testable requirement that identical insertions detect all sufficiently high fresh states selects a shortest Leech line as an example. It fails on the norm-six minimizer, which has odd excitations. This is a useful warning against combining independently appealing physical assumptions.

## 4. Where the group is visible

In Moonshine the proposed movable stresses form copies of real projective 23-space. Three families meet at certain points. Each meeting triple shares 24 perpendicular directions. The corresponding signs are precisely the triples in the classical presentation by [Ivanov, Pasechnik and Shpectorov](https://doi.org/10.1006/jabr.1996.0132). One generator per family, its square one, the product of each meeting triple one. The proposed observation concerns **why those particular triples occur in the energy geometry**. The presentation is theirs. [Explanation](Notes/HairTriangles.md) · [Source check](Notes/HairTripleReview.md).

Two results distinguish different kinds of information.

* Even pair adjacency recovers the triples by intersecting the 31-cliques through an edge. The [argument](Notes/HairAtlasGeometry.md) uses substantial known group theory.
* Keep the actual marked identifications and only distances inside each family. The [linear gluing calculation](Notes/HairGluing.md) gives dimension exactly 196884. A [second argument](Notes/HairMetricRigidity.md) then forces every cross distance, even in higher-dimensional Euclidean space. Both proofs use the actual pattern.

**What failed.** Three branches per frame and individual matchings permit different abstract gluings. Infinite Euclidean competitors and finite non-Euclidean competitors exist. A finite faithful Euclidean rival obeying all the local rules remains unresolved. Repeating the actual pattern cannot work if the indicated planes close and the projection respects matchings. See [controls](Notes/HairGluingControl.md), [covers](Notes/HairClosedPlanes.md) and [recent attempts](Notes/HairFiniteMatching.md).

The [four-position argument](Notes/HairForcedMeetings.md) takes a step without any projection. Finiteness forces cycles. Nonnegative pairings and the smallest local centered rank, 21, force seven-family Fano planes and transport of Golay octads. [Audit](Notes/HairPlaneAudit.md). We do not know how to force rank 21 from a global dimension cap. Nor have we deduced the entire atlas from the planes.

## 5. What the other approaches taught us

**Multiplication.** [Trace rigidity](Notes/Local-algebra-next.md) suggests finitely many possible complex weight-two products. [Reconstruction](Notes/Orbifold-next.md) addresses extension from an identified product. Isolated solutions need not be unique. The repeated difficulty was extracting an attained optimum, an irreducibility statement or a sign without putting it in the hypotheses. Three commuting independent involutions would already be powerful. Their existence is exactly what needs justification. See [finiteness](Notes/Finiteness.md) and the [three-involution argument](Notes/Three-involutions.md).

**Gravity and no hair.** Witten’s [three-dimensional gravity proposal](https://arxiv.org/abs/0706.3359) motivates extremality. Matching a partition function on the torus fixes degeneracies. It does not give operator products. The strongest universal indistinguishability rule [fails in Moonshine](Notes/HairThreshold.md). Restricted tests depend on the allowed preparations. [Vacuum cancellations](Notes/HairVacuumReason.md) are informative under the stated sewing dictionary. [Changing the cut](Notes/HairParity.md) does not supply the missing sign. A one-sided chiral energy split is not a split into two spacetime chiralities. No independent bulk principle here forces movement, optimal retention, sparse levels or the required cancellations.

**Partition functions.** Keep the numbering tied to [Carpi–Codogni v1](https://arxiv.org/abs/2605.26972v1). The separate manuscript proposes Conjecture 14.4 in all weights via paired fields, vacuum factorization and invariant theory. The [counterexample to general reconstruction](Notes/HairNonunitary.md) concerns a different assertion, Conjecture 1.3. Scaling identifies all nonzero deformation parameters. Polynomial closed contractions agree even at zero, where the product changes. A [current-free charge-24 variant](Notes/HairZeroCurrents.md) still lacks holomorphicity and unitarity on both sides. Here self-duality means a nondegenerate invariant form. [With one regular unitary reference](Notes/HairInner.md) there is a positive proposal. For Moonshine an explicit [finite genus bound](Notes/HairFiniteGenus.md) is available in draft. For the subsequent improvement see [the polynomial counting argument](Notes/HairGenusAdvance.md). The earlier work gives the elementary fallback $`1+3^{196884^2}`$ first. The [review](Notes/HairGenusBoundReview.md) corrects a moment calculation and proposes a sharper estimate. Equality of the requisite data with Moonshine is itself an open input for a putative competitor.

**An earlier checkpoint.** First try a blind proof of the lattice counting step in [the sparse spectrum problem](Notes/HairSparseLine.md). Then audit the passage from an abstract even oscillator to the *same* direction in the real Leech space. An abstract isomorphism to Moonshine would not by itself identify the count. For a more independent project, start directly with one of the following questions.

**A separate question worth pursuing.** Does a single natural construction explain both the sign change and the rotation that exchanges the three families? In the norm-six picture, derive an actual change of presentation from the minimizing direction and its nearby excitations. The minimizer itself lies away from the triple meetings, which occur at norm eight. Explain how to reach one of those frames without presupposing a list of Monster elements.

## Questions at the earlier stage

1. **Force one real point.** On the compact real unit sphere of weight two, seek a genuine existence certificate for the exceptional value of the idempotent norm. Try a sum of squares with equality forced by a trace average, or a signed count on the idempotent variety. Test whether the identities used allow an abstract rival before claiming a VOA consequence. A bound with no attainment argument is the old obstacle.
2. **Make the sparse question intrinsic.** Can sewing, a variational principle or a positivity inequality force a split with infinitely many primaries but sublinear count in the narrow band? This already excludes the finite rotation cases. Try to derive the band from a measurement with specified resources. Check both norm-four and norm-six directions, a generic irrational line and a two-plane. Vary the cutoff slightly and find exactly what fails.
3. **Derive local rank or build a rival.** Try summing the excess ranks of four-position configurations using overlapping octads. Independent summation overcounts shared spaces. A positive semidefinite inequality controlling that overlap would be progress. Alternatively construct a finite Euclidean example with every frame used, no spurious intersections and rank excess. If closure follows, test transport around loops for a residual choice of signs before invoking group recognition.
4. **Explain triality directly.** Find the smallest common piece on which three extensions really have identical multiplication data. Derive the exchange by a short calculation a geometer could teach. Account for why the exchange extends to all states. This may answer the motivating question more convincingly than a general uniqueness theorem.
5. **Test the partition route economically.** Find the first genuinely free low-genus coefficient after imposing positivity and factorization. Can a finite list of sewing moves determine that coefficient from the torus gap? Use the nonunitary deformation to identify exactly where positivity enters.

Pick a conjecture and a falsifiable intermediate statement. Give independent reviewers different failure modes and the same controls. Ask for the first unsupported implication. Have a fresh reader rederive a surviving key step from the statement alone. Record counterexamples and changes of scope. If repeated reviews cease to change the argument, isolate the question for a human. A clean obstruction or a shorter explanation is a useful result.

The [technical index](Notes/README.md) includes competing arguments and review notes. Read each report against the version it describes. In particular the uniform numerical gap in the sparse-spectrum review and the three-test reduction in the plane review are further proposals. A first-person review in this collection is an AI review. The repository snapshot omits personal correspondence, operational logs and unrelated experiments.
