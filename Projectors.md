# Applying the fixed-input theorem with projectors

This implementation detail of [cyclic regularity](CyclicRegularity.md) avoids choosing a simultaneous direct sum of the grades in the logarithmic category. Objects and morphisms stay on their original carriers. Finite sums of arrows suffice for the last splitting step.

Let $A=V$ over $U=V^s$, and $M_Z$ denote the grade operator obtained by canceling tensor by $h=A_1$ from the double braiding on $hZ$. For $\zeta=e(1/n)$ put
$$
P_j(Z)=n^{-1}\sum_{k=0}^{n-1}\zeta^{-jk}M_Z^k .
$$
These are natural projections summing to the identity. They satisfy $M_Z P_j=\zeta^j P_j$. As $A$ is neutral, $M_{AZ}=1_A\otimes M_Z$. Hence $P_j(AZ)=1_A\otimes P_j(Z)$. For any categorical action on $Z$, naturality gives the module endomorphism equation for $P_j$. On $A_kZ$ the double braiding is $1_{A_k}\otimes M_Z^k$. Thus on the projected part it cancels the automorphism $s^j$ on $A_k$.

Take a surjection $f:Z\to W$. It is enough to produce a partial section for each $P_j(W)$, meaning $b_j:W\to Z$ with $fb_j=P_j(W)$. Sum the $b_j$.

* When $s^j$ has smaller order, induce the surjection by $A$. Use the preceding equations on both induced modules. In O5 take the indicated projections and automorphism $s^j$. The fixed VOA is rational by induction, so we get a partial section for $P_j(AW)$. Restrict it using the unit summand of $A$ on both sides. This gives $b_j$.
* When $j$ is primitive and $P_j(W)=0$, use zero. Otherwise there is a simple of this grade by taking a simple subquotient of the nonzero image. The neutral argument in CyclicRegularity needs only the fixed-input theorem on neutral objects with identity projector. It shows that the simple is invertible and gives an inverse object $B$ with grade $\zeta^{-j}$.
* Tensor the surjection by $B$. On $BZ$ and $BW$ use $1_B\otimes P_j$. This is neutral on its image by the tensor product law. More explicitly, for $p=1_B\otimes P_j(Z)$ one has $M_{BZ}p=p$. After free induction by $A$ use $1_A\otimes p$, an action endomorphism by associator naturality. Its twist equation now holds with the **identity automorphism**, since $M_{ABZ}(1_A\otimes p)=1_A\otimes p$. Do the same on $W$. Apply O5 at the original regular source, then restrict the partial section along the unit summand of $A$. Finally undo tensor by $B$, a fully faithful functor, giving $b_j$.

For clarity, the section step uses the proof at the end of [McRaeO5Main.exists_twisted_section](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5Main.lean), applying the underlying [exists_section_of_twistData](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5Split.lean) to our own projections. They are idempotent, commute with the maps in question, and the induced maps are surjective since tensor preserves epimorphisms and these are surjective here. This does not presume our projections equal any separately defined categorical projectors. Intermediate sections need only be morphisms over $U$.

The general argument still needs the concrete horizontal objects, the neutral calculation on actual modules, and the ordinary contragredient pairing in the primitive case. The projection calculation is independent of the moving-input Jacobi argument.

## Checked calculations

Lean checks the [Fourier projections](VOAProof/GradeProject.lean), the [two action equations](VOAProof/GradeAction.lean), [partial section descent](VOAProof/GradeSection.lean) and the [splitting reduction](VOAProof/GradeReduction.lean). The last theorem takes the fixed-input lifting property on induced objects and inverses in the other occupied grades. It handles a translated projection simply by factoring it through the neutral projection. Realization on the logarithmic category remains open. The [vacuum summand argument](VacuumSummand.md) proposes a further simplification.
