# What would force two interior energies?

## The central implication

For a real commutative algebra of dimension $196884$ with a positive invariant inner product, unit of squared norm three and the four mixed traces of *TwoEnergies* §2, the drafts give the following equivalence **within one algebra**. Write $M=\max_{\|x\|=1}(x^2,x)$.

$$
\text{Some split has exactly two interior energies}
\quad\Longleftrightarrow\quad
\text{a charge-half axis exists}
\quad\Longleftrightarrow\quad M=4.
$$

*TwoEnergies*, Corollary 8, can be proved entirely from the preceding sections. Theorem 1 gives two cases. In charge eight, §7 finds axes **inside** the energy-two algebra. Conversely, at charge one half, Proposition 3 gives

$$
1\le \dim B_2(e)\le 1+F(1/2)=1.
$$

The residual sum $\sum_{0<h<2}M_h hQ_{1/2}(h)^2$ therefore vanishes. The strict variance bound in §3 requires both roots $1/16$ and $1/2$. Twice the axis is unit with cubic value four, the universal ceiling. At $M=4$ every maximizer $q$ satisfies $q^2=4q$, so $q/2$ is an axis. A single axis gives a sign. The separate reconstruction from a perpendicular pair needs a second axis.

## What each result adds

* **GlobalMaximum** works without a marked stress. The Hessian forces $h\le1$ off the maximizing line, hence $\dim B_2=1$. Only the first row of *TwoEnergies* can occur at that maximum. The bound $1/2\le8/M^2<5.178$ leaves attainment open. Emphasize that all row estimates and all choices of weights must hold for one symmetric tensor $C_{ijk}=(u_i u_j,u_k)$. Even a common nonnegative array $W_{ijk}=C_{ijk}^2$ loses signs and need not lift to the ordered mixed identities.
* **SingularSquares** gives equivalent extremal tests, including a count by a Betti number. Its dimension bound uses tangents to actual stress strata. **Commuting** translates independent commuting primary inputs into additional stress pieces. Equality in **CommutatorBound** at nonzero inputs yields at least three pieces. Neither argument forces a charge-half piece. The projection formula $q=\operatorname{proj}_D j$ for the unit of a subalgebra $D$ is a useful common lemma. For $u,v\in D$, $(qu,v)=(j,uv)=(u,v)$.
* **Frames** guarantees a 24-plane on which the cubic vanishes. Full commutation there would give 48 perpendicular peaks. Keep the cycle obstruction beside the existence theorem. **Antipodal** identifies a path optimum with the largest second eigenvalue under Norton's inequality. Its application still has a gap between the proposed lower bound $14/25$ on the squared optimum and the sufficient threshold $8-10^{-9}$.
* **PhysicalAction** identifies the full weight-three action and the primary compression at weight four in an existing theory. **Tricritical** requires a charge-$7/10$ stress and uses fusion and mode identities to justify its recovery formula. The $3/2$ state itself excludes this stress from the maximizing line.
* **Genus20** is a conditional geometric reduction. Its inputs include the ten-branch ideal for every complementary graph and coverage by the prescribed pencils. The partition-section consequence also requires agreement through genus 19. A scalar comparison supplies no identification of multiplication tables here.

## Next test and a control

**Update.** This proposed test is now carried out in [Three interior energies](../Papers/ThreeEnergies.md) and [From the Potts spectrum to three commuting rotations](../Papers/PottsFromTraces.md). The following describes the original question.

Try classifying **exactly three interior energies at a global maximum**. When $k=\dim B_0>1$, removing the two stress lines still leaves four transverse levels. This lies beyond the three-value argument of *The simplest possible split has to be Ising*.

Subtract both endpoints from the moments in *TwoEnergies* §3. The remaining moments are $s_0=196883-k$ and $s_i=\langle h^i\rangle-2^i$ for $1\le i\le5$. For three distinct interior levels the matrix $(s_{i+j})_{0\le i,j\le2}$ is positive definite. Solve for the monic cubic recurrence, predict $s_6,s_7$, then impose the seventh trace relation of *The seventh trace and a lower bound from the table alone*. For each integer $k$ this is a one-variable test in $c$ allowing irrational charges. Check identically vanishing relations separately. Require integral multiplicities and test survivors against the common products in *GlobalMaximum*. Excluding this case would still leave four or more levels.

Keep the charge-$4/5$ Potts row of *The 783-dimensional cubic at a Potts maximum* as a control for the local tests. Its three interior levels $1/15,2/5,2/3$ obey the strict Hessian bound. Any exclusion must identify where global maximality or additional multiplication information enters.

For an independent negative test, use the second charge-two spectrum of *A charge bound for every local maximum* before restricting the number of levels. It passes the seventh relation and 54 aggregate equations. *A fourth-trace bound excludes the repaired charge-two spectrum* derives incompatible bounds on mean squares. A test that accepts it cannot certify realization.

This review addresses the deductions and their scope. It takes the cited contraction calculations and external theorems as inputs. No existence proof or competing algebra follows from these tests.
