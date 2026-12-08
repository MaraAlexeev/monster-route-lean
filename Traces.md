# What survives at high temperature?

*Part of [The route to the Monster](README.md)*

## The idea in everyday terms

Imagine two books of accounts. Each page records what happens at one energy level. You are allowed to see only totals. Worse, when you follow an individual transaction, it can take you from one page to another.

There is a way to make the page changes useful. Suppose one operation takes you down three pages and a second brings you back. Start on page ten and total all the round trips. Now start on page seven, do the operations in reverse order and total the trips again. You get exactly the same number. In linear algebra this is the rule that the trace of a product is unchanged when you swap the two factors, even if the two spaces have different dimensions.

Consequently a difference on page ten can tell you something about page seven. Repeat the trick and you reach the beginning of the book, where there are no earlier transactions. This gives equations that every possible book must satisfy.

Why call this temperature? We can give later pages less weight, as statistical mechanics does for high energies. Turning up the temperature gradually removes that preference. In our equations there is a remarkable cancellation. After rescaling, the coefficients forget how far the symmetry shifted the page numbers. What remains is a familiar multiplication rule from the original algebra. That offers a way to test whether two apparently different books could agree in every essential respect.

**The conclusion.** For every theory in our graph, once you specify the symmetry, there is at most one possible destination. You may still have to work very hard to build it or even to decide whether the move is possible. But two successful builders must get isomorphic answers. This holds all along the route, including moves that leave continuous symmetries alive.

The proof makes a detour through the totals because suitable totals can distinguish two different sets of multiplication rules. The last step below explains why.

## A relation common to all twists

Fix a symmetry of period $N$ and an irreducible lowest twisted module $S$. Write $Z_S(v)$ for the formal series whose coefficient of $Q^k$ is the trace of the weight-preserving mode of $v$ on level $k/N$ above the bottom. Extend linearly over weights.

Take homogeneous $u,v$ of weights $p,q$, with $p>0$. Suppose the allowed mode numbers of $u$ lie in $a+\mathbb Z$ where $a=r/N$ and $0\le r<N$. Put

$$
D_a(u,v)=\sum_{i\ge0}\binom{p+a}{i}u_{i-2}v.
$$

In Zhu's square coordinates write $u[m]v$ for the coefficient of $z^{-m-1}$ in $Y(e^{pz}u,e^z-1)v$. The identity proved in [Ward](VOAProof/Ward.lean) is

$$
Z_S(D_a(u,v))+\sum_{m\ge0} H_m(a,Q) Z_S(u[m]v)=0,
$$

where, for each $i\ge0$, we use both values $t=a\pm(i+1)$ and set

$$
H_m(a,Q)=\frac{1}{m!}\sum_{i\ge0}\sum_{t=a\pm(i+1)}
(i+1)t^m\frac{Q^{N|t|}}{1-Q^{N|t|}}.
$$

Every coefficient involves only finitely many terms. The outer mode sum also truncates. Crucially the $H_m$ do not involve $S$.

<details>
<summary>Where the signs and the denominator come from</summary>

Let $A_t=u_{p-1+t}v_{q-1-t}$ and let $B_t$ be the reverse product. The commutator $A_t-B_t$ has trace series

$$
C_t=\sum_{m\ge0}\frac{t^m}{m!}Z_S(u[m]v).
$$

This is twisted Jacobi at index zero followed by [a polynomial change of coordinates](VOAProof/FractionalBracket.lean). Jacobi at index $-2$ gives the difference between the negative-side $A_t$ and the positive-side $B_t$, each with multiplicity $i+1$.

For $t<0$, moving a mode around the trace gives $A=Q^{N|t|}B$ for their trace series. Hence $A=-Q^{N|t|}C_t/(1-Q^{N|t|})$. For $t>0$ one has $B=Q^{N|t|}A$, hence $B=Q^{N|t|}C_t/(1-Q^{N|t|})$. Both contributions therefore enter the displayed relation with the same sign. The Lean proof [telescopes the coefficients](VOAProof/TraceDelay.lean) directly.

</details>

## The limit

Set $Q=\exp(-x/N)$ and $\lambda=ix/(2\pi)$, with $i$ here the imaginary unit. As $x$ decreases to zero, [the scalar limit](VOAProof/ThermalCoefficients.lean) is

$$
\lambda^{m+2} H_m(a,Q)\longrightarrow
\begin{cases}
(m+1)G_{m+2}(0)&m\text{ even},\\
0&m\text{ odd}.
\end{cases}
$$

Here $G_{m+2}(0)$ denotes the constant term in LeanVOA's normalization. The first coefficient is $-1/12$. The dependence on $a$ has disappeared. The even coefficients are exactly those that occur in LeanVOA's change back to the ordinary Zhu circle product.

There is a subtlety about convergence. We used numerical limits of the scalar coefficients. We have made no analytic assumption on the twisted trace series. [The determinant argument](VOAProof/LimitRows.lean) explains how to exploit this distinction. On a finite space, a matrix killing a nonzero formal column has zero determinant. If its entries converge absolutely at a point, its numerical determinant is zero there as well. Even after a common linear rescaling of the rows, their limits cannot supply a basis.

## How the limiting equations determine the answer

**Theorem.** Suppose $V$ is a complex VOA of the type used here, with nonzero vacuum, $C_2$-cofiniteness and one-dimensional ordinary Zhu algebra. For an automorphism $g$ with $g^N=1$, any two irreducible lowest twisted modules in the sense of [Sample](VOAProof/TwistTuple.lean) are isomorphic.

This is the uniqueness part of a classical theorem in the holomorphic setting. See [van Ekeren, Möller and Scheithauer, §4](https://arxiv.org/pdf/1507.08142). Here is the proof checked in this project. It compares formal series by taking a limit only on the equations they satisfy.

### 1. Eliminate the unknown normalization

For two candidates $S,T$, form the linear functional with formal power series values

$$
L(v)=Z_T(\mathbf1) Z_S(v)-Z_S(\mathbf1) Z_T(v).
$$

It satisfies all the common equations, and $L(\mathbf1)=0$. We will prove that any such $L$ vanishes.

### 2. Find a finite space large enough for its own equations

Let $E_D$ contain the ordinary weights from zero through $D$. The ordinary Zhu circle is $u\circ v=D_0(u,v)$. We need arbitrarily large $D$ for which $E_D$ is spanned by the vacuum and circles of homogeneous inputs satisfying $p+q+1\le D$. Merely knowing that the Zhu quotient has dimension one does not give the bound on the input weights.

Here is where the two finiteness properties play different roles. By $C_2$-cofiniteness every sufficiently high weight is spanned by homogeneous products $u_{-2}v$. Subtracting $u\circ v$ leaves terms of strictly smaller weight. Below this threshold there are only finitely many basis vectors. Express each using the vacuum and circles, possible because the Zhu quotient is one-dimensional and the vacuum survives. Enlarge $D$ to accommodate all those finitely many expressions. Induction now works all the way up to $D$, and for every larger window. [The low weights](VOAProof/CircleWindow.lean) and [the induction](VOAProof/FullWindow.lean) are separate Lean proofs.

### 3. Take the limit in the right coordinates

The square grading and ordinary grading give the same filtration. For $u$ of ordinary weight $p$, let $u'$ be its leading square component of weight $p$. It differs from $u$ only by terms of smaller weight. The square mode $u[m]v$ has filtered weight at most $p+q-m-1$, with leading component $u'[m]v'$ at that degree. These facts follow from [triangularity](VOAProof/SquareHeads.lean) and [square mode homogeneity](VOAProof/HeadProduct.lean).

Multiply a numerical relation row by $\lambda^{p+q+1}$, and rescale square degree $j$ by $\lambda^{-j}$. The leading component of $D_a(u,v)$ agrees with that of $u[-2]v$, because both start with $u_{-2}v$. The lower terms vanish in the limit. For the term with mode $m$ the remaining scalar power is

$$
(p+q+1)-(p+q-m-1)=m+2.
$$

This is exactly the exponent in the scalar limit above. Hence the [limiting row](VOAProof/LimitProduct.lean) is

$$
u'[-2]v'+\sum_{m\ge0} c_m u'[m]v',
\qquad c_m=\lim_{x\downarrow0}\lambda^{m+2}H_m(a,Q).
$$

It matters that $c_m$ is independent of the phase. We may now combine different eigenvectors of $g$. By triangularity and bilinearity the span contains the same expression with arbitrary ordinary homogeneous inputs $u,v$ fitting in the window. For weight-zero first input it vanishes. For positive weight it is precisely $u\circ v$ by [the cusp calculation](VOAProof/CuspProduct.lean), using LeanVOA's `negTwoFamily_cusp`. The $-1/12$ term cancels the extra zero mode in that formula.

The vacuum is already a relation and survives rescaling. Thus the limiting rows span $E_D$. The determinant argument forces $L$ to vanish there. Since $D$ can be arbitrarily large, [the rank theorem](VOAProof/TraceRank.lean) gives $L=0$ everywhere.

### 4. Recover the module from the totals

Take constant coefficients. The vacuum coefficients are the nonzero dimensions of the two lowest spaces. Consequently the normalized ground traces agree for every homogeneous state.

If the modules were inequivalent, [simultaneous separation](VOAProof/SeparateBlocks.lean) would give a linear combination of modes acting as the identity on a basis of one lowest space and zero on a basis of the other. When taking the diagonal traces we can discard every mode that changes energy. That leaves only the weight-preserving readings, whose normalized traces agree. They cannot give one and zero. This proves [uniqueness](VOAProof/UniqueTwist.lean).

## Why the theorem applies throughout the graph

The ordinary Zhu algebra of a strongly rational holomorphic source has just one matrix factor by semisimplicity and the bound on the number of factors by the number of irreducible modules. It acts unitally on the vacuum line. A full matrix algebra admitting such an action must have size one. [HolomorphicZhu](VOAProof/HolomorphicZhu.lean) verifies this step.

Finally, any actual move supplies a lowest irreducible twist and uses its integral part as a primitive sector. The theorem identifies that sector for any two moves with the same source and symmetry. [Cyclic rigidity](VOAProof/GeneratorTest.lean) then identifies their entire destinations. The graph theorem is [one_turn](VOAProof/OneTurn.lean).

This result concerns uniqueness for **one specified symmetry**. Determining the destination for different symmetries remains the main problem.

## Reading the lowest energy before building the twist

Imagine a sealed box containing a collection of tuning forks. You know some equations relating the sounds they can make. Can you find the lowest note without opening the box? Here the box is the twisted theory. The equations come from the original theory and the chosen symmetry. We can determine the first energy even though we do not yet know how many states have that energy.

For Moonshine, one answer is particularly revealing. If the first energy is **one**, the corresponding states pass straight through the rule that keeps whole-number energies. The destination has currents again. The classification already proved along the route then forces it to be Leech.

### 5. Eliminate without dividing

In a window $E_D$ containing the conformal vector $\omega$, write $Z(v)$ for the formal trace of $v$. Write $R$ for the ring of scalar series converging at every real $0<Q<1$. Only the coefficients of the equations have to belong to this ring.

The vacuum row together with the Ward rows detects every functional over $R$, by the same determinant argument as above. Consequently a finite selection of rows forces

$$
d Z(\omega)=c Z(\mathbf 1),\qquad c,d\in R,\quad d\ne 0.
$$

One way to see this is to pass to the fraction field, select a basis of rows, express the conformal vector in this basis and clear denominators. [The Lean proof](VOAProof/UniversalRatio.lean) eliminates coordinates directly. This keeps the displayed identity valid even after reducing all coefficients modulo a power of $Q$. Division at that stage could destroy information.

### 6. Stop at the first nonzero coefficient

Let $k$ be the first index at which $d_k\ne0$. The constant coefficient of $Z(\mathbf 1)$ counts the lowest states. Write this positive integer as $b$. The constant coefficient of $Z(\omega)$ is $bh$, since the energy operator acts by the same number $h$ on each of them. Comparison below degree $k$ first forces $c_j=0$ for $j<k$. At degree $k$ we get

$$
d_k b h = c_k b,\qquad h=c_k/d_k.
$$

In particular, *every* solution through degree $k$ with vacuum constant one gives the same constant $h$ on $\omega$. Such a solution exists when the twist does, by dividing its truncated traces by $b$.

This gives a certificate one can check by finite linear algebra. Choose a window, finitely many of its equations and a truncation. Check that the vacuum constant can be one. Then check that the proposed relation between the two constant terms holds on the whole solution space. [FiniteReading](VOAProof/FiniteReading.lean) verifies these checks mathematically. [EnergyReading](VOAProof/EnergyReading.lean) proves both directions. Given a lowest irreducible twist, a number passes some such test exactly when it is its lowest energy.

The existential qualification matters. We have no numerical bound here on the window or the truncation. Nor does passing a finite test prove the existence of a twist. For a symmetry actually used by a move, existence comes with the move. [EnergyCases](VOAProof/EnergyCases.lean) then proves the return to Leech when the answer is one.

## One denominator for infinitely many readings

There is a useful distinction between a formal series, which is a list of coefficients, and a function, which has a value at a number such as $Q=1/2$. The series in the equations converge for $0<Q<1$. We have used no such assumption about the unknown traces. Can we still get numerical answers?

### 7. Pay for division just once

Take a basis of the window, enlarged to contain the ordinary $C_2$ cutoff. Repeat the elimination of §5 for every basis vector. Multiply the finitely many nonzero denominators together. The resulting series $d$ works for the whole window. For each state $u$ there we have a numerator $c(u)$ with

$$
d Z(u)=c(u)Z(\mathbf 1).
$$

Above the cutoff, each homogeneous state is a sum of products $u_{-2}v$. Split the first input into eigenvectors. Its Ward equation starts with **exactly** $Z(u_{-2}v)$, with coefficient one. Every other insertion is of strictly lower weight. So addition and multiplication suffice to build the next numerator. Induction [takes the very same denominator through every layer](VOAProof/CommonDenominator.lean).

The calculus also works after substituting numbers for the scalar series. This is because we kept the equations in cross-multiplied form throughout.

### 8. Numerical solutions really exist

Why are the numerators consistent if there are many ways of decomposing a state? Compare them against an actual formal twist. Its vacuum series has nonzero constant term, so we can cancel it in the formal series ring. This forces the two answers to agree. The same argument proves linearity, $c(\mathbf 1)=d$, and every Ward equation for $c$ itself. [ScalarSolution](VOAProof/ScalarSolution.lean) gives the details.

Now substitute any $0<Q<1$ at which $d(Q)\ne0$. The numbers $c(u)(Q)/d(Q)$ solve the equations with vacuum value one. The cross identities force uniqueness. For all sufficiently small positive $Q$ the denominator is nonzero, since dividing by its first nonzero power gives a nonzero limit. [NumericalExistence](VOAProof/NumericalExistence.lean) proves existence and uniqueness **simultaneously for every state** in that range.

As $Q$ tends to zero, the answer for each homogeneous state tends to its normalized trace on the lowest space. For the conformal vector this is the energy $h$. [ColdReading](VOAProof/ColdReading.lean) proves the limit even along a sequence of temperatures at which one independently found nonzero-vacuum solutions.

This suggests a way to read an energy from a familiar function. One would have to show that the function supplies the two relevant values of a solution. In particular, identifying them after exchanging the two periods of a torus is a separate mathematical step.

## Can we hear the whole sequence?

The first energy might lie *below* one. Then the lowest note alone cannot tell us whether there is a note at one. We need the higher coefficients too.

Write $b_j$ for the number of independent states at energy $h+j/N$, where $N$ is the order used for the twist. A missing level has $b_j=0$. The two columns for the vacuum and the conformal vector have a special relationship at every index, verified in [CharacterLevels](VOAProof/CharacterLevels.lean).

$$
[Q^j] Z(\mathbf 1)=b_j,\qquad
[Q^j] Z(\omega)=(h+j/N)b_j.
$$

Here is the pleasant part of the elimination. Keep the identity $dZ(\omega)=cZ(\mathbf 1)$ from §5. If $k$ is the first nonzero index of $d$, we already know that $c_k=d_k h$ and both series vanish below $k$. At degree $k+j$ the coefficient of the new unknown $b_j$ is therefore

$$
d_k(h+j/N)-c_k=d_k j/N.
$$

For $j>0$ it never vanishes. Starting with $b_0$ scaled to one, we can read the entire sequence one term at a time. Every particular ratio $b_m/b_0$ is forced by finitely many equations through degree $k+m$. [LevelRecurrence](VOAProof/LevelRecurrence.lean) checks the induction, and [CharacterTest](VOAProof/CharacterTest.lean) expresses the answer as a test on the source alone. This does not determine the absolute scale by the recurrence alone.

### Recognizing a return to Leech

For each power $g^i$ with $0<i<N$, ask whether the corresponding twist has a state at energy one. The [test](VOAProof/CurrentReading.lean) reads its lowest energy first. That leaves at most one possible index $m$. If such an index exists, read the ratio there. A nonzero answer means that the state is present in the twist.

There is a subtlety in passing from the twist to the destination. If $i$ is coprime to $N$, the move keeps every integral state of that twist when we use $g^i$ as generator. For other powers it can select a smaller space. So a yes from a generator proves that currents come back, and a no from every power proves that none do. [PowerReadings](VOAProof/PowerReadings.lean) proves both implications.

For a move out of Moonshine, currents force the destination to be Leech. Moreover the dual symmetry must act on those currents with its full order $N$. Indeed it fixes no current, since the common fixed algebra came from Moonshine. On Leech this implies that its order agrees with that of its action on the lattice. The lattice action can be read on the currents themselves.

Consequently the indices answering yes must collectively detect the full period. If $N$ divides $ik$ for every such index $i$, the $k$th power fixes all the currents, so $N$ divides $k$. This is [ReturnPeriod](VOAProof/ReturnPeriod.lean).

When $N=p^r$ is a prime power, at least one yes must therefore come from a generator. Otherwise every such index would be divisible by $p$ and we could take $k=N/p$. Thus for **every allowed prime-power move out of Moonshine**, [PrimeReturns](VOAProof/PrimeReturns.lean) gives an exact test for a return to Leech using only the original symmetry and its generators.

There is a much stronger answer. [The full-period theorem](Energy/Return.md) shows that on the Leech currents every primitive eigenvalue occurs. Thus for **every order** the index $i=1$ answers yes whenever the destination is Leech. One test on the given generator decides the question. [ReturnCriterion](VOAProof/ReturnCriterion.lean) proves the equivalence and removes the need to supply a comparison map in any of the return cases.

The proof gives no practical size bound for the linear systems. If they rule out a return, we know the destination has no currents. Identifying its multiplication with Moonshine's is still a separate problem.
