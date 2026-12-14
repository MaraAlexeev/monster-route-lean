# Why weight two?

> **TLDR for experts**
>
> For a unitary strongly rational holomorphic VOA with $c=24$ and $V_1=0$, seek a real charge-one Virasoro vector $e$ for which $e_{(1)}$ has eigenvalue two with multiplicity at least two on $V_2$. A [second eigenvector](Preliminaries.md) would yield two orthogonal Ising vectors and hence Moonshine. Existence is open. The [genus-14 calculation](Anchor.md) gives 71 independent weight-two sewing functions. A [separate reduction](Bridge.md) would settle uniqueness given an upper bound of 71 at genus 2,952,000.

In the Leech lattice construction of Moonshine, choose a shortest vector. Its squared length is four. There are **two independent states of energy two along its line**. One comes from two oscillator excitations. The other is the symmetric combination of opposite momenta, each with energy equal to half the squared length. Both survive inversion.

Why does this matter? Adding and subtracting the two states, with the right normalization, gives two perpendicular Ising vectors. By [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10), that pair already determines Moonshine. Its full symmetry group is the Monster.

**Can we force the same coincidence without assuming a lattice?** This is open. There is a short reason to look at weight two, and a precise way to say what is missing.

## What singles out weight two

Let $V$ be a simple unitary strongly rational holomorphic vertex operator algebra of CFT type, with central charge 24 and $V_1=0$. Take two copies of $V$ and exchange them. The twisted vacuum has weight $24/16=3/2$. In the doubled construction it gives a supercurrent. Its Ramond zero mode $Q$ interchanges two spaces at total energy $n$, and
$$
  Q^2=(n-2)I.
$$
For $n>2$ the inverse is $Q/(n-2)$. Consequently the antisymmetric states of two copies pair exactly with states of the original theory of weight $2n-3$. At $n=2$ the two sides are $V_2$ and $V_1=0$. **All 196,884 states of weight two are unpaired.**

<!-- PAIRFIGURE -->

The [exchange proof](Pairing.md) singles out a space. The remaining problem concerns multiplication *inside* that space. The symmetry exchanging copies acts on the doubled theory. It supplies no new automorphism of $V$ by itself.

## The two-state test

On the real form of $B=V_2$, write $xy=x_{(1)}y$ and $L_e x=ex$. We seek a vector satisfying
$$
 e^2=2e,\qquad (e,e)=\tfrac12,\qquad \dim\,\ker(L_e-2I)\ge2.
$$
The first two conditions say that $e$ is a Virasoro vector of central charge one. It already contributes one eigenvector. Suppose there is a second, a unit vector $z$ perpendicular to $e$. Then $p=e+z/\sqrt2$ and $q=e-z/\sqrt2$ are orthogonal unit vectors. Invariance gives
$$
 \frac{(p^2,p)+(q^2,q)}{2}=(e^2,e)+\tfrac32(ez,z)=4.
$$
The cubic on the unit sphere is bounded above by four. Its average here reaches four, so **both vectors maximize it**. The [short proof](Preliminaries.md) shows that $p/2$ and $q/2$ form the required Ising pair. This is where the existence of one more eigenvector would determine the whole theory.

## Three ways to look for the second state

1. **Multiplicity.** At total energy four the pairing gives $\dim V_5-\dim V_4=\binom{196884}{2}$. An [independent Gram matrix argument](WeightFiveReferee.md) identifies all weight-five quasiprimary states with alternating pairs from $B$. For a splitting into two commuting stress tensors, a weight-three primary supported on one side forces a repeated energy strictly *between* zero and two. The test needs a repetition *at* two. The estimate can also be empty when neither side has such a primary.
2. **Optimization.** For a unit vector $x$, measure the component of $x^2$ perpendicular to $x$. A length strictly greater than $\sqrt{1270/161}\simeq2.80859$ suffices. Moonshine reaches $\sqrt8$. A five-dimensional algebra of type $4B$ reaches the [threshold](Local.md) exactly and has no perpendicular Ising pair. This example establishes sharpness for the local argument. It is only a small algebra.
3. **Geometry.** Sew $g$ handles to a sphere, restrict each to weight two and retain the entire rational function of the $2g$ marked positions. At genus 14 these functions are [linearly independent on the 71 standard examples](Anchor.md). This is a lower bound. At genus 2,952,000, [membership in their span](Global.md) would force the two states. A counterexample would therefore give a 72nd independent function at that genus. We lack the upper bound that would exclude it.

## Where to check the argument

The [comparison of genera](Bridge.md) separates the two rank calculations from the proposed recognition argument. The [original audit](GenusReferee.md) reconstructs all 4,900 entries of the earlier matrix. The [weight-two audit](AnchorReferee.md) checks the stronger 71-by-71 calculation. The step that deserves particular scrutiny is why a trace on weight one can be recovered from weight-two insertions with a single extra handle.

These classical arguments and the independent checks were produced by AI agents. Expert review is still needed. The earlier formal verification covers a specified family of orbifold routes. It does not establish the unrestricted uniqueness statement studied here.
