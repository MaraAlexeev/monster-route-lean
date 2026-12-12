# Why are there so many symmetries?

**Classical research notes · 11 December 2026 · AI-generated arguments for human review**

[The extra symmetry](Notes/ThreePieces.md) · [The genus-18 proposal](Notes/Genus18.md) · [The genus-19 proposal](Notes/Genus19Proof.md) · [Earlier investigation](README.md)

Imagine building a cube from two parallel squares and joining their corners. The finished cube has three pairs of opposite faces. A rotation can carry the two squares you drew first onto either of the other pairs. The construction singled out a direction. The equal lengths and right angles make all three directions equivalent.

Something similar happens in the construction of Moonshine, the algebra whose full symmetry group is the Monster. Here the condition a transformation must preserve is multiplication. We can explain why the extra symmetry works in the known algebra. A separate geometric argument asks how much freedom there is to build a different algebra in the first place.

## 1. Inside Moonshine

At the first excited level, separate out a common space of dimension 49,428. The other states split into three spaces of 49,152 dimensions each. One comes from the Leech lattice. The other two come from the twisted sector added during construction.

An ordinary rotation in a related lattice theory cycles three axes. On the common algebra it cycles the three module types we need. The product rule for each pair is unique up to a number. Once we have chosen the scales for three products, associativity forces all the others to agree. **That is why the rotation extends to an actual symmetry.**

There is a particularly direct way to see the connection between the two added parts. Multiply by just one suitable lattice state. The result is a one-to-one correspondence between them at every weight. This works because two energy contributions differ by an odd multiple of one sixteenth. They can never cancel.

There is also a way to see why the rotation works from multiplication at the first excited level. Imagine erasing every product between two different parts among the three equal-sized spaces, but keeping the common algebra and how it acts on each. How many ways can one fill in the table? The [short argument using four multiplications](Notes/MixedRigidity.md) leaves a single overall sign. The [sharper argument](Notes/ThirdTrace.md) shows that tests with three multiplications already suffice. Changing just one line shows why two are insufficient. This calculation takes the common pieces and their actions as given.

* [Why a rotation can mix the two parts](Notes/ThreePieces.md) gives the energy calculation and the proof that the turn preserves multiplication.
* [Follow a lattice state through triality](Notes/FollowTheTurn.md) identifies a particular twisted oscillator, recovers all the individual lines from products, and explains the remaining sign choices. [The longer construction](Notes/LeechReason.md) supplies the lattice and group theory.

The rotation and three-way permutation are classical results of the Moonshine construction. The notes give a derivation and specific tests. We make no claim of priority. This part starts with Moonshine.

## 2. Could another theory meet the same conditions?

Take a strongly rational holomorphic vertex operator algebra of CFT type with central charge 24 and no states of weight one. A competing theory would need to differ from Moonshine somehow. One way to look for a difference is to compare the partition functions the two theories assign to surfaces with increasing numbers of handles.

At a first difference, pinching a handle must produce a double zero. The vacuum term agrees because it comes from one genus lower. The next term is absent because there are no weight-one states. Our [earlier argument](Notes/Genus18.md) uses this condition to propose agreement through genus 18.

**The [draft for genus 19](Notes/Genus19Proof.md) gives one proposed explanation for all seven identities.** Cutting a pinched handle produces two marked points. If its two ends come together, the difference must vanish to high order. The only way the degree count could still work would be for ends from different handles to meet with much lower orders of vanishing.

Two disjoint collisions of this kind would produce six marked points on a curve of genus 15. We found a family on which the proposed difference would have negative degree. A nonzero regular section on a complete curve cannot have negative degree. Once we set aside one exceptional collision, the remaining handles give the same contradiction on a family of plane cubics.

**What would this tell us about the Monster?** It would force a competitor to match a large set of numerical tests of Moonshine’s multiplication. Put one copy of the multiplication tensor at every vertex of a graph with three edges at each vertex. Pair along all the edges to get a number. The proposed agreement through genus 19 would [match the Moonshine value for each connected graph with up to 36 vertices](Notes/Genus19Proof.md#what-this-says-about-multiplication).

There is a simple interpretation if the inner product on a real form is positive. Set aside the distinguished energy direction and use multiplication on the remaining 196,883 dimensions. Leave two ends of a diagram free so it takes one vector in and produces one vector out. With up to 18 multiplication tensors, [the output must be the same scalar multiple of the input in every direction](Notes/Genus19Proof.md#can-multiplication-pick-out-a-direction). In Moonshine the symmetry group explains that fact. The question is how much of the symmetry we can recover from such identities.

The [shorter geometric argument](Notes/BoundaryAudit.md) keeps track of the zero along the boundary where a genus-one component attaches. It would suffice to use ordinary hyperplanes through genus 18. In the genus-19 test those hyperplanes handle three of the four coefficients. The fourth, which varies to first order in each of two directions at once, is where the harder geometric construction enters.

### Where to try to break the argument

* [Genus 19, §2](Notes/Genus19Proof.md#2-two-three-pointed-spheres-cannot-both-occur-at-low-order) treats six nodes at once. Does the order bound still hold when further handles are cut?
* [The six-mark calculation](Notes/MarkedPencil.md) is the main question for an algebraic geometer. Do the two moving curves with prescribed double points cover general marked curves, with exactly the claimed collision multiplicities? In the tightest case the upper bound is $-448/4761$.
* [Agreement through genus 18](Notes/Genus18.md) remains a separate input to the comparison with Moonshine. The proposed genus-19 vanishing theorem itself stands independently.

The earlier route through [fifteen successive orders](Notes/Genus19.md), [two more orders](Notes/TwoMoreHandles.md) and [seven possible coefficients](Notes/SevenTests.md) explains how the question arose. The new proof does not use that reduction. The [separate reconstruction draft](../CarpiCodogni/README.md) concerns agreement in every genus.

## 3. Can the numerical tests force Ising axes?

The [new calculation](AxisMoments/Fourth.md) uses just the proposed comparison through genus 17 and assumes a positive real form. It gives consistent averages through degree eight, even in a candidate where we have yet to find one actual axis. A [counterexample](AxisMoments/Counterexample.md) shows why positivity alone needs extra hypotheses.

The [quadratic test](AxisMoments/Quadratic.md) needs less than the [earlier cubic condition](AxisMoments/Pair.md). If squared length can be recovered by adding and subtracting squared projections onto actual centered axes, two axes must be perpendicular. The [counting argument](AxisMoments/Count.md) would also suffice if enough distinct axes exist. Both starting conditions remain open.

The [research plan](ResearchPlan.md) asks which polynomial calculations would force actual solutions. It also gives [a seven-dimensional example](Notes/PairingControl.md) showing why invertibility alone cannot explain the rotation in §1.

## Check or reuse this work

The evidence here consists of mathematical arguments, separate AI review passes and three scripts for exact checks. Human review is outstanding. The proofs here were not run through Lean. The [formal route theorem](../README.md#check-the-proof) concerns a different question about specified paths from lattice theories.

Run these from the repository root with Python 3.8 or later. No third-party packages or downloaded data are required.

```sh
python3 Classical/Notes/check_triality.py
python3 Classical/Notes/check_pencils.py
python3 Classical/Notes/check_genus19.py
```

[The first script](Notes/check_triality.py) checks the code, line counts, binary projections and energy residues. [The second](Notes/check_pencils.py) checks the rational arithmetic, including failed bounds. [The third](Notes/check_genus19.py) checks all four six-mark cases and the closing degree bounds. None checks the geometric existence claims, the sewing theorem or the existence of the rotation.

Corrections are especially useful when they identify the first implication that fails or an example satisfying all the stated hypotheses. The [source archive](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) includes these notes and the scripts. The original text and diagrams are available under CC BY 4.0 and the code under Apache 2.0. See [licensing and attribution](../LICENSING.md).
