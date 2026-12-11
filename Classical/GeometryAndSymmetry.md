# Why are there so many symmetries?

**Classical research notes · 11 December 2026 · AI-generated arguments for human review**

[The extra symmetry](Notes/ThreePieces.md) · [The genus-18 proposal](Notes/Genus18.md) · [Seven tests for genus 19](Notes/SevenTests.md) · [Earlier investigation](README.md)

Imagine building a cube from two parallel squares and joining their corners. The finished cube has three pairs of opposite faces. A rotation can carry the two squares you drew first onto either of the other pairs. The construction singled out a direction. The equal lengths and right angles make all three directions equivalent.

Something similar happens in the construction of Moonshine, the algebra whose full symmetry group is the Monster. Here the condition a transformation must preserve is multiplication. We can explain why the extra symmetry works in the known algebra. A separate geometric argument asks how much freedom there is to build a different algebra in the first place.

## 1. Inside Moonshine

At the first excited level, separate out a common space of dimension 49,428. The other states split into three spaces of 49,152 dimensions each. One comes from the Leech lattice. The other two come from the twisted sector added during construction.

An ordinary rotation in a related lattice theory cycles three axes. On the common algebra it cycles the three module types we need. The product rule for each pair is unique up to a number. Once we have chosen the scales for three products, associativity forces all the others to agree. **That is why the rotation extends to an actual symmetry.**

There is a particularly direct way to see the connection between the two added parts. Multiply by just one suitable lattice state. The result is a one-to-one correspondence between them at every weight. This works because two energy contributions differ by an odd multiple of one sixteenth. They can never cancel.

* [Why a rotation can mix the two parts](Notes/ThreePieces.md) gives the energy calculation and the proof that the turn preserves multiplication.
* [Follow a lattice state through triality](Notes/FollowTheTurn.md) identifies a particular twisted oscillator, recovers all the individual lines from products, and explains the remaining sign choices. [The longer construction](Notes/LeechReason.md) supplies the lattice and group theory.

The rotation and three-way permutation are classical results of the Moonshine construction. The notes give a derivation and specific tests. We make no claim of priority. This part starts with Moonshine.

## 2. Could another theory meet the same conditions?

Take a strongly rational holomorphic vertex operator algebra of CFT type with central charge 24 and no states of weight one. A competing theory would need to differ from Moonshine somehow. One way to look for a difference is to compare the partition functions the two theories assign to surfaces with increasing numbers of handles.

The proposed argument is short in principle. At the first difference, pinching a handle must produce a double zero. Carrying that condition down to a surface with fewer handles imposes a calculable restriction. Through genus 18 our test families appear to make that restriction impossible.

**If you are an algebraic geometer, please start with [the proposed vanishing theorem](Notes/Genus18.md).** Its statement is independent of vertex algebras. Check the passage from one boundary divisor to the next and the coverage and collision counts of the genus-15 family. In particular the claim in genus 18 concerns the nonseparating boundary alone.

The case of 19 handles is open. The same family gives a positive upper bound there, so we tried to restrict the first possible difference instead.

| Argument | Proposed conclusion if the preceding steps hold |
|---|---|
| [Comparison through genus 18](Notes/Genus18.md) | Agreement of normalized partition functions in that range |
| [Tracking collisions in genus 19](Notes/Genus19.md) | The first fifteen successive orders must all be two |
| [Two more handles](Notes/TwoMoreHandles.md) | Orders sixteen and seventeen must also be two |
| [Seven possible first coefficients](Notes/SevenTests.md) | The last two orders are bounded by three and five respectively |

The proposed result is seven specific identities to test, each as a function of the positions of 38 points on a sphere. The identities have not been proved here. Even agreement in genus 19 would leave higher genera open. The [separate reconstruction draft](../CarpiCodogni/README.md) asks what follows from agreement in every genus.

## Check or reuse this work

The evidence here consists of mathematical arguments, separate AI review passes and two exact checks. Human review is outstanding. The proofs here were not run through Lean. The [formal route theorem](../README.md#check-the-proof) concerns a different question about specified paths from lattice theories.

Run these from the repository root with Python 3.8 or later. No third-party packages or downloaded data are required.

```sh
python3 Classical/Notes/check_triality.py
python3 Classical/Notes/check_pencils.py
```

[The first script](Notes/check_triality.py) checks the code, line counts, binary projections and energy residues. [The second](Notes/check_pencils.py) checks the rational arithmetic, including failed bounds. Neither checks the geometric existence claims, the sewing theorem or the existence of the rotation.

Corrections are especially useful when they identify the first implication that fails or an example satisfying all the stated hypotheses. The [source archive](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) includes these notes and the scripts. The original text and diagrams are available under CC BY 4.0 and the code under Apache 2.0. See [licensing and attribution](../LICENSING.md).
