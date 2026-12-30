# Three folds bring a frame home

[The return argument](ShortReturns.md) · [Counting individual folds](FrameRadius.md)

A frame is a set of 24 perpendicular coordinate lines carried along by the row moves. Allow legal coordinate sign changes before each fold. Then **three folds always suffice to return the frame to the coordinate lines, and two sometimes fail.** Only the signs are free in this count. The [four-fold count](FrameRadius.md) allows no free signs.

## How to fold

Use the [integer Leech lattice](../SixthAxis.md) with shortest squared length 32. In each block of four places subtract half the block sum from every entry, then reverse all four signs on one designated block. The six blocks are a *sextet*. Any two unite to a legal eight-set, called an octad. Any four places determine their sextet. The five octads containing those four provide the other blocks.

Two folds on the same partition, with different designated blocks, negate the octad they form. The octads generate the binary code. Thus even the signs we use are available operations. We can prescribe the signs on **any four places**. Otherwise a nonzero dual word would be supported there, contrary to self-duality and minimum weight eight. All folds are [lattice isometries](../ThreeRightAngles.md#why-the-moves-are-available).

## Why one vector suffices

Take the image of $8e_1$ and ignore the other 23 vectors. The vectors $8e_i$ have a common label $m$ modulo twice the lattice, since $4(e_i-e_j)$ is in the lattice. They and their negatives are the only vectors of squared length 64 in that class. In $8e_1+2v$, odd $v$ gives 24 entries of magnitude at least two. For even $v$ the entries equal to four modulo eight form a codeword, so a nonempty support contributes at least $8\cdot16$. Otherwise the entries are multiples of eight.

Consequently bringing one vector back to any coordinate axis brings the entire frame back. A remaining signed permutation is a [legal relabeling](../Slots24/RayStabilizer.md#an-odd-number-of-choices).

## The whole list

Ignore zeros and signs, and use exponents for repetitions. Odd vectors start with 24 ones in the norm count. Replacing a one by a three adds eight and replacing it by a five adds 24. We must add 40. For an even vector the positions equal to two modulo four form a codeword. Its possible sizes here are 0, 8, 12, and 16. The norm gives exactly the following possibilities.

| Magnitudes before | Magnitudes after a suitable fold |
|---|---|
| $8$ | already home |
| $4^4$ | $8$ |
| $6,2^7$ | $4^4$ |
| $4^2,2^8$ | $4^4$ |
| $4,2^{12}$ | $4^2,2^8$ |
| $2^{16}$ | $4^4$ or $4^2,2^8$ |
| $3^5,1^{19}$ or $5,3^2,1^{21}$ | $6,2^7$ |

Each chosen block determines the fold on all 24 entries. The final block negation never affects magnitudes.

* **Four fours.** Arrange $(-4,4,4,4)$. Subtracting four gives $(-8,0,0,0)$.
* **A six.** Arrange $(6,2,2,2)$ in one block. The other four twos form another block because the support is an octad. The first sum is 12. An even lattice row has sum divisible by eight, so the second block has an odd number of minus signs. The first block gives three fours and the other gives one.
* **Two fours.** Choose the positions of both fours and any three of the eight twos. Their unique octad meets the octad of twos in four places by even intersection and the five-set property. This shared tetrad determines the partition. It puts both fours in a single other block. Give the first half of the twos odd minus parity. The second has the same parity by the total sum. Each half gives one four. The two existing fours stay two fours.
* **Twelve twos.** Choose four zero positions as one block. Every block meets the support of the twos evenly, since its union with the empty block is an octad. Two full blocks are impossible, since deleting their octad from a weight-twelve word would give a weight-four word. The remaining sizes are $4,2,2,2,2$. Make the full block give one four. Each other occupied block gives two twos, and the one containing the extra four also gives a four. This follows from the block norms 8 and 24 and even parity.
* **Sixteen twos.** Split the empty octad into two blocks. There are four full blocks. An even number have odd minus parity, by the total sum. If none do, make one odd by a code sign change. All four parities then change together because a codeword meets each two-block union evenly. Each odd block gives one four and each even block gives four twos.
* **Odd rows.** Put $(-3,3,3,3)$ or $(5,-3,-3,-1)$ in one block. Either gives an entry of magnitude six. All entries now have the same even parity by lattice membership. The norm forces seven twos.

For sharpness, $8e_1$ stays divisible by four after one fold and by two after a second, even with legal sign changes. An odd vector with five entries $-3$ and nineteen entries $1$ lies in the lattice and has squared length 64. The reduction just proved carries it to a coordinate vector, so it occurs in an actual frame. Its frame cannot come home in two folds, by reversing the path.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
