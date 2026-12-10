# Why does the Monster exist?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Continue to the four reflections, the forced product and the group count (additional notebook, FourReflections.md).

**The same rule for joining three blocks gives the Golay code, the Leech lattice and Moonshine, the algebra whose symmetries form the Monster.** At each step we make a distinction between the parts we keep and the parts we add. The surprise is that a symmetry can exchange some of the old parts with new ones. We can see why by following a single bit.

[Hiroki Shimakura](https://arxiv.org/pdf/1009.4752) gives all three versions together. The question to keep in mind is why the last step produces so many more symmetries than we could get from the lattice alone.

## A problem you could ask before knowing any of the groups

Suppose we can afford to send twice as many bits as there are in the original message. We want to correct any three errors and detect a fourth. How short can the transmission be?

Two valid transmissions must differ in at least eight places. If the distance were six or less, three errors could already be ambiguous. At distance seven, four errors could look like three errors in a different message. A counting argument (additional notebook, ThreeBlocksProof.md) gives a surprisingly sharp answer. We need at least 24 places for a nonempty message. At that length, even if we erase the last bit, every possible received string of the remaining 23 bits lies within three changes of **exactly one** valid shortened transmission.

How might we construct such a code? Begin with the simplest way to get a distance of eight. Repeat a bit eight times. Take three such blocks. This sends just three bits in 24 places. We need to fit twelve bits into the same space without reducing the distance.

There is a solution with considerable extra structure. Each allowed word specifies a parity check. Another word passes the check if the two have a one in an even number of common positions. The allowed words are exactly those passing every check. This property is called self-duality. Also, the number of ones in each word is divisible by four. The result is the extended binary Golay code. Try encoding a message (additional notebook, ThreeBlocksProof.md).

We can now ask a related question twice more. Each time we have a small, sparse starting object. We want to add enough to make it complete, without introducing anything shorter than what we started with.

| Starting block | What must stay absent | Three blocks give |
|---|---|---|
| A repeated bit in eight places | Words with four ones | Golay code |
| A scaled eight-dimensional lattice | Vectors of squared length two | Leech lattice |
| The even part of its wave algebra | States at energy one | Moonshine |

In the last row, “even” means unchanged by reversing all eight directions. The starting point for the last row is a lattice vertex operator algebra. Its states include lattice momenta and oscillations in each coordinate. Energy one matters because states there generate continuous symmetries. In this example eliminating them leaves a finite group.

## Two instructions for three blocks

There are two elementary ways to constrain three bits. We can insist that all three be **equal**, or that their sum be **even**. Use both. The possible additions to each block come in families, and each family has a label consisting of two strings of bits. Repeat the first string across all three blocks. Require even parity, column by column, in the second string.

Why should that help? Define the cost of a family to be the size of its smallest member. The all-zero label costs zero. For any other label, count the positions in which both strings have a one. An odd count costs one unit and an even count costs two. The technical proof explains why these are the actual sizes in all three constructions.

For example, in the code one unit means two ones. A family consists of an eight-bit word and its complement. A family of cost one contains a word with two ones and a word with six. In a family of cost two, both words have four ones. If the repeated string is zero, every occupied block costs two, and parity forces at least two occupied blocks. If it is nonzero, all three blocks are occupied, and the total cost is even because the second strings add to zero modulo two. Either way, the total is at least four. For the code that means at least eight ones, exactly the distance we wanted.

In each of the three settings these same instructions also give exactly enough additions for completeness. With just two blocks we would have to allow either a single addition costing two or a pair costing one each. Here is the calculation (additional notebook, ThreeBlocksProof.md).

<!-- THREE COUNTS -->

These counts come from the labels and the small blocks. Three is the smallest possible number of blocks in this construction. Once we ask for completeness and exclude cost two, even the two instructions follow up to relabelling by a short argument of Shimakura (additional notebook, ThreeBlocksProof.md). The last count is particularly striking. It gives 196,884 before we use any facts about representations of the Monster. One of those dimensions is the distinguished energy direction, leaving 196,883.

## Why a new symmetry appears

To pass from the code to a lattice we allow integer coordinates with the prescribed parities. This introduces unwanted short vectors. To pass from the lattice to an algebra we allow waves. This introduces unwanted states of energy one, one for each direction. Both times we can repair the problem by adding one more position to each label string and applying the same two instructions.

In the lattice step the strings grow from three bits to four. In the algebra step they grow from four to five. In each case the last bit of the repeated string distinguishes the part we retained from the part we added. Yet the two instructions apply equally to **every** position. Exchanging the new position with an old one can therefore send a retained state to an added state.

<!-- THREE SWAP -->

There is a serious mathematical question here. Does a rearrangement of the labels actually preserve the products of the states?

Two facts make the answer yes. First, in the eight-dimensional building block, the exchange is realized by an actual symmetry. Second, once the actions of the blocks are fixed, the allowed products are unique up to changes of scale. We can choose those scales consistently. The exchange therefore acts on the entire algebra and preserves multiplication. The proof and its inputs (additional notebook, ThreeBlocksProof.md) explain both steps.

How much does this one exchange move? Count all the families with a one in the first position of the repeated string and a zero in the last. Already at energy two the exchange takes **49,152 independent states** from the retained part into the added part. No symmetry preserving the original division could do this.

In fact, the symmetries preserving that division, together with the exchange illustrated above, generate the whole Monster. That last conclusion uses substantial group theory (additional notebook, ThreeBlocksProof.md). We have an explanation for where the extra transformations come from. Proving exactly which group they generate takes more work.

## What I find convincing, and what remains

The attractive feature of this explanation is that we can do the first two constructions without mentioning the Monster. At the third step we can predict where to look for an extra symmetry. Exchange a newly introduced binary choice with an older one, and prove that the exchange respects multiplication.

Moving from an error-correcting code to the other examples uses self-duality and divisibility by four, extra properties of this particular construction. We passed from error correction to lattices and then to wave algebras because each admits a related notion of completion. That last passage needs considerable theory. The argument does not explain why these are the only objects one should study, or why every smallest algebra with finite symmetry would have to be Moonshine.

There is also a useful check on how much we have explained. In 32 dimensions, starting with the Barnes–Wall lattice, one can again remove the continuous symmetries and move the original division. Yet the resulting group has a large proper normal subgroup (additional notebook, ExplanationReview.md). In that example all the sign changes obtained by moving the division commute. In Moonshine some of them do not. The special geometry of the Leech lattice matters to the simplicity argument.
 
Independent check of the construction (additional notebook, ThreeBlocksReview.md). The eight-dimensional example (additional notebook, SmallerExample.md) lets us check an extra symmetry by hand. The skeptical assessment (additional notebook, ExplanationReview.md) considers what these explanations actually predict. A [physics argument](WhyTwentyFour.md) predicts 24 independently, from a single supersymmetry equation. The check of the connection between the two arguments (additional notebook, SpinLinkReview.md) explains what is shared.

This is a private exposition of classical constructions and their connections. No claim of novelty is intended.
