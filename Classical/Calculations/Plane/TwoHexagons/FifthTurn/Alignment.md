# Two ways to align the beads with the tetrahedra

[Bead proof](README.md) · [All 64 cases](Alignment.py) · [Output](Alignment.txt) · [A second frame from one edge](Edge.md) · [What if the exchange changes?](Counterexample.md)

**Proposed result in the existing model.** Fix the direction of the turn on the five pairs. Of the 64 possible ways to act on the individual beads, **16 give a decisive test of the fold in every compatible alignment**. They are exactly the turns whose fifth power is S.

The extra assumption is that the proposed bead movement must suffice **separately** in each alignment with the target experiment. The target exchange, its calibration, and the reference fold stay fixed. Pooling the data across alignments gives a weaker requirement. Changing coordinates on the entire experiment, including the exchange and the fold, would simply repeat the first test.

## What is being aligned?

Use the [named model](../Spokes/Words.md) with $R$ the earlier 31-letter turn, $D$ the earlier 84-letter exchange G, and $\Phi$ the reference fold F. Capital letters **inside strings** mean individual switches. Write $\sigma$ for the original letter S, and $a=R^6$. The actions of $R$ and $a$ on the signed coordinates agree modulo overall sign. Their fifth powers are $\sigma$ and 1.

On the path let $W$ be the 16-swap movement of the inner pairs. It fixes the ends. The end swap equals $\sigma$ by [the ring calculation](../OneComparison.md#what-the-calculation-proves). We allow identifications by group elements $h$ preserving the switch group $Q$ and its central involution $z$, with

$$
W^h=a,\qquad \sigma^h=\sigma,\qquad x^h=h^{-1}xh.
$$

We align the plain inside rotation and the omitted line in advance. This distinguishes the end pair. It leaves the choice of movement on the individual beads open. The plain rotation itself is among the candidates.

## The 64 choices

Let $B$ denote the product of the five disjoint transpositions G, F, T, J, and L. The letter S exchanges the two ends. Any movement inducing the prescribed cycle on the five pairs is $W$ followed by some subset of these six disjoint swaps. Write $u$ for the parity of the number of inner swaps and $v$ for the end bit. Then

$$
g^5=B^u\sigma^v.
$$

Indeed each inner pair visits all five places. Every pair has its order reversed the same number of times. The ends take five identical steps.

**Why this also exhausts the bead lifts in the model.** Assume the [projection kernel](../Spokes/Freedom.md#what-follows-for-the-actual-switch-labels) is $Q$, the extraspecial group of switches. The eleven-letter path acts as the symmetric group on twelve letters. The path relations give a quotient, and adjacent products of order three exclude the proper quotients by the normal subgroup theorem for symmetric groups. All six disjoint swaps are in $Q$. Their binary labels are independent by the [replay](Alignment.txt).

If $z$ lay in the bead group it would centralize all six swaps. In the symmetric group their common centralizer consists of their products, since commuting with a transposition preserves its two-element support. Label independence excludes $z$ from those products. Now an element of $Q$ in the bead group commutes with each swap up to $z$. Its commutators are in the bead group, so they are trivial. The intersection is exactly the 64 products. Thus any bead lift of the same projected turn differs from $W$ by one of these products.

## When is a test decisive?

The [single-fold experiment](../Selection/Proof.md#the-comparisons) uses the square of a candidate fold and its conjugation of two calibrated movements. Here those movements are $g^h$ and $D$. Success means that every orthogonal candidate with the prescribed old action that passes all three comparisons agrees with $\Phi$ on the new space up to the allowed sign and change of basis.

Use the two commuting involutions $M,N$ of the [named calculation](../Spokes/Words.md#read-the-drawing), with $N=\Phi M\Phi^{-1}$ and $\Phi^2=1$. A zero reading means the movement commutes with that involution, and a one means conjugation multiplies it by $z$. On the new space $z$ acts by $-I$. The projected turn and exchange fix the two labels. Thus the readings add modulo two under composition. A movement and its fifth power have the same readings.

* **00 fails here.** The fixed exchange $D$ has readings 00 too. Reverse the sign only on the joint $(+,+)$ space of $M,N$. This reflection commutes with both probes and with $\Phi$, which interchanges the two involutions. Multiply the fold by this reflection on the new space, keeping its old action. All tests pass. Every joint sign space is nonzero because switches carry them into one another. The new sign pattern is neither a scalar nor a signed copy of $MN$, so this is a genuine ambiguity.
* **01 succeeds.** The [one-label proof](../Selection/Proof.md#why-one-switch-label-suffices) uses only the two readings of the fifth power. They are 01, and the fold gives a second switch with readings 10. The calculation with the box signs then spans all 24 label dimensions and the square test removes the remaining ambiguity.

This proof needs both the successful coordinate signs of $D$ and the calibration assumptions. We need not decide the status of every other pair of readings.

## Why two alignments are enough

The two elements $h_1,h_2$ in [Alignment.py](Alignment.py) meet the same alignment conditions. The script checks all the following readings by products in the existing group model.

| Element in target coordinates | First alignment | Second alignment |
|---|:---:|:---:|
| $W^h$ | 00 | 00 |
| Each of the five inner swaps after transport | 01 | 00 |
| End swap after transport | 01 | 01 |

The second bits for $g$ are therefore $u+v$ and $v$, respectively. Each row below covers 16 turns.

| Inner parity | End swap | First | Second | Fifth power |
|---|---|---|---|---|
| Even | No | Fails | Fails | $1$ |
| Odd | No | Passes | Fails | $B$ |
| Even | Yes | Passes | Passes | $\sigma$ |
| Odd | Yes | Fails | Passes | $B\sigma$ |

In particular **neither alignment suffices alone**. Both together force $v=1$ and $u=0$. Conversely $g^5=\sigma$ then holds as an exact group equality. Every compatible alignment fixes $\sigma$, so the fifth-power readings are 01 in every one of them. This proves the assertion for all such alignments without enumerating them.

The two alignments are explicit witnesses found by searching in the known model. We do not have a derivation of the requirement to pass independently in every alignment from the original plane axioms.

## Another check using a point of the plane

One can also abandon the bead restriction. In the same model take any lift $r$ of the target turn with a decisive test against the same $D$. Suppose the original point switch A returns to itself under conjugation by five turns. Then $r^5=\sigma$ exactly. The same statement holds with B, u, w, or e in place of A.

To check this, $r^5$ is in $Q$ and its label is fixed by the turn. The sum of the first five powers starting at the identity projects onto the fixed subspace of the binary label space, since five is odd. Apply the sum to a basis. The [calculation](Alignment.py) finds eight dimensions, so 256 labels and 512 switches including signs. For each of these five original points only $1$ and $\sigma$ commute with it. The reflection rules out $1$. This small check still assumes the return of a point, a condition that the signed coordinate permutation alone does not supply.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
