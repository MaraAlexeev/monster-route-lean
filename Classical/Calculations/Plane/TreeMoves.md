# Two trees give a shorter calculation

*AI-generated proof proposal · 15 December 2026. [Elementary certificate](TriangleCertificate.md) · [Source of the relation](TriangleDimension.md)*

Two of the small cycles share the edge from 4 to c. Their union contains two copies of the same tree. We first prove equality of their highest-root reflections. This gives a reusable move. The proof has four rows for the trees and sixteen for the ring. Each row can involve many individual switches.

Start with the ordinary Coxeter switches. Draw the twelve-cycle in order
`0 1 2 3 4 5 6 7 8 9 a b`. Add just the switch `c` meeting `0 4 8`.
In the plane this is the line on one of the two alternating triples.
There are no other edges on this diagram. The three hexagons will be read as
`A=01234c`, `B=0ba98c`, `C=45678c`.
Write each listed hexagon as $(r_0,\ldots,r_5)$. Assume on each the single relation

$$
  (r_0r_5r_2r_1r_4r_3)^4=1 .
$$

**Claim.** The big ring deflates. Thus one test on each of the 234
noncollinear point triples suffices, in any orientation.

**Integer rule.** Write a number at each node. To play a letter, replace its
number by the sum at its neighbors minus its old number. Read left to right.
A row `K w` means undo the letters of `w` in reverse, play the move `K`,
then play `w` forward. A dash means no letters.

For a hexagon move such as `A-24`, number the six slots from 0 through 5 and carry slots 1 and 3
to slots 2 and 4 using adjacent swaps. Write that walk as a word g in
$r_0,\ldots,r_4$, with $r_j$ swapping slots j and j+1. Move slot 3 first when its target
is at least 3, and slot 1 first otherwise. Undo g,
play the relator, then replay g. For `+` use the inverse relator.
Every such move represents the identity. The check uses the literal word.

**Two trees.** Use the node order `0123456789abc`, a dot for zero. Let

    u = 1...221.1...2        v = 1.122...1...2

These are the highest roots of the two $D_6$ trees forked at c on 0 and 8,
with long arms 456 and 432. Starting at 1 on c and 0 elsewhere,
play `840c5645` for u or `840c3423` for v. The following four rows take v to u.

    C-24 342574653423645
    A+24 8574653423645
    C+13 0134653423645
    A-35 53645

Therefore their reflections agree in the quotient. Indeed the integer rule
is the [[faithful geometric representation](https://people.math.osu.edu/davis.12/second_edition.pdf#page=455)](https://people.math.osu.edu/davis.12/second_edition.pdf#page=455) of the original Coxeter group.
Conjugation carries a root reflection to the reflection in the moved root,
and every row used here becomes trivial in the quotient. No faithfulness
of the quotient is required.

Call this ordered pair (u,v) F1. Flip the two hexagons A and C end for end,
by the permutation (4 c)(0 3)(1 2)(5 8)(6 7) on their union, and take the
flipped pair in reversed order to get D1. This is a symmetry of this
two-hexagon calculation alone. Subtracting or adding four modulo twelve,
leaving c alone, gives F0,D0 or F2,D2 respectively. All these pairs
still give equal reflections. The orientation of a hexagon causes no
issue. In the affine symmetric group the relator translates by
(1,−2,1,−2,1,1), up to sign. Its normal closure contains translations by all
permutations of this vector and their negatives. This includes all rotated
and reflected versions since
dihedral relabellings act on translations by signed coordinate permutations.

**Tree move.** For `F0+` write (p,q) for F0, and similarly for each pair.
For `−` exchange p and q first. Subtract p and add q. The check is
$(x,p)=1$ and $(x,q)=-5$ just before the substitution, using the
form with diagonal 2, −1 on edges, zero elsewhere.
Since $(p,q)=-4$, this plays first the reflection in p, then that in q.
Their product is trivial in the quotient.

**Finish.** Start at `1111......11.` and apply the following rows.

    A-45 -
    F0- 31b21a0c210c84ac
    D0- 42831a0c210c84ac
    F0+ 91b31a0c210c84ac
    B+25 43210c84ac
    B-45 76813068b78210c84ac
    D2+ 40a560cb08c813068b78210c84ac
    F2+ 97b5ab60cb08c813068b78210c84ac
    D2- 4065ab60cb08c813068b78210c84ac
    F2- 7596ab60cb08c813068b78210c84ac
    F0- 31ba98c0985c768b78210c84ac
    D0- 428a3298c0985c768b78210c84ac
    F0+ 91ba3298c0985c768b78210c84ac
    D0+ 84a93298c0985c768b78210c84ac
    B-15 12c768b78210c84ac
    C-01 -

The result is `....111111...`. These are the roots for the end swaps along
the two complementary six-node paths. Their equality recovers one switch
from the other eleven. The two paths share the same two end letters in
the twelve-letter model, so solving for the recovered switch gives exactly
the closing transposition of that model.

Run `python3 -B tree_words.py` with assertions enabled. It checks the literal
relator and every signed substitution by integer arithmetic. It also reads the rows of this file and compares all thirteen rows of each final reflection matrix. For a second check, run
`python3 -B literal.py` from this directory. It reads the two tables in this file,
verifies the rotated and reflected relators, and plays the complete reflection words.
This proof does not use an identification of a finite group or a bound on its order.
