# Why a mismatch gives every translation

[One shared marking or all 64](README.md) · [The named words](Words.md) · [Finite checks](Orbit.py) · [Transcript](Orbit.txt)

**Dichotomy.** For the normalized pentagon and exchange below, either they have a unique common marking or their unsigned group contains all 64 translations of the markings. In the second case the successful signs give the entire group of signed coordinate operations specified below. A further statement about their lifts uses the switch model.

## The rules

Use four letters $0,1,w,w^2$, with $w^2=w+1$ and $1+1=0$. A marking is one vertex in each of six boxes, with letters in the following set.

$$
\mathcal H=\{(x,y,z,x+y+z,x+wy+w^2z,x+w^2y+wz)\}.
$$

Choose $x,y,z$ freely. Any three entries determine all six. The turn and the unshifted exchange act on markings by

$$
\begin{aligned}
P(u)&=(w^2u_6,u_4,w^2u_2,wu_1,u_5,wu_3),\\
\delta(u)&=(\bar u_1,\bar u_2,\bar u_3,\bar u_4,\bar u_6,\bar u_5),
\qquad \bar x=x^2.
\end{aligned}
$$

The unsigned exchange is $g(u)=\delta(u)+t$. Take $t\in\mathcal H$ with its first four entries binary. Equivalently $\delta(t)=t$. Thus $g^2=1$. These are the [normalized minimum pairs](../Selection/Minimum.md). A sign has no effect on a vertex name.

The signed exchange is $d=R_E g$, where $R_E$ negates the output positions in $E$. Start with the edge $\{0,r\}$ in each of the first four boxes, $r=w$ or $w^2$, then optionally complement an even number of those four edges. This is exactly the [successful sign condition](../Selection/Proof.md#cuts-and-signs). We allow products with any signs in $C_0$, the legal sets meeting each box evenly. This is the sign group under discussion. It has order $2^{11}$ and includes overall negation.

## The short replacement

Use rightmost factor first. Put $h=P d P^{-1}$ and $k=t_2+t_4$. The fixed vertices at box $i$ for $1\le i\le4$ solve $x^2+x=t_i$. The turn transports letters unchanged on $4\to2$. As in the [local test](../Selection/Minimum.md#why-there-are-two-arrangements), the four $P$-fixed markings are the multiples of $(1,w,1,w,1,w)$. The four give distinct shifts $t=(1+\delta)u$, precisely those with $k=0$. This proves uniqueness when a common marking exists.

Forget signs. The product $hd$ cycles boxes 1, 5, and 6. On box 2 it translates by $k$. On boxes 3 and 4 it is the product of two transpositions with different directions. Indeed the moved pair of $g$ has difference 1, and the transported pair has difference $w^2$ or $w$, respectively. Two nonparallel edges of a tetrahedron meet once. Cubing kills both three-cycles inside these boxes.

Consequently $(hd)^3$ fixes every box. A [boxwise permutation preserving the markings](../Selection/Pins.md#why-the-two-moves-are-forced) is a translation followed by one common scalar. Its action at box 2 makes this scalar 1. The entries in boxes 2, 3, and 4 determine its translation as

$$
k\alpha,\qquad \alpha=(1,1,0,0,w^2,w).
$$

Thus $hdh=dhd$ on vertices exactly for $k=0$. The five-spoke replacement $d'=hdhd^{-1}h^{-1}$ has unsigned action $(hd)^3d$, with shift $t+k\alpha$. Its entries at 2 and 4 agree.

**Signs.** The cut of a sign set in one box is the sum of its vertex letters. A pair and its complement give the same cut. On cuts, $d$ acts by $\delta$ followed by adding $e=(r,r,r,r,0,0)$. Indeed an even set is insensitive to translation in the sum of letters, and sign multiplication adds cuts. To check the replacement, write $d'=UdU^{-1}$ with $U=hdP$. On cuts $U$ acts by $x\mapsto Lx+Be$ where

$$
L=P\delta P^{-1}\delta P,\qquad B=P+P\delta P^{-1}.
$$

Substitution shows $L$ cycles the first four boxes in order $(1\,4\,2\,3)$ and exchanges 5 and 6 with outgoing multipliers $w^2,w$. It commutes with $\delta$ and fixes $e$. The two values of $Be$ are $(0,1,0,1,w,w^2)$ and $(0,1,1,0,1,1)$, both fixed by $\delta$. Thus the new cut is again $e$. On 5 and 6 the signs are constant and agree because $Ud^2U^{-1}$ has no signs there. Up to overall negation this is a successful sign list.

## From one translation to all 64

Now assume $k=1$. Work first on unsigned vertices. We have a translation supported on four boxes. The turn and exchange generate every box permutation since their conjugates include all swaps of a corner with the center.

Here is a short way to span the translations. Move one of the two blank entries of $\alpha$ to box 5 by conjugation. The translation still has exactly two blanks. Its five rotations have a common blank at 5, while the other blank travels around the rim. Their binary span lies in the four-dimensional space of markings zero at 5. Every nonzero marking there has just one further blank. Indeed each choice of the second blank gives three nonzero markings, accounting for all fifteen.

The nonzero elements of the span therefore come in fives. Among $1,3,7,15$ only **15** is divisible by five. The span fills that space. Exchanging 5 and 6 supplies a second distinct plane over the four-letter field. The two planes span $\mathcal H$.

This argument adapts the [earlier count for cuts](../Selection/Proof.md) to actual vertex motions. The fold is unnecessary here.

## Count the group

The linear parts give at most $3\cdot720$ choices by the common-scalar rule. All three scalars occur. Take linear lifts of the disjoint box cycles $(1\,2\,3)$ and $(4\,5\,6)$. The first has three distinct multipliers on 4, 5, and 6, as is seen by cycling the first three entries of the marking formula. Another choice merely scales the three together. The second cycles these three boxes and is linear over the four-letter field since an even word in exchanges squares the letters an even number of times. Thus the two lifts cannot commute. Their commutator is a nontrivial common scalar. This proves the count and also explains the $15\cdot3=45$ conjugate translations with two blanks.

Restore signs. The square $d^2$ changes precisely the two moved vertices in each stationary box because they have opposite signs. Its cut is $(1,1,1,1,0,0)$. The same blank count gives all cuts by conjugation and addition. To get a pure change of two whole boxes, conjugate $d^2$ by any lift of translation by $(w,w,0,0,1,w^2)$ and multiply by $d^2$. The two moving edges in boxes 1 and 2 have been complemented, and the others stayed in place. The lift's signs cancel in conjugating a diagonal sign. Permute those two boxes anywhere. This gives the kernel of the cut map, all $2^5$ even unions of boxes.

Thus every permitted sign set occurs. The order on signed coordinates is

$$
2^{11}\cdot64\cdot3\cdot720=283{,}115{,}520.
$$

Modulo the overall sign the order is $141{,}557{,}760$. Without the sign condition the unsigned conclusion persists, but the signed count can fail. Take $E$ empty.

## What follows for the actual switch labels

This last step assumes the [switch model](../FullSwitches/HalfTurn.md). The labels form the nonsingular binary space $V=L/2L$, with pairing $b(u,v)=u\cdot v/8\bmod 2$ in the [integer lattice convention](../SixthAxis.md#the-shortest-rows). Switches multiply by adding labels up to central sign $z$, and their commutator is $z^{b(u,v)}$. **Additional model hypothesis.** Use the [existing $G_{x0}$ realization](https://mmgroup.readthedocs.io/en/latest/c_interface.html), in which the kernel of projection to Leech operations modulo overall sign consists of these switches and their central multiples. The earlier geometry alone does not establish this kernel. Write $m=[8e_1]$ and let $M$ be its switch.

Suppose the turn lift has fifth power labeled by $[2\mathbf1_O]$ where $O$ consists of the five rim origins and the other three vertices of the center. Consider the span $Y$ of this label's orbit under the two lifts. Clearly $Y\subseteq m^\perp$ since the rows are even. The coordinate result supplies every choice of marking and every choice of the box in which to take the opposite face. It also supplies all signs in $C_0$.

**Claim.** $Y=m^\perp$. Take an even row $u=2a+4v$ in $Y^\perp$, where $a$ belongs to the [binary code](../SixthAxis.md) $C$. Compare a one-face octad with the same octad after reversing signs in two whole boxes away from the face. Subtracting the two pairings shows that the entries of $a$ at the two selected vertices agree. Every pair in distinct boxes is available, so $a$ is constant. Subtracting twice an odd lattice row if necessary leaves $u=4v'$.

Now $v'\bmod 2$ is orthogonal to all 384 one-face octads. They span $C$. Changing the face box gives every union of two boxes by subtraction. Changing the marking with the face box fixed gives all cuts. Add one odd octad to get the whole code. By self-duality $v'\bmod 2\in C$, so $[4v']$ is zero or $m$. Indeed four times any codeword lies in $2L$, and the $8e_i$ all have the same class.

An odd row in $Y^\perp$ is impossible. Subtract its image under a sign change on two whole boxes. The difference is even, so its class is zero or $m$. Dividing by two says that the original row restricted to those boxes, possibly adjusted by $4e_1$, lies in $L$. Its mixed parity forbids this. Hence $Y^\perp=\langle m\rangle$ as claimed.

The lifts therefore generate switches with all 23 even label dimensions. Their commutators give $z$ since the pairing on $m^\perp$ is nonzero. In the [named example](Words.md), both lifts commute with $M$ exactly. This excludes all odd switches and gives the full inverse image of our coordinate group **within the centralizer of $M$**. Its order is

$$
2^{24}\cdot141{,}557{,}760=2{,}374{,}945{,}115{,}996{,}160.
$$

In particular the exchange $G$ in that example belongs to $\langle R,H\rangle$. It has an allowed projection and commutes with $M$. Adding the fold $F$ to $\langle R,H\rangle$ supplies the last label because it takes the fifth-power label to one pairing nontrivially with $m$. The group obtained this way still fixes the central involution $z$.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
