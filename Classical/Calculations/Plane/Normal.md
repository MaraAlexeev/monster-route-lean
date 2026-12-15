# One central sign normally generates the whole group

*AI-generated calculation, 15 December 2026. Right actions, with $q^g=g^{-1}qg$.*

Let $H=\langle U,X\rangle$ be the [ternary matrix group](FromFlag.md). We use [the recovery of the Pauli subgroup](PointWord.md), [the sign lift](SignLift.md) for the first flag row $e=B_1$, and the orders $U^{13}=X^3=1$. Put
$$
 z=-1\in Q,\quad T=\widehat{T_e},\quad Y=X^{-1}TX,\quad w=(\Omega,0)\in Q/\langle z\rangle .
$$
Here $z$ negates only the spin tensor block. **Its normal closure $D$ in $H$ is all of $H$.** [The small checker](normal.py) uses two lists of twelve binary vectors and the signed action on 24 Pauli generators.

### From the sign to every Pauli operator

Triality gives $z^X=\widehat{T_\Omega}$. Indeed conjugation moves the two negative families $M,N$ to $N,W$. Translation by $\Omega$ fixes $M$ and negates $N$, and its conjugation sign on a short label $(a,b)$ is $(-1)^{b(\Omega)}$, negative exactly on $W$. Both operators fix the symmetric block.

Both $U$ and $Y$ normalize $Q$. Consequently the image of $D\cap Q$ in $Q/\langle z\rangle$ contains the two lists
$$
 wU^j,\qquad wUYU^j,\qquad 0\le j<12,
$$
where the letters now act by conjugation on binary labels. Binary elimination gives rank 24. Since $z\in D$ as well, $Q\le D$. In particular $Y\in D$ by normality.

### Recovering both generators

For $A=(UY)^{12}$, the checker applies the signed transformations $U,Y$ successively to each of the twelve translations and twelve phases. All 24 return with positive sign. Thus $A$ centralizes $Q$ and fixes every signed short representative. Its orthogonal factor fixes each short line, in particular every line spanned by $u_i\pm u_j$. It therefore fixes every coordinate plane and by intersection every coordinate axis. The pair lines force all diagonal signs equal. Hence its symmetric square is the identity. Its spin factor commutes with every translation and phase, so is diagonal by the phases and scalar by the translations. The tensor action is therefore $\pm I$. One direct application of the word to $M_{0,1}$ gives $+1$, proving
$$
 (UY)^{12}=1 .
$$
Even the bound $A^2=1$ suffices. In $H/D$ the image of $U$ has order dividing both 12 and 13. The [local identity](Signs.md) $(p_2 X)^2=1$ and $p_2\in Q$ give order dividing both 2 and 3 for the image of $X$. This proves the claim.

Since $z=[p_1,s_1]$, $H$ is perfect. Every normal subgroup meeting $Q$ nontrivially contains $z$ by the nondegenerate commutator pairing, and hence equals $H$. This is a normal-generation result. Simplicity additionally requires ruling out nontrivial normal subgroups disjoint from $Q$.

Run `python3 -B normal.py` beside `frames.py` and `fromflag.py`. The calculation uses no frame count or simplicity theorem for a permutation group.
