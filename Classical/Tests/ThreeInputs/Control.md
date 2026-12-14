# Why excluding the boundary is not itself an existence proof

The control below has the two traces, the strict skew gap of GrassmannSigns.md and **no** nontrivial complex automorphisms. It does not have the fourth trace. It modifies [the cyclic construction](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/CyclicPair.md) by using three scales spaced farther apart. The same formulas work one dimension lower and there they have exactly seven nonidentity signs.

Take cyclic length $n=196883$ or $196882$. On the usual orthonormal coordinates put a symmetric cubic of value 1 on every translate of
$$
 \{0,b,3b\},\quad b=1,8,64
$$
except the value on $\{0,8,24\}$ is $-1$. All remaining entries are zero. The neighbor shifts are $\pm b,\pm2b,\pm3b$ for these three scales. Each neighboring pair occurs in a unique triple. Each slice is a signed swap on nine disjoint pairs, giving trace zero and Gram 18 times the identity. Scale by $\sqrt{13858/54}$ for the desired second trace. Before scaling $F_i^4$ has trace 18 and $e_i*e_i=0$, so the scaled fourth moment $18(13858/54)^2$ is different from $2050/9$.

Work before scaling. On off-diagonal matrices the absolute column sums of $K$ are at most the number of common neighbors of two distinct vertices, at most four by counting differences of the 18 shifts. In particular the skew norm is at most $4<18/3$, as required. On diagonal matrices $K$ is the adjacency matrix, with simple eigenvalue 18 by connectedness. Hence the scalar eigenvalue of $K$ is simple on all matrices.

The first Fourier plane in the diagonal space has eigenvalue greater than four and strictly greater than all other nonconstant frequencies. In fact the deficiency at frequency one is at most $40(1^2+2^2+3^2)(1+8^2+64^2)/n^2$, below $16/384^2$. For $2\le m\le n/384$ each cosine weakly decreases and the first strictly decreases. For $n/384\le m\le n/2$ the first cosine alone contributes deficiency at least $16m^2/n^2$. Thus the spectral plane is intrinsic. Its diagonal matrices have coordinate common eigenlines, and the plane projector distinguishes nearest neighbors by the largest off-diagonal entry. Any orthogonal automorphism is a signed permutation with dihedral permutation part. Reflections reverse the short pattern and are excluded.

The signs on a rotation must obey $s_i+s_{i+1}+s_{i+3}=0$ over the two-element field. All its nonzero sequences have period seven, with four ones per period. Since 8 and 64 are powers of two, the same recurrence holds at those scales by Frobenius, so the negative marker forces the rotation to be the identity. Thus the group is trivial when $n=196883\equiv1\bmod7$. When $n=196882$ it has exactly seven nonidentity elements, all signs of negative dimension $4n/7$.

Run python3 -B check.py in this directory. It also tests the matching argument in GrassmannSigns.md for every partition fitting in an eight by eight rectangle. This verifies arithmetic and finite cases, not the symbolic proof.
