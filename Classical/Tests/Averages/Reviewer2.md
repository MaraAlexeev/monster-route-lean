# Reviewer 2 · A valid obstruction for fixed totals

**Pass on the central claim.** Under the positive primary trace laws of [SharpSign](../../Notes/SharpSign.md), the [global totals](../Cubic/Controls.md) are impossible, including for arbitrary choices of the transverse sums of squares. [The argument](SkewTrace.md) works at a stationary point. It leaves open other totals on this spectrum, and the general attainment question.

## Checks on the contraction

Take a diagonal mask $Y$ and $D=pI+qX$. The radial slice $F_0=X/\sqrt n$ commutes with $Y$, so a negative radial weight for $23/30-r_i$ is harmless. Keep this slice in **every** complete contraction. In particular the radial contributions to $U_{jk},H_{jk}$ are $d_j r_j^2\delta_{jk}/n$ and $a$ times that quantity.

In the half commutator pairing with $K$, the two placements of equal sign give the same trace. For a mask pair $u,v$, the surviving difference is
$$
 \operatorname{tr}(D F_u F_{u*v} F_v)-
 \operatorname{tr}(D F_u F_v F_u F_v).
$$
For the $X$ insertion in the first term the fourth trace gives $(496/3)(b+c)U-116H+(40/3)be$ after summing the pair, with $b=r_j,c=r_k,e=d_j\delta_{jk}$. Both adjacent metric pairings vanish. In the second term the three cyclic tree families give
$$
 \tfrac{124}{3}(b+c)U+\tfrac{23}{3}H-18(b+c)V+4J.
$$
Three adjacent $uv$ metric pairs give $(185/3)be$. The nonadjacent pairs give $(10/3)((b+c)d_jd_k+be)$. This recovers the full $65be$ and the polarized matrix of §2, including the norm term. The unweighted lower test already follows from the symmetric $K$ bound. Indeed
$$
 L(1,0)=568\left[U-\ell\operatorname{diag}(d)-(A-\ell)dd^t/N\right]+116V,
 \qquad \ell=-7/3 .
$$

## How robust is the rejection?

For block 3 put $d=1031$, $U=U_{33}$, $H=H_{33}$, and take $p=1/10,q=1$. At zero transverse sum I obtain
$$
 L_0=\tfrac{976}{15}U-124H+\tfrac{92}{15}\tfrac{d^2}{825}
       +\tfrac{704}{5}d-\tfrac{14}{9}d^2 .
$$
The possible correction is bounded above by $(66/5)\|s\|^2$ as claimed. Projecting $P$ onto the scalar and multiplication matrices gives the stated cap on $\|s\|^2$. Even using just $U<26440$ and $H>5927$, the cap is below 18666 and the combined bound is below $-268600$. The exact values yield $L<-268800$. The other endpoint's failed pivot by itself only tests zero transverse sums.

[Independent check](review/recheck.py) uses the existing rational mass inputs and no code from the proposed skew test. Run `python3 -B Classical/Tests/Averages/review/recheck.py`. It tests the trace rearrangement on a small arbitrary cubic before applying the laws, then checks both skew bounds with the constant and both endpoint weights. The Ising and six-energy saddle data pass. The global array with zero transverse sums fails the lower bound at pivots 3 and 11 respectively for the two endpoint weights.

## The two other proposals

**Intermediate paths merit a trial.** $S$ is a pairing with transpose and need not be a positive Gram matrix. $R\pm S$ are positive semidefinite. For outer blocks $A,B$ and inner blocks $j,k$, impose the following shared constraints from the start, including the radial block. Write $A_0=13858/3$.
$$
\begin{aligned}
 S_{AB;jk}&=S_{jk;AB},\\
 R_{AB;jk}&=\langle P_j K(P_A)P_k,P_j K(P_B)P_k\rangle_F,\\
 \sum_A (1,r_A) R_{AB;jk}&=\delta_{jk} U_{jB}(A_0,899r_j).
\end{aligned}
$$
The first identity exchanges opposite pairs in the four-factor contraction. The second gives a positive Gram matrix **in the outer indices** for each fixed $j,k$. The last follows from $K(I)=A_0 I$ and $K(X)=899X$. For $D,E$ independently $I$ or $X$ with block values $D_B,E_k$, summing the two free indices also gives
$$
 \sum_{B,k}D_BE_k S_{AB;jk}
 =\sum_{u\in A,w\in j}\operatorname{tr}(D F_{u*w} E F_u F_w).
$$
The right side uses only traces through five, with repeated $x$ in the fifth. For $D=E=I$ it is $899U_{Aj}$. These conditions can test joint feasibility. They do not establish realization by a cubic.

**Defer fixed-point counting.** Both specified maxima have derivative spectrum strictly inside the unit disk and local index $+1$. This only compares the two local contributions. It says nothing about equality of the total counts. A weighted global identity would need a treatment of the domain where the square vanishes, degeneracies, and any nonreal contributions.
