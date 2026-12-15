# Where the visible signs come from

*AI-generated calculation for independent review · 15 December 2026 · [Main result](LineRigidity.md)*

Use the prescribed singleton and tensor cycles, the Pauli table and the Singer action. Keep the octad subdivision and the affine inversion $JVJ=V^{\mathsf T}$ of the proposed matrix on each octad. Let $K$ be the proposed signed Fourier block. We prove $V_{E,F}=K_{E,F}$ whenever each of the two octad labels rotates to a singleton, possibly on different turns. We call such labels visible. The comparison does not assume that the proposed full matrix satisfies the line relations.

The two ingredients are the [signed edge lemma](Partial.md) and an entry of the commuting-lines equation. For the former, if $E U^{-j}$ is a singleton, put $A=d\cap a$ where $a$ is the translation part of the rotated all-ones Pauli label $t_\Omega^{U^j}$. Join $E$ to $E+A$. The lemma gives

$$
V_{F,E+A}=(-1)^{|F\cap A|}V_{F,E}.
$$

The same rule holds for $K$. Thus agreement propagates along edges in a column index. The affine inversion gives the same implication in a row index, and also reverses the two indices. It suffices to obtain one entry per unordered pair of visible components, including a component paired with itself. The graph check finds 1,296 components, including 150 isolated invisible labels.

## A single comparison

Write $p=p_{-j}$. The product $L_0L_j=V^{-1}pU^{-j}VU^j$ is an involution. Hence

$$
 V^{-1}pU^{-j}VU^j=U^{-j}V^{-1}U^jpV. \qquad(1)
$$

Fix two labels $E,F$ of one octad. Ignore signs when naming the destinations $EU^j=W_{u,l}$ and $FU^j=q$. Use input $M_{u,l}$ and read the coefficient of $q$ in (1). For short labels write $s_j(E)$ for the sign of transport through $U^j$, and $p(w)$ for the diagonal sign of $p$ at $w$. The left side is exactly

$$
 (-1)^{P(u)}p(W_{u,l})s_j(E)s_j(F)V_{E,F}.
$$

Indeed $V^{-1}$ takes $M$ to a signed singleton, and the next transport takes that singleton to $E$. The multiplier is always a unit.

On the right, $U^{-j}$ preserves the tensor summand. Its $M$ part goes through $V^{-1}$ to singletons, then through $U^jp$ to short labels. The last $V$ cannot send any such label to a singleton. Its $N$ part instead goes through $V^{-1}$ to $M$, then through $U^jp$ to tensor symbols. Only $N$ at this stage can contribute a singleton, and no tensor symbol can contribute an octad.

Thus if $q$ is a singleton, the right side uses only the given tensor and singleton data. If $q$ is an octad label, the right side uses only $V_{z,q}$ for $z$ in its octad with $z U^{-j}$ a singleton.

## Reproducible certificate

The script [corners.py](corners.py) takes one pair of representatives and one rotation per component comparison. For 1,824 unordered pairs it chooses a rotation carrying both representatives to singletons. For the 24 remaining pairs it chooses a rotation carrying the first to a singleton and the second to an octad for which every needed entry was settled in the first round. The script checks the coefficient in (1) against $K_{E,F}$ in all 1,848 comparisons. This proves the entire visible corner.

For the arithmetic, write $R=R_U^j$ and let $A_{a,u},B_{a,u}$ be the spin amplitudes $M_a\to M_u$ and $N_a\to M_u$ under $S_U^j$. Let $C_{a,v}$ be the amplitude $M_a\to N_v$ under $S_U^j p$. The $M,N$ basis has equal squared lengths, so inverse amplitudes are transposes. In the first round, for $q=W_{v,r}$ the right side is

$$
 (-1)^{v_r}\sum_{a,k} B_{a,u} R_{k,l} (-1)^{P(a)+a_k} C_{a,v} R_{k,r}.
$$

In the second round, writing $zU^{-j}=W_{a,k}$ up to sign, the right side is

$$
 \sum_{z} A_{a,u} R_{k,l} (-1)^{P(a)} s_j(W_{a,k}) p(z) K_{z,q},
$$

where the sum uses exactly the rows specified above. The script computes just the needed columns of the spin powers. It uses the existing 64-term Walsh sums on inputs reduced modulo three, so the absolute values before reduction are at most 128. All subsequent scalar arithmetic is integral.

Run with the Plane directory on PYTHONPATH and assertions enabled. The only auxiliary modules are fromflag.py and test_sign.py. The latter supplies the explicit Fourier block and Pauli signs. No test on a random vector enters the argument.

## Short version if the commuting lines have been verified

If the reference matrix already satisfies all twelve line comparisons, subtract (1) for the two matrices. On the chosen tensor input the left coefficient is a nonzero scalar times the difference of the desired entries. The right coefficient is zero in the first round because both singleton actions are prescribed. It vanishes in the second round because all needed octad entries agree by the first round. Thus in this case only the component and coverage checks preceding the function check() are needed.
