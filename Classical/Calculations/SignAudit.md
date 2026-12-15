# Review of the four-law implication and the signs at charge eight

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, 15 December. **Pass, conditional on the split.** I found no missing hypothesis between the four mixed laws, the repeated fifth used at charge eight, and the claimed group of 1,024 signs on the full algebra. Below is an independent finite calculation of the fifth implication and a short way to exclude a hidden sign on the energy-one space. Neither uses a reference algebra, a rank assumption or a vertex-algebra theorem.

The input is precisely the positive real algebra in [Recovery](../Reconstruction/Recovery.md) with its displayed primary laws of degrees one through four, and the charge-eight case in [TwoEnergies](TwoEnergies.md). The fourth law is the **ordered multilinear** identity. Merely knowing the fourth power trace would leave a gap at the first matrix identity below. The proof gives no reason why a split with only two interior energies must exist.

## 1. An independent certificate for the repeated fifth

Use the primary space only. Write $n=196883$, $s=\sqrt3 f$, $D_x=\sqrt3 F_x$, $p=13858$, $q=2697$. Thus $\operatorname{tr}D_xD_y=p(x,y)$ and $\operatorname{tr}D_xD_yD_z=q s(x,y,z)$. Take an orthonormal basis, writing $D_i$ for its slices. On matrices define
$$
 K(M)=\sum_iD_i M D_i,\quad R(M)=M^t,\quad
 E(M)=\operatorname{tr}(M)I,\quad
 S(M)=\sum_i\langle D_i,M\rangle D_i .
$$
Here the pairing is Frobenius. Symmetry of the cubic and the fourth law give
$$
 \begin{aligned}
 K^2&=496(K+S)-348KR+965(1+E)+120R,\\
 J&=496(K+KR)-348S+965(1+R)+120E,
 \qquad J_{ij,kl}=(K^2)_{il,kj}.
 \end{aligned}
$$
Indeed $K_{ij,kl}=\sum_a s_{ika}s_{jla}$ and $(K^2)_{ij,kl}=\operatorname{tr}D_iD_kD_lD_j$. The second line transposes the second matrix factor of $K^2$. Equivalently $J=\sum_{a,b} D_a D_b\otimes D_b D_a$.

The scalar and slice spaces are orthogonal by the first law. On these, $K$ acts by $p,q$ respectively by the second and third laws. It is self-adjoint because each $D_i$ is symmetric. On the remaining symmetric and skew spaces its eigenvalues are roots of $z^2-148z-1085$ and $z^2-844z-845$. Since $\operatorname{Tr}K=0$ and $\operatorname{Tr}(KR)=np$, the dimensions and traces determine all multiplicities. The two operators are simultaneously diagonal in the following table.

| Space | $K$ | $J$ | Multiplicity |
|---|---:|---:|---:|
| Scalar | 13858 | 37375026 | 1 |
| Slices | 2697 | −2145230 | 196883 |
| Remaining symmetric | 155 | 155690 | 842609326 |
| Remaining symmetric | −7 | −5014 | 18538750076 |
| Skew | 845 | 0 | 21296876 |
| Skew | −1 | 0 | 19360062527 |

Put $C_{abcde}=\operatorname{tr}D_aD_bD_cD_dD_e$ and $U(T)=T+T^{(12)}$. Pairing two pentagons with the same or crossed initial labels gives
$$
 \|U(C)\|^2=2\operatorname{Tr}(K^5+K^3J)
 =60\,315\,403\,447\,894\,794\,439\,968. \tag{1}
$$
This computes the longest contraction separately, with no pentagon replacement.

### Checking the candidate polynomial against the pentagon

Let $[ab|c|de]=\sum_{i,j}s_{abi}s_{icj}s_{jde}$ and $G_{ab}=g_{ab}s_{cde}$ using the other three slots. Write
$$
 t=([12|3|45],[14|3|25],[15|3|24],G_{12},G_{13}),\quad
 \lambda=(89,12,-66,185,30),\qquad B=\sum_{\rm cyc}\lambda\cdot t .
$$
The five rotations of each entry exhaust the fifteen labelled trees and ten metric-cubic tensors. For the following pairings **divide by $np$**. Let
$$
 A=496p+148q+1085,\qquad O=992q-348p+1930 .
$$
These are the fourth trace paired with a two-cubic tree whose end pairs are adjacent or opposite in the trace. To see this, a tree paired with itself gives $p$, with either other pairing it gives $q$, and with a metric pairing it gives zero for matching pairs and one otherwise.

The five normalized pairings $v_i=\langle C,t_i\rangle/(np)$ are
$$
 \begin{aligned}
 v&=(q^3,\ 496(A+O)-348q^2+965(p+q)+120p,\ qO,\ pq,\ q^2)\\
  &=(19617462873,\ 30128187,\ -5785685310,\ 37375026,\ 7273809).
 \end{aligned}
$$
For the first and third entries collapse an adjacent end pair by $\sum_{a,b}s_{abx}D_aD_b=qD_x$. For the last two use $\sum D_a^2=pI$ and $K(D_b)=qD_b$. For the second entry contract the $b,e$ pair in $[ad|c|be]$ around the slot $a$. With $a,y$ denoting basis vectors and $a\diamond y=D_a y$, the fourth rule gives
$$
 \sum_{b,e}s_{bey}D_eD_aD_b
 =496(D_aD_y+D_yD_a)-348D_{a\diamond y}
 +965(ay^t+ya^t)+120(a,y)I.
$$
Take its trace against $D_cD_d$ and sum with $\sum_x s_{adx}s_{xcy}$. The two ordered fourth traces contribute $A,O$, the slice term contributes $q^2$, the two rank-one terms $p+q$, and the identity term $p$.

Here is the entire shorter calculation for $M_{ij}=\langle t_i,\sum_{\rm cyc}t_j\rangle/(np)$.
$$
 M=\begin{pmatrix}
281341834&26950006&87152440&30413&35807\\
26950006&281341834&87152440&35807&30413\\
87152440&87152440&221139400&33110&33110\\
30413&35807&33110&196885&4\\
35807&30413&33110&4&196885
\end{pmatrix}.
$$
The following rules reproduce it by inspection of five rotations per entry.

* Two trees give $p^2$ if identical and $pq$ for exactly one shared end pair. With no shared end pair they give $O$ if the central slot agrees and $q^2$ otherwise. In the former case the four outer vertices form a square with opposite pairings. In the latter case there are two triangles joined by three edges.
* A metric pair against a tree gives zero if it matches an end pair, $p$ if it meets the central slot, and $q$ otherwise.
* Two metric-cubic terms give $n,1,0$ if the metric pairs are identical, intersect in one slot, or are disjoint.

Direct multiplication gives $M\lambda=v$ with $\lambda$ read as a column. By cyclicity $C-B$ is therefore orthogonal to all 25 terms. Their span is stable under every permutation, hence $U(C-B)$ is orthogonal to $U(B)$. Sorting the terms of $B^{(12)}$ into the five classes gives total coefficients $(58,-19,136,615,460)$. Thus
$$
 \|U(B)\|^2=\langle U(C),U(B)\rangle
 =2np(503,41,-194,1540,610)\cdot v,
$$
which equals (1). Positivity proves $U(C-B)=0$. Cyclicity gives antisymmetry under all adjacent transpositions, so **any two equal inputs** suffice, even when nonadjacent.

Dividing by $3^{5/2}$ gives the projected coefficients $(89/3,4,-22,185/9,10/3)$. Restoring the scalar line adds $1/3$ to the first and $1/9$ to the fourth coefficient while retaining projected trees. The words needed in [EightAxes §4](EightAxes.md) are $ddaaa$, $dddyy$, $daabb$, $dabab$ and their shorter terms. All fifth words have repeated primary inputs. In particular the ordered difference never needs the unrestricted fifth law. This also covers pure powers in [Foundations §3](../Reconstruction/Foundations.md).

## 2. From one peak to signs

The skew spectrum above gives $K+1\succeq0$ on skew matrices, exactly the exterior inequality of Foundations after undoing the factor three. Its nullspace gives the stated commuting criterion. The cubic maximum argument has a harmless exceptional case. If the maximizing stress $2p_{\max}/M$ equals $\omega$, then $M=1/\sqrt3$ already. Otherwise the nontrivial stress estimate applies.

I checked the two systems for the sign at a peak against all four trace features, including removal of the two transpose blocks against the primary stress line. For axis energies $0,1/2,1/16$ denoted $Z',H',W'$, the squared norms on $Z'H',H'H',H'W',W'W'$ for an $H'$ input are $(78660/47,0,0,2944)$. For a $W'$ input on $Z'W',H'W',W'W'$ they are $(1636335/376,2139/8,0)$. The first zero kills $H'H'H'$ and the second kills $H'H'W'$. The latter is needed before solving the second system. The remaining odd blocks vanish by the zero-energy commuting criterion and the stress lines. Hence $\tau_u$, negative at $L_u$-energy $1/8$ for a unit peak $u$, is a full multiplication sign. Negating $L_u$-energy one gives $\sigma_u$ **on the fixed algebra of $\tau_u$ only**. No extension of $\sigma_u$ is needed.

In the charge-eight decomposition $Z,H,U,A$ of [EightAxes](EightAxes.md), $\tau_u$ preserves these spaces because it is a polynomial in $L_u$ and $u\in A$. On $H$ it commutes with every $L_a$ for $a\in A$ by the already established simultaneous diagonalization. The action map on $H$ is injective since the 496 peak vectors span $A$. Conjugating $L_a|_H$ therefore shows that $\tau_u$ fixes $A$ pointwise. It fixes $Z$ since $AZ=0$. In particular the full signs commute. This reasoning does not assume that the eigenvalue functionals preserve products.

## 3. Excluding a hidden action on $U$

Here is a short check independent of the adjacent-pair overlap calculation. Let $Q$ be the negative projector of any nonidentity orthogonal multiplication involution, restricted to the primary space. The unit is fixed. Put $r=\operatorname{tr}Q>0$. For each unit negative vector $w$, the symmetric slice $D_w$ has only off-diagonal blocks between the two signs. Consequently
$$
 (w,K(Q)w)=\sum_i\|QD_i w\|^2
 =\|QD_w\|_{\rm F}^2=p/2 .
$$
The largest eigenvalue of $K$ off the scalar matrix line is $q$ by §1. Projecting $Q$ onto that line gives
$$
 pr/2=\langle Q,K(Q)\rangle\le pr^2/n+q(r-r^2/n),\qquad
 r\ge\frac{833208856}{11161}>74653.
$$
Any product of the peak signs acting trivially on $H$ could negate at most $\dim U=67456$ directions. It is therefore the identity. This proves faithfulness on $H$ without importing the full sign rank theorem. In particular a distinguished triple whose adjacency rows sum to zero has sign product one **on the whole algebra**.

I also checked [EightGraphReview §§2–4](EightGraphReview.md) directly. The distinguished third point $u+v-2uv$ uses $\sigma_u$ only on $A$. The triple row sum is forced by the two incidence counts, including the three vertices of the triple. For the closure step with three distinct perpendicular points the mixed $H$ trace is $31-9+2=24$, so 48 common neighbors exist. The resulting binary space has $1+496+527=1024$ elements. Every nonzero row has weight 240 or 256, excluding a radical. Thus the 1,024 actions on $H$ really are different.

For completeness, the general projector overlap in that review also checks. With $t=(u,v)$, $d=\|uv\|^2$ I obtain the uncorrected trace $1127/2-172t+104t^2+50d$, plus $24(4t-d)+144t^2$ before multiplication by $(64/7)^2$. This gives $48128,47104,96256$ for adjacent, perpendicular and identical peaks. The argument excluding a joint pattern with just one minus uses $\sigma_v$ on vectors fixed by $\tau_v$, as required. With the rank estimate above only the perpendicular case is needed. There the two peak lines contribute nothing, and scaling the mixed traces in [PairRoute §2](../OneDirection/PairRoute.md) gives directly
$$
 \operatorname{tr}P_uP_v
 =(64/7)^2(1271-403-403+197/2)=47104 .
$$
Thus a nonzero singular label has sign trace $196884-4(96256-47104)=276$. The nonsingular trace is $4372$. The two row weights give the nonsingular character sums $16,-16$ and the nonzero singular sums $-17,15$. Character orthogonality yields exactly the claimed multiplicities $2452,256,128$. The trivial part is exhausted by $A\oplus Z$, and $H$ exhausts the nonsingular characters, leaving $U$ for the nonzero singular ones. Products respect label addition. No nonvanishing of all permitted products is implied.

There is also a check of the support on $U$ alone. Each of the 496 peak signs has negative dimension $96256-240\cdot256=34816$ there. Summing gives $496\cdot34816=256\dim U$. Every character is negative on at most 256 peak signs, with equality precisely at nonzero singular labels. Thus only those labels can occur on $U$, even before computing their individual multiplicities.

The result audited here ends at the peaks, their binary geometry and the full signs. It makes no claim that the four laws alone force the charge-eight split, or that these signs exhaust all automorphisms.
