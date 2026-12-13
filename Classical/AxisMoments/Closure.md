# Two small rank tests for the last mixed commutator

[Overview](../AllSizes.md) · [Ten slots](TenSlots.md) · [Six indices](SixIndices.md)

**13 December 2026 · Conditional reduction for human review.** It concerns the 10-slot transfer in `Classical/AxisMoments/TenSlots.md` and `SixIndices.md`. It does not supply that transfer. The two additional tests below concern only the known compact Monster representation. The multiplicities have been checked. Both ranks are open. The point of the reduction is to replace a further comparison on the candidate by finite questions strictly internal to the reference.

Use the real notation of those notes. Let $P$ be the 196883-dimensional space with the original, unscaled product $f$. Let $U,L$ be the constituents of the axis functions of dimensions

$$
u=47377503606648784400,\qquad \ell=49609712911192813665.
$$

They occur with multiplicity one in the fourth and fifth ordered tensor powers respectively and occur in no smaller powers. They are orthogonal summands of the symmetric powers. We use their chosen isometric embeddings. The off-diagonal block $A_j:L\to W$ of the coordinate action has range in $U$ by the character calculation. Set $G_{ij}=A_i A_j^t$ on $U$, $R_{ij}=A_i^t A_j$ on $L$. On the candidate define $cY_k=\sum_{a b} f_{kab} R_{ab}$ as in TenSlots, with the nonzero reference constant $c$.

Use $K=\sum F_i\otimes F_i$ and $\tau$ for the coordinate flip on $P^2$. The symmetric eigenspaces are the scalar, primary, $S$ and $F$ channels with $K$ eigenvalues $13858/3,899,155/3,-7/3$, and the skew ones $J,H$ have eigenvalues $845/3,-1/3$. Their dimensions in this order are

$$
1,196883,842609326,18538750076,21296876,19360062527.
$$

In the reference these are real irreducible summands by the tensor-square character calculation. The candidate has the same spectral identities under ten-slot transfer. Here $F$ denotes the large symmetric channel, as distinct from an indexed multiplication matrix $F_i$.

## The two tests

In the reference take $B=(B_j)$ in the two-dimensional space $\operatorname{Hom}_{\mathbb M}(U,U\otimes P)$. Write $D(B)_{jk}=B_j A_k$. For $Q\in\operatorname{End}_{\mathbb M}(U\otimes P)$, with coordinate blocks $Q_{ja}$, put

$$
\mathcal L(Q)_{jk}=\sum_{a b} Q_{ja} f_{akb} A_b.
$$

Let $\mathcal F$ be the space of these $Q$ with the coordinate pair $(j,a)$ in $F$, of dimension 20 out of the full 47. The maps $D(B)$ and $\mathcal L(Q)$ are in $\mathcal V=\operatorname{Hom}_{\mathbb M}(L,U\otimes P\otimes P)$ of dimension 10.

1. Does $\mathcal L(G)$ belong to the span of $D(B)$ and $\mathcal L(Q)$ for $Q\in\mathcal F$? Rank 10 for these 22 vectors would suffice.
2. Does $\Pi_S\mathcal L(G)$ belong to the span of $\Pi_S D(B)$? Here $\Pi_S$ projects the two coordinate wires, and rank two for this pair of projected vectors would suffice.

These are concrete reference Gram tests. The smaller ambient dimension statements follow from the character calculations below. The first test could also allow $Q$ whose $j,a$ pair is scalar or primary, since their images are multiples of the split $\mu^* A$ or tensors $K D(B)$ respectively. Both have zero $J$ component. In particular $\mu^* A$ can be included in the first test without any added condition, because it has symmetric coordinate wires and its pairings transfer.

**Claim.** If both answers are yes, ten-slot transfer suffices on its own for the axis construction of SixIndices. It forces vanishing of the mixed commutator, which is the additional comparison used there.

## Proof

Write $T_{jk}=A_j Y_k=\mathcal L(G)_{jk}/c$. Tensor norms and inner products on arrays are the sums of the Hilbert–Schmidt norms and products. Every claim that a scalar transfers below means it can be computed by successive binary joins whose inputs and output each have at most ten $P$ wires, with contraction permitted. One $U$ index counts as four, one $L$ as five.

**First test.** All Gram entries of $\mathcal L(Q)$ transfer. Form $Q^tQ'$ by joining the $U$ and one coordinate. The remaining two coordinates act against a four-coordinate kernel $\sum_k f_{akb}f_{a'kb'}$, after which one closes against $G_{bb'}$. Gram entries of $D(B)$ transfer by joining on $U$, then closing against $G$. For $\langle D(B),\mathcal L(Q)\rangle$ join $B_j^t$ with $Q_{ja}$ on $U$ and $j$, then join the remaining $a$ with $f$ and close against $G$. The entry $\langle \tau D(B),\mathcal L(Q)\rangle$ also transfers by joining $Q_{ka}$ with $G_{bk}$ over $U$ and $k$ before closing against $B$ and $f$. Thus one can include the flipped $D(B)$ as well. The split $\mu^* A$ is $\mathcal L(I)$, with $I$ the identity on $U\otimes P$. Thus the linear relation in test 1 transfers by its squared norm.

The projection $\Pi_J D(B)$ vanishes in the reference since $J$ is absent from $U\otimes L$. Its squared norm transfers by inserting the four-index projection between $B_j^t B_{j'}$ and $G_{k'k}$. This works for all coordinate bilinear kernels pairing two such $D$ tensors. Also $\Pi_J\mathcal L(Q)=0$ for $Q\in\mathcal F$ on either model. The purely local operation on $F\otimes P$ with kernel $\Pi_{J,jk;lm} f_{akb}$ (summing over $j,k,a,b$ against the input) is zero because $J$ is absent from $F\otimes P$ in the reference. Its five-wire identity transfers. Therefore

$$
\Pi_J T=0.
$$

**Second test.** For the symmetric channel $S$ one must transfer $\langle\Pi_S D(B), T\rangle$ without assuming a general rule for eleven wires. Since $\Pi_J D(B)=0$, the projection on $S$ applied to $D(B)$ is a fixed linear combination of $I,\tau,K,\Pi_{\mathrm{scalar}},\Pi_P$ applied to $D(B)$. This follows from the four symmetric eigenvalues and the sole remaining skew eigenvalue. The primary projection is $\mu^*\mu/(13858/3)$.

Here are the required width checks. The unchanged pairing transfers as above. In the flipped pairing

$$
c\langle \tau D(B),T\rangle=\sum_{j k p q} f_{kpq}\operatorname{tr}(B_k^t G_{jp}G_{qj})
$$

join the two $G$ factors over $U$ and $j$ before contracting. For the $K$ pairing use

$$
c\langle D(B),KT\rangle=\sum_{j k m n p q r} f_{rjm} f_{rkn} f_{npq}\operatorname{tr}(B_j^t G_{mp}G_{qk}).
$$

Join $B_j^t$ to the first cubic over $j$, then to $G_{mp}$ over $U$ and $m$. The other two cubics joined over $n$ act on the remaining two coordinate wires, after which close against $G_{qk}$. For the scalar and primary parts use

$$
c\sum_j T_{jj}=\sum_{jpq} f_{jpq}G_{jp} A_q,\qquad
c\, (\mu T)_i=\sum_{jkpq} f_{ijk} f_{kpq} G_{jp} A_q.
$$

The latter four-slot kernel replaces $j,p$ by $i,q$ before joining $A$ over $U,q$. Thus all the cross terms and the Gram entries of $\Pi_S D(B)$ transfer. Orthogonal projection onto their span now gives

$$
\|\Pi_S T\|^2\ge \|\Pi_S T_{\mathrm{ref}}\|^2.
$$

**Opposite inequalities.** Define

$$
N=\|T\|^2,\quad q=\langle T,\tau T\rangle,\quad p=\langle T,KT\rangle,\quad r=\langle T,\tau KT\rangle,\quad s=\|\mu T\|^2.
$$

Both $N$ and $s$ transfer by the preceding calculations. As in SixIndices, $R^-$ has only the large skew channel, with eigenvalue $\gamma=-1/3$. Its assertion on the candidate follows by squaring the projected identity and using $\operatorname{tr}(R_{ij}R_{kl})=\operatorname{tr}(G_{jk}G_{li})$. Hence

$$
s-r=\gamma\left(\left\|\sum_j T_{jj}\right\|^2-q\right).
$$

Indeed the coefficient of $\operatorname{tr}(Y_k R_{jl}Y_m)$ in $s-r$ is $\sum_a(f_{ajk}f_{alm}-f_{ajm}f_{alk})$. Acting on $j,l$ this is precisely the skew part of $K$ with the factor two. Consequently $r-r_{\mathrm{ref}}=\gamma(q-q_{\mathrm{ref}})$. Since $J$ is absent from $T$ by test 1,

$$
p-r=\gamma(N-q),\qquad p=p_{\mathrm{ref}}.
$$

Let $\lambda=-7/3$ be the large symmetric eigenvalue. From the symmetric spectral resolution, all scalar and primary terms cancel between the two models, giving

$$
108\big(\|\Pi_S T\|^2-\|\Pi_S T_{\mathrm{ref}}\|^2\big)
=(\gamma-\lambda)(q-q_{\mathrm{ref}})=2(q-q_{\mathrm{ref}}).
$$

Thus $q\ge q_{\mathrm{ref}}$ by the second test.

In the opposite direction the mixed commutator is the sum of $(I-\tau)T$ and the skew difference of the lower coordinate blocks applied to $A$. The latter difference is supported in $U$ in the reference by commutativity. All its components outside $U$ transfer as zero by the squared norm of the corresponding two $BA$ terms, using the same four-index kernel calculation as for $D(B)$. The $U$ part is $(I-\tau)D(B)$ for one $B$. The two cross terms transfer by the unchanged and flipped pairings above. Thus its total squared norm is

$$
m=2(q_{\mathrm{ref}}-q)\ge0.
$$

Together the two inequalities force $m=0$. This finishes the reduction.

## What the dimension checks can and cannot supply

For a nonzero reference $B$ one can rescale $A,B$ temporarily so that $\sum A_j^t A_j=I_L$ and $\sum B_j^t B_j=\sum B_j B_j^t=I_U$, by irreducibility and the trace. Then $\|D(B)\|^2=\ell$, while

$$
|\langle D(B),\tau D(B)\rangle|=\left|\sum_{jk}\operatorname{tr}(B_j^tB_k A_j A_k^t)\right|\le \sqrt{u\ell}<\ell.
$$

This is Frobenius Cauchy–Schwarz since the squared norms of the two arrays are $u$ and $\ell$. Consequently symmetrizing and antisymmetrizing are both injective on the two-dimensional space. In particular the skew image is the full two-dimensional skew part of $\mathcal V$. The symmetric projection is injective too, but the argument does not imply injectivity after projecting further to $S$. This is the weak point in using dimensions for test 2.

There is a smaller description of test 1. In the reference $\mathcal L(Q)$ is $Q\otimes I$ applied to the fixed tensor $\mathcal L(I)$. Only the labels common to $U\otimes P$ and $L\otimes P$ can matter. In CTblLib order these are 34,35,68,73,94,109,118. The first is $U$, already accounted for by $D(B)$. Each of the six remaining labels appears once in $L\otimes P$, with multiplicities $1,2,1,2,1,1$ in $U\otimes P$. Therefore only eight directions need to be covered modulo $D(B)$, or fewer if $\mathcal L(I)$ misses a label. Testing surjectivity of $\mathcal F$ onto all six multiplicity matrix blocks, a map to dimension $1+4+1+4+1+1=12$, is a stronger sufficient condition. Dimension alone cannot guarantee this. Neither the test nor failure of that stronger condition would prove failure of ten-slot transfer.

A tempting alternative is to take all 61 equivariant maps $U\to P^{\otimes5}$, apply them after $A$ and permit all permutations of the six outputs. The symmetric part has dimension at most five, while the desired symmetric multiplicity of $L$ in $P^{\otimes6}$ is seven. Hence this cannot span the full space.

## Reproduction

Use `Classical/AxisMoments` on PYTHONPATH in a directory containing CTblLib 1.3.11 `ctomonst.tbl`, as described in [Local support](LocalSupport.md). See [sector checks](sector_checks.py) and [kernel checks](kernel_checks.py). Run `python3 -B /path/to/sector_checks.py`. The script checks the multiplicities and the rank obstruction with no external Python packages. It does not check the two tests.

As a negative check `kernel_checks.py` extends the 51 constraints in SixIndices by the vanishing of $\Pi_J D(B)$ with $B_i=\sum f_{iab} G_{ab}$ and all 25 remaining five-end forest kernels. The resulting rank stays 51 and the needed mixed target raises it to 52. This is distinct from assuming $\Pi_J T=0$, which would merge the opposite pair of $A$ factors.
