# A characteristic-three centralizer calculation

*AI-generated conditional proof for review, 15 December 2026. This is a variant of [the characteristic-127 argument](Centralizer.md). It uses the same notation for the local matrices and the same binary frame calculation.*

Work over $k=\mathbb F_3$. Use the reductions of the rational local matrices, with Pauli group $Q$, Singer lift and twelve coordinate signs as generators of $G$. Assume that the local binary image attains the bound of [Frames.md](Frames.md). Assume a finite set $\mathcal X$, preserved by $G$ and triality and containing the short axes $\mathcal P$, satisfies the following two conditions.

1. Its $z$-fixed elements are the short orbit and the single orbit through the octad-derived vector in [Centralizer.md](Centralizer.md). The latter has size $11\,935\,123\,200$.
2. Those elements whose middle block has **506 nonzero coefficients** form a single $G$-orbit.

Then for any group of linear isometries $H$ preserving this set and containing $G$, the centralizer $C_H(z)$ is $G$.

## The moment lifts locally

Lift just the two specified local orbits to the rationals, using the rational versions of their two representatives and of the local generators. All the entries are dyadic. The rational local group is finite. Indeed the binary representation has finite image and its kernel consists exactly of $Q$ by [Frames.md](Frames.md), since an orthogonal rational scalar is a sign. Its reduction is the stated local group by construction.

The short orbit reduces injectively since its signed middle entry determines the vector. In the rational octad-derived orbit all middle entries belong to $\{0,1/4,-1/4\}$, which remain distinct modulo three. Indeed its representative has 56 pair entries of magnitude $1/4$ and 64 Fourier entries of that magnitude. The rational symmetric block is one quarter times the orthogonal projector onto the span of the short lines in the middle support. This holds at the representative, where the 56 pair lines span the eight coordinate directions of the octad and the 64 octad lines lie in their span. It transports by every local matrix. Thus reduction determines the entire rational vector, proving injectivity. The two images are disjoint by support size.

Consequently the moment of the two ternary orbits is the reduction of the rational moment. There is no need to lift the global set $\mathcal X$. In the notation of [Centralizer.md](Centralizer.md), on a rational symmetric matrix $a$ the formula is
$$
 D(a)=13\,308\,120\,a+82\,329\,660\operatorname{tr}(a) I.
$$
Here the second coefficient is $(1\,989\,219\,960-13\,308\,120)/24$. Both coefficients are divisible by three. On $L$ the scalar is $910\,808\equiv 2$. Hence the ternary moment is zero on $A$ and invertible on $L$. Together with $z$ this distinguishes the three blocks, even though the trace splitting of $A$ does not survive.

Any $c\in C_H(z)$ preserves the two fixed orbits separately. Indeed their symmetric squared norms reduce to $4\equiv1$ and $1/2\equiv2$, and $c$ is an isometry preserving $A$. This distinction does not require it to preserve matrix rank. The short symmetric matrices $A_s$ are distinct, since they determine the short lines and these remain distinct by [Frames.md](Frames.md). The two short axes with the same symmetric part differ only by the sign on their unique middle entry. Consequently $c$ permutes the $A_s$ and acts by the same permutation, with possible signs, on $X_s$. In particular it now preserves the number of nonzero middle entries.

## From 506 entries to full frames

For any $i$ the singleton-derived triality representative of [Centralizer.md](Centralizer.md) has symmetric block $I-u_i u_i^{\mathsf T}$ in characteristic three. Its middle support consists of the 506 pair labels on the 23 coordinates other than $i$. These are all of $S_w$ except the 46 labels on pairs through $i$. Its spin part is again $2(e_0+e_\Omega)\otimes u_i$. By the middle support hypothesis every such support in $\mathcal X$ is obtained from this one by a local transformation, and all the frames and omitted coordinates occur.

Two of these 506-element supports belong to the same frame exactly when they intersect in more than 296 positions. In the same frame their intersection has size at least $2\binom{22}{2}=462$. To prove the converse, write $L_f$ for the binary span of $S_f$. It has dimension 12 and $S\cap L_f=S_f$. This last equality holds in the standard frame by the three label shapes and transports by transitivity. Distinct frames have distinct $S_f$ by the translation argument of [Centralizer.md](Centralizer.md), hence distinct $L_f$.

A proper subspace of $L_w$ is contained in a hyperplane. A defining functional nonzero on $w$ kills just one label in each coordinate pair, giving 276 labels. A defining functional zero on $w$ is specified by a nonconstant codeword modulo $\Omega$, of weight $m$ between 8 and 16. It kills
$$
 2\left(\binom m2+\binom{24-m}2\right)\le296
$$
labels. The bound applies in every frame and to the intersection of any two different frame spans. This proves the criterion. It also proves that the 506 remaining labels span the whole 12-dimensional space.

Thus the permutation induced by $c$ on the labels preserves the partition of these partial supports by frame. Their union in each part gives the full $S_f$. By removing a local element we may suppose that $c$ preserves the standard frame.

## Recovering the label permutation in characteristic three

The 24 omitted sets of size 46 in the standard frame determine the coordinates. The intersection of two of them is the corresponding pair of labels. Therefore $c$ sends the two labels at $ij$ to those at $\pi(i)\pi(j)$, for a coordinate permutation $\pi$.

The sums and differences of their symmetric blocks are
$$
 A_{B_{ij}}+A_{C_{ij}}=2(E_{ii}+E_{jj}),\qquad
 A_{C_{ij}}-A_{B_{ij}}=2(E_{ij}+E_{ji}),
$$
where $E_{ij}$ are matrix units. The pair sums determine the individual diagonal units in odd characteristic. Thus $c$ permutes the diagonal units according to $\pi$ and acts on an off-diagonal entry by the same permutation and a possible sign $\eta_{ij}$.

The diagonal supports of the short matrices have sizes 2, 8 and 23. Those of size eight are precisely the octads, so $\pi$ preserves the octad design. Its entire automorphism group is realized by the local frame stabilizer by equality in [Frames.md](Frames.md). Remove an element inducing $\pi$ to leave the diagonal units fixed. On any three coordinates choose an octad containing them. Since the image of its short rank-one matrix still has rank one with unchanged nonzero diagonal there, the three off-diagonal signs satisfy $\eta_{ij}\eta_{jk}\eta_{ki}=1$. This follows by multiplying the three off-diagonal entries and comparing with the product of the three diagonal entries. Hence $\eta_{ij}=(-1)^{d_i+d_j}$ for a binary vector $d$, by using one fixed reference index.

For each $i$, the line $W_{0,i}$ has zero at $i$ and ones elsewhere modulo three. Its image is another singleton line missing $i$. Its other signs imply that $d$ agrees with some codeword off position $i$, absorbing an overall sign by $\Omega$. For two different missing positions the corresponding codewords differ in at most two places, hence coincide by minimum distance. It follows that $d\in C$. Remove this local sign change. Now $c$ fixes all symmetric matrices. The short symmetric matrices are distinct, including those of singleton type by the same minimum-distance argument, so $c$ acts on $L$ by diagonal signs.

## The final kernel

The argument with $D_0$ in [Centralizer.md](Centralizer.md) applies to the 506 nonzero coefficients. They still generate the full positive elementary abelian group $D_0$ because their labels span $L_w$. The omitted coordinate specifies the symmetric part. The signs at the remaining 506 positions determine the spin character and conversely, and $Q$ realizes all the characters. The spin component has squared norm 4, a unit. This proves the same two-element fibre statement in characteristic three. In the pointwise-kernel argument the Singer mixed line is available modulo three, and the proofs by Pauli commutation and the commutator with $Q$ are unchanged. The surviving supports cover every short label as the frame and omitted coordinate vary. Therefore $C_H(z)=G$.

To see why there must be a mixed line even after reduction, suppose the coordinate matrix of $U$ were monomial. Then it would preserve the pair labels by their two-element supports and fix their common binary pair sum $w$. The other local generators also fix $w$, contradicting its orbit size.

**Boundary of the result.** The orbit hypotheses require coverage for the same local group. [Comparison.md](Comparison.md) gives the proposed transfer and lists the external inputs. The symmetric ranks below are diagnostics for local orbits. At the stage of identifying the two fixed orbits, an arbitrary centralizer element need not yet be known to preserve rank.

## Testing the orbit inputs

Run [centralizer3.py](centralizer3.py) with the directory containing `first.py`, `first.json` and `transports.json` as its argument. It reruns the detailed-balance calculation with mmgroup 1.0.8 over $\mathbb F_3$, checks that the twelve middle support counts are distinct and computes the symmetric ranks by elimination. The measured data are

| | 2A | 2B | 4A | 4B | 4C | 6A | 6C | 8B | 6F | 10A | 10B | 12C |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Middle support | 1 | 120 | 506 | 2792 | 3856 | 25840 | 23187 | 42268 | 61584 | 33375 | 44840 | 44732 |
| Symmetric rank | 1 | 8 | 23 | 7 | 24 | 1 | 8 | 11 | 8 | 22 | 24 | 8 |

Both rows are local invariants by the signed middle action and the orthogonal coordinate action. Only 2A and 2B have zero spin. The measured second orbit size is $11\,935\,123\,200$, and the total is $97\,239\,461\,142\,009\,186\,000$. The short and octad representatives lie in the indicated orbits by their middle supports. This use of the certificate depends on the implemented local words acting in the same local group, the action on binary frame labels, and the unordered triality-coset property from the finite orbit calculation. The script does not reprove those dependencies.
