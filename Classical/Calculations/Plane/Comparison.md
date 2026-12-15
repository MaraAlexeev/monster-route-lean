# How to compare the two constructions

*AI-generated mathematical argument and computational checks for review · 15 December 2026*

The [flag construction](FromFlag.md) defines a finite ternary matrix group $H=\langle U,X\rangle$. This note separates what can be checked from the construction, what uses the published local action, and what uses an identification of the Monster. All conjugations are $q^g=g^{-1}qg$. All checks use assertions.

## 1. A subgroup obtained without an external group package

By [the point word](PointWord.md) and [the signed star checks](Signs.md), the matrix group contains the full signed group $Q$. In particular it contains the twelve coordinate operations $Y_e=X^{-1}\widehat T_e X$ of [SignLift.md](SignLift.md). Write $G=\langle Q,U,Y_e\rangle$ with $e$ ranging over the twelve rows. These are compatible actions on the three summands, so [the frame bound](Frames.md) applies. The kernel on $Q/Z(Q)$ is exactly $Q$.

Here are the lower bounds that give equality. Run [frames.py](frames.py).

* In $Q/Z(Q)$ start with $w=(\Omega,0)$. Breadth-first traversal by the rotation and the twelve changes of signs gives $8\,292\,375$ images. This reaches every possible nonzero singular label outside the short set.
* The twelve code signs give eleven independent changes in the stabilizer, since only the constants give no pair change.
* Write $D_e$ for the diagonal signs in the 24-dimensional coordinates, and $R$ for the rotation there. Test $R^iD_eR^{-i}$ at $(i,e)=(7,35),(6,449),(8,48),(9,265)$. Encode $e$ in binary, with bit zero indexing the first row. Each product is a signed permutation by integer matrix multiplication. It sends the two short lines at a coordinate pair to the two lines at the image pair. The binary sum of the corresponding two labels is always $w$, so the product fixes the frame. The four permutations have successive nontrivial orbit lengths $24,23,22,21,20,3,16$ along the coordinate base, using Schreier generators at each stabilizer. Their product is $244\,823\,040$.

It follows that
$$
 |G|=2^{25}\cdot8\,292\,375\cdot2^{11}\cdot244\,823\,040.
$$
This is a count of the local subgroup. Identifying it with the **full** centralizer of $z$ in $H$ is a further step.

## 2. Does one change of basis work for both moves?

The comparison uses mmgroup 1.0.8. Its inputs on the reference side are the two explicit words in [crayon.py](../Finite/crayon.py), independently comparable with the [Norton implementation](https://mmgroup.readthedocs.io/en/latest/api.html#mmgroup.bimm.Norton_generators) using that file's plane option. The reference words play no role in [fromflag.py](fromflag.py).

[bridge.py](bridge.py) constructs a signed permutation $J$ of the coordinates. First relabel the 24 positions by the reference array. Express the images of the twelve rows in the reference code basis as $b_i$. Transform the dual coordinates by their pairings with this basis. To compare *signed* labels use the standard code-loop cocycle $c$ and the correction
$$
 \epsilon(d)=\sum_{i<j}d_i d_j c(b_i,b_j)\pmod2.
$$
The function **cv** applies this correction, removes the flag phase $\theta(d)$ and inserts the reference phase. It checks the point and star operators at all thirteen indices, the products of basis generators and their rotation. Use the resulting signed positions of the short representatives for the middle coordinates. Match the two tensor families by following the signed three-cycles from the singleton positions. On symmetric matrices simply permute both indices. The map is bijective since the first 300 coordinates permute and the other 196,584 distinct indices fill the complement.

The decisive check is independent of the motivation for this candidate. For **each** elementary input $v$ test
$$
 J(vU)=J(v)U_{\rm ref},\qquad J(vX)=J(v)X_{\rm ref}.
$$
The exhaustive option actually performs 196,884 tests on each side, comparing entire output vectors. It uses direct application on the first 852 inputs, the common octad matrix and permutation rules on the remaining short labels, and pure tensors on the last 98,304 inputs. There is an initial test on four dense inputs as well. Both equations passed on the whole basis in this version. The marked vector goes to $A_{1,0}$.

Equality up to one change of basis identifies the two generated matrix groups. The short [13 and 59 argument](../../Papers/TwoMoves.md) then identifies the group with the Monster **using** the established Monster representation and maximal-subgroup results. A nontrivial action of the known simple group is faithful. This inference does not prove simplicity independently.

## 3. A second comparison using only local information

The orbit arguments need the same *local* subgroup and the same short axes, not just two matching words. Use [local_bridge.py](local_bridge.py). As external input take the signed monomial action of the reference $x,d,y$ generators and the local group description in [Seysen, §§5–9](https://arxiv.org/pdf/2002.10921) and [Höhn and Seysen, §2.1](https://arxiv.org/pdf/2508.01037#page=4). These inputs concern the local matrices and their binary action. We do not use a centralizer calculation in this comparison.

Give input coordinate $i$ the 18-bit expansion of $i$ for $1\le i\le196\,884$. For each of the 18 rows apply the flag generator and then $J$, or $J$ followed by the proposed reference generator. The columns distinguish every **signed** coordinate over $\mathbb F_3$ because no column is zero and a negative one is different from a positive one. Since both actions are signed permutations, these probes determine the entire matrix. This reasoning would be invalid on a general dense matrix.

All 24 Pauli generators matched the corresponding reference Pauli elements. All twelve $Y_e$ matched the reference $y$ operations for the code rows. That $Y_e$ is monomial in the flag basis follows from [its formula](SignLift.md), since $D$ there acts by the identity or a translation on the two halves. The reference rotation is a local word. Thus $JGJ^{-1}$ in function notation is contained in the reference local group. The latter has order at most the number in §1, by the published local construction $2^{1+24}_+.\mathrm{Co}_1$ and the frame stabilizer count. Reduction cannot increase order. Hence the two local groups agree. The same test matches the standard frame modulo the central sign, compares the 98,280 integral line vectors up to sign, and identifies the starting short axis. In particular the reference set of signed short axes agrees, since each line occurs with both signs.

## 4. An alternative route to simplicity for review

[centralizer3.py](centralizer3.py) replays the [first orbit certificate](../Finite/Action.md) in characteristic three. Use the reference local action on binary labels and the **unordered** triality coset rule in [Höhn and Seysen, §3.2](https://arxiv.org/pdf/2508.01037#page=19). The local frame stabilizer permutes the two cosets $XG,X^{-1}G$ by left multiplication. Reduction preserves these relations. The 251 roots give 502 transitions. For this field use distinct middle support counts to separate the twelve local orbits. The two fixed orbits have the required sizes and only one orbit has 506 nonzero middle entries. Both special representatives come from applying $X$ to a short axis, so are included by closure.

The proposed [ternary centralizer proof](Centralizer3.md) now gives $C_H(z)=G$. Its moment calculation and recovery of the tensor block deserve independent scrutiny. The generators are isometries for the three forms specified in [Centralizer.md](Centralizer.md). For $X$ the three pair vectors have equal norm two and are mutually orthogonal, the singleton triples have norm one and the octad transforms are orthogonal.

Here is the remainder of the argument. We have $C_G(Q)=Z(Q)$ by the faithful binary action modulo $Q$. A normal subgroup of $H$ meeting $G$ nontrivially therefore meets $Q$ nontrivially, by taking commutators with $Q$ if necessary. It equals $H$ by [normal generation](Normal.md). Otherwise the subgroup has trivial centralizer of $z$ inside it. The conjugates $z,z^X,z^{X^2}$ commute and multiply to one by the three-cycle on the singleton and tensor families. Apply the [two inversions argument](../../Papers/Crayon.md) to get the trivial subgroup.

This route uses published local results, a computer-assisted orbit argument and a proposed centralizer proof. It does not use the maximal-subgroup list, the order of the whole group or a prior simplicity assertion. It still needs independent review. Counting partners to recover the full order in this field is a separate problem. The existing [partner certificate](../Finite/Action.md) uses characteristic 127.
