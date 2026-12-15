# The final order five with one raised elliptic pair

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent check of [HandleReview §6](HandleReview.md), 15 December 2026.

**Conditional pass.** The argument excludes $(2^{18},3,5)$. I used the ordered extraction, elliptic extension and diagonal estimates in [HandleAudit](HandleAudit.md), together with $P(d,d+2)$ from [ElevenFlagsAudit §1](ElevenFlagsAudit.md) at every needed valence. The earlier forty-flag exclusion alone would be insufficient. I have not rechecked the geometric base cases of the flag induction here.

## 1. The triple test at a degenerate rational component

The point requiring care is that the proposed rational component **itself** has degenerated into a tree. It is insufficient to allow only degenerations of the complement without explaining the extension over the rational factor too.

Work in one ordered deformation chart. Let $q_1,\ldots,q_r$ be the distinct original handle parameters incident to the combined tree, using a loop parameter just once. Let $v$ be its outgoing parameter. Each original label on the tree has weight two. With the node floors included, the required version of $P(d,d+2)$ is
$$
 F\in\left(\prod_{i=1}^r q_i^2\right)v^2
                (q_1,\ldots,q_r,v^{d+1}).
$$
Indeed the residual series after setting the $q_i$ to zero must have zero coefficients of $v^0$ through $v^d$. This is invariant under multiplying each node equation by a unit. The tree's internal parameters are independent of $q_i,v$. The displayed condition extends from the locus where those internal nodes are smoothed. In the quotient by $(q_1,\ldots,q_r,v^{d+1})$ no internal smoothing parameter is a zero divisor. Equivalently the vanishing in each successive $v$ degree extends by density on the ordered gluing space. The internal edges to smooth here are **only the edges of the rational tree**. A handle with both ends on it becomes a loop on the smoothed component and keeps its $q_i$.

Taking the indicated square on each $q_i$ therefore leaves divisibility by $v^{d+3}$. Extractions on other independent parameters preserve it, including the raised handle outside the tree and the earlier trivalent bubble edges. No exchange of two arbitrary higher Taylor coefficients is necessary.

At a pole of order $l$ the new stable weight is $w_1+w_2-l$. The two old cotangent lines on the three-pointed tail are constant. An ordinary-only tree of size $a$ has $a-1$ binary mergers, so the root weighs $2a-(a-1)-e_A=a+1-e_A$. On a general smooth elliptic fiber the terminal ordinary coefficient is a nonzero constant. Two successive binary collisions of three terminal roots have ordinary order zero at each step. The first stable coefficient still has constant ordinary value after the cotangent rescaling, up to the fixed three-pointed factors. Thus the outgoing order is exactly $n+3-e_A-e_B-e_C$ for $n$ original labels. The discriminant and Hodge trivializations supply no divisor on that fiber. If $n\ge9$, then $10\le d=n+1\le37$ and the outgoing order is at most $d+2$, contradicting the divisibility above. This validates the bound of eight on any three ordinary-only terminal blocks, for any selection order.

## 2. First selection and the borderline count

Here $W=12+2(18\cdot2+3)-12\cdot5=30$. If $N$ blocks remain at termination, the expenditure is $38-N+e$, hence $N\ge8+e$.

For a split pair, track the two paths back from its present blocks of sizes $a\le b$. A merger of cost $l$ on one path can lose at most $l$ in the diagonal order by comparison with any pole against the opposite block. If the selected side was strictly larger before that merger, an equal pole would have beaten it on size sum. In this case the loss is at most $l-1$. The path ending at size $a$ has at most $a-1$ steps. The other has at most $a$ steps with pre-merger size at most $a$, even if the paths alternate in relative size. This accounts for the full $2a-1$ allowance. All further losses fit within $e_A+e_B$, since the paths are disjoint. The terminal bound is consequently $0\ge z-(2a-1)-e_A-e_B$.

For mates already united, use their **first** common subtree, which may be smaller than the present block. To have a pole just before joining requires a loss strictly greater than $z$. The preceding costs in that subtree total at most $a-2+e_A$ for a present block of size $a$. This gives $a\ge z+3-e_A$. Thus the split and united cases both imply minimum block sizes $\lceil(9-e)/2\rceil$ for ordinary labels and $\lceil(19-e)/2\rceil$ for raised ones in the range $0\le e\le5$.

For $e\le4$ there are at least six ordinary-only blocks, all of size at least three, impossible by the triple test. At $e=5$ there are at least eleven ordinary-only blocks of size at least two. At most two can exceed two. The nine-block bound of [HandleAudit §3](HandleAudit.md) forces exactly eleven, with sizes $2^9,3,3$ since $4+3+2>8$. There must also be two separate raised blocks of size at least seven. The total of 38 forces both sizes to equal seven. The raised pair then needs at least $18-(2\cdot7-1)=5$ excess units in its two blocks, leaving zero elsewhere. A size-two block sharing a pair with any other ordinary-only block would have diagonal order at least $8-3=5$. Mates cannot form their own size-two block. The eighteen distinct mates required outside the nine size-two blocks have only fourteen possible places in raised blocks. This exhausts the borderline case.

## 3. Crossing and singleton losses

The first rule must therefore stop at a pole of order at least $7-e$. At the crossing the priority really does switch to **least size sum among all qualifying poles**. If a singleton $x$ loses its positive mate order when $B$ containing its mate joins $C$, the discarded candidate $(x,C)$ qualifies by the old lower bound $7-e$. Minimality forces $|B|=1$. The old mate order is now at least eight, so the competing pole has order at least eight. The tie rule forces the selected cost to be at least eight too. A loss on the other side would likewise require $|C|=1$, impossible for a pole that large. Hence the crossing gives at least six excess units, and at least seven if a singleton loses its zero.

Exhausting singleton pairs creates no new such loss, since a mate zero of at least eight loses at most three. A mate already in a larger block is unaffected. Thereafter singleton-to-singleton orders stay nonnegative. When a singleton joins a larger block, a surviving singleton with its mate already inside that block cannot lose its zero. Only the mate of the joining singleton can lose one, and only if its competing pole against the same block has order at least eight. The maximal singleton-to-block rule then supplies at least seven new excess units. One unit suffices to charge that loss.

Once no pole touches a singleton, varying any uncharged singleton would give a regular function with a zero on a general compact elliptic fiber, inconsistent with generic nonvanishing. Later mergers can only decrease the singleton count. Thus $e_{\rm final}\ge6+s$ for the final number $s$ of singletons. It follows that $N-s\ge14$. At least twelve nonsingleton blocks are ordinary-only, so at least ten have size two. The bound $j\le9$ remains valid with singletons present because the $2j$ labels in size-two blocks require $2j$ distinct mates outside those blocks. This is the final contradiction.

Under these inputs §6 leaves five candidate lists. It makes no assertion of their realization or of global vanishing.
