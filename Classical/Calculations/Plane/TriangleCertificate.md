# Three hexagons suffice

*AI-generated computer-assisted proof proposal for review · 15 December 2026. [Why these fourth powers?](TriangleDimension.md) · [Two paths](TwoFrames.md)*

**Claim.** The three short cycles around one extra line suffice to deflate a twelve-cycle when we impose the fourth-power relation on each. This local calculation uses neither the Bimonster identification nor a symmetry assumption on the quotient.

Start with the twelve switches of any induced ring of the plane, with a point first. Its three alternating points at positions $0,4,8$ are collinear by the [incidence count](TwoFrames.md). Their line is the thirteenth switch. Its three neighbors on the ring divide the rim into three arcs of four edges each. Closing each arc via that line gives an ordinary triangle with its three sides. In the [drawing](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle) these are $ABC$, $AB'C'$ and $CDC'$. The argument also works on this abstract thirteen-node diagram alone.

Label the ring $0,1,\ldots,9,a,b$ cyclically and let the outside switch $c$ meet just $0,4,8$. Apart from the Coxeter rules, impose only

$$
(h_0h_5h_2h_1h_4h_3)^4=1
$$

for the three hexagons $h=01234c,0ba98c,45678c$. Letters stand for switches. We use right actions. The following direct verification uses a certificate extracted from the three-hexagon search. It needs no translation formulas or faithfulness theorem.

The [certificate](triangle_certificate.py) alternates switch words and signed hexagon numbers. A numbered position inserts the indicated fourth power, inverted for negative numbers. After deleting those powers all remaining letters cancel in equal adjacent pairs. Thus the expanded word $g$ is the identity in our group.

Independently, act on integer vectors indexed by the thirteen switches. For a switch $i$ change just its coefficient, by subtracting

$$
b_i(v)=2v_i-\sum_{j\sim i} v_j.
$$

The expanded word takes $u=e_2+\cdots+e_7$ to $w=e_8+e_9+e_a+e_b+e_0+e_1$. This computation takes place **before** imposing the three relations. The action on vectors need not respect them.

## An elementary check of the conjugations

For every vector encountered, recursively take every step that lowers the sum of its coordinates, stopping at a basis vector. The checker verifies nonnegative coordinates, positive sum and a lowering choice at every nonterminal vector. The quadratic form $\sum_i v_i^2-\sum_{\{i,j\}\text{ edge}}v_i v_j$ stays equal to one.

Attach to each checked vector a group element $R(v)$. Set $R(e_i)=s_i$. At any other vector, choose a lowering step $i$ and put $R(v)=R(v^{s_i})^{s_i}$. Induction on the sum proves two facts.

1. **All choices agree.** For two lowering choices $i,j$ that are nonadjacent, both orders lower to the same vector, and the switches commute. If adjacent, write $p=b_i(v)>0$ and $q=b_j(v)>0$. The two orders $iji$ and $jij$ decrease the sum by $p,p+q,q$ and $q,p+q,p$ respectively, and give the same vector. The braid reconciles the conjugations. In both cases, if a coordinate outside the pair is positive it stays positive. The next lowering step requires a positive coordinate in the pair too, so neither descent reaches a basis vector prematurely. With support just on the pair, the quadratic form forces $v=e_i+e_j$ with $i,j$ adjacent. Here the braid gives $s_i^{s_j}=s_j^{s_i}$ directly.
2. **A step fixing the vector centralizes its element.** Suppose $b_i(v)=0$. For a basis vector this is commutation off edges. Otherwise choose a lowering $j$. If $i,j$ are nonadjacent, use induction after $j$ and commute the switches. If adjacent, $ji$ lowers twice by $b_j(v)$ and gives a vector with $b_j=0$. Indeed a basis vector cannot be reached after $j$ alone, since $(b_i,b_j)$ there equals $(q,-q)$ for $q=b_j(v)>0$. The only basis vector with $b_i>0$ is $e_i$, with pair $(2,-1)$. Apply induction and use $s_i^{s_js_i}=s_j$.

Thus $R(v^{s_i})=R(v)^{s_i}$ along the word, using the reverse step for an increase. The two sums on paths represent their end swaps, by removing one endpoint at a time. Consequently

$$
s_2^{34567}=R(u)=R(u)^g=R(w)=s_8^{9ab01}.
$$

Conjugating by $76543$ gives $s_2=s_8^{9ab0176543}$. This is exactly the closing swap on the path $3,4,5,6,7,8,9,a,b,0,1$, as the two ends of switch 8 walk out to the two terminal letters. The ring deflates.

Run `python3 -B triangle_certificate.py`. The check uses 57 fourth powers and 2,230 switches. The largest coordinate sum visited is 31. The descending checks involve 2,748 distinct vectors.

[Two trees](TreeMoves.md) gives a second certificate with a shorter table, using the faithful geometric representation of the initial Coxeter group.
