# A recursion at a rational component

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research follow-up, December 15. For independent review. I use the [genus-eleven K3 pencil](../Notes/Genus18.md), its usual lower-genus versions, and the nine-mark [moving net](NodalNet.md). Take a genus-twenty section $F$ of $12\lambda$ vanishing twice along the nonseparating boundary.

## Claim

Choose a rational component $R$ of any stable graph. Call the number of marked branches at $R$ its degree $d$. Each edge from $R$ to the rest contributes one, each self-loop two. On an ordered deformation chart give the first kind of edge parameter weight one, a self-loop parameter weight two, and the parameters inside the rest weight zero. For $d\ge10$,
$$
                  \operatorname{ord}_{\rm weighted}(F)\ \ge\ d+14 .
$$
In particular at degrees 10 through 13 this rules out the simultaneous coefficient of weight two on every incident edge, with **arbitrary** further degeneration of the complement. Indeed those exponents would cost just $2d$. Smoothing edges wholly outside $R$ reduces the problem to components $X_i$ of genera $h_i$ attached to $R$ at $m_i$ points, plus $l$ self-loops at $R$. Let $k$ be the number of $X_i$. Then
$$
 \sum m_i=d-2l,\qquad \sum h_i=20-d+l+k .
$$

The first nonzero weighted normal symbol splits into monomials with the indicated orders since every ordered node equation changes by a unit. On each flag the exponent of its edge gives the weight of the cotangent line, so a loop exponent occurs twice at $R$. The total of these weights is the weighted order. Lower-order vanishings extend over all further degenerations on the ordered gluing source, by density and the successive normal symbols. If a single component $X_i$ alone is used for a bound, all other edges not on its cut can first be smoothed.

## Base with ten flags

Separating edges have order at least twelve by the low-genus pencil argument. For a smaller side of genus one the minimum is twelve, for two the quadric gives sixteen, for three through nine K3 gives twenty-four, and for ten the genus-nine reduction gives an order above twelve. Thus a bridge among the ten already forces at least $12+9\cdot2$. Otherwise each $m_i\ge2$ and $k\ge1$. Suppose the total is at most 23. For any $i$ the first total order on the $X_i$ cut is at most $23-2(10-m_i)$, since every other flag costs at least two. Its initial symbol would give a section on $X_i$ with total mark weight $s_i$ at most this upper bound and with the nonseparating double zero.

* If $h_i\ge11$, then $m_i+2(h_i-11)\le10$ by the two counting identities and the lower bound of two edges per other component. For $h_i=11$ this is impossible by the K3 pencil. Otherwise cut $h_i-11$ handles successively at the first nonzero orders. The last such order $M\ge2$ dominates the earlier ones and persists on the remaining irreducible boundary. The genus-eleven degree upper bound is
$$
 144+s_i+2(h_i-11)M-84M\le s_i+4(h_i-11)-24\le-1.
$$
* If all $h_i\le10$, then $\sum(h_i-m_i)=k+3l$ gives some $h_i\ge m_i+1\ge3$. For $h_i\le9$ the ordinary K3 pencil with at most $h_i-1$ marks suffices. For ten, $k\ge2$ since $k=1$ would force $h_1\ge11$. Thus $m_i\le8$ and $s_i\le19$, excluded by the moving net.

## Removing one flag

Suppose the assertion holds with $d-1$ flags. Choose a nonzero lowest monomial at $d$ with flag weights $b_a$, of total $s$. Fix the outside data generally and regard its coefficient as a section on the ordered rational moduli space. When any two flags $a,b$ bubble off, let $v$ denote the new edge. The **remaining central component** has $d-1$ flags. Its other flags have total weight $s-b_a-b_b$ in the chosen monomial.

This count also holds if $a$ or $b$ belonged to a loop. A loop with just one endpoint on the bubble becomes an attachment counted once. A loop with both endpoints on the bubble becomes an internal edge of the complement, counted zero times. The induction hypothesis applies before smoothing the new complementary pieces, including when $v$ is a bridge.

The coefficient thus has stable order at least $d-1+14-(s-b_a-b_b)$ at this collision. In ordinary differential frames, losing $b_a+b_b$ powers gives order at least $d+13-s$ at **every** pair collision. Fix all positions except one. A nonzero $b_a$-fold differential on a projective line cannot be regular everywhere when $b_a>0$. Hence $s>d+13$, as claimed. More precisely
$$
 (d-1)(s-d-13)\ge 2b_a
$$
for every flag. This last test alone allows all weights two at $d=14$.

## Limit and next experiment

For a single rational vertex carrying all twenty loops this estimate only gives 54, whereas the desired all-square cost is 80. Thus propagation has **not** reached that coefficient. To improve the slope of the recursion one needs a larger gain in some repeated steps, for example by using orders for simultaneous clusters where the above proof only tests one pair at a time. The result should be checked independently, especially persistence in the loop cases. It concerns the unmarked genus-twenty section.
