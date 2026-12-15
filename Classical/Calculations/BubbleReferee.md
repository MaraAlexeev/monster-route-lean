# Pair collisions against the genus-eleven component

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research check. **Pass.** The claimed collision estimate and moving-point calculation hold. A second use of the same graph at a marked singularity strengthens the conclusion. I obtain these lower bounds for the first total order $s$ in the $m$ attachments, assuming the K3 inputs of [Genus18 §3](../Notes/Genus18.md) and [JetReferee §1](JetReferee.md).

| $m$ | 3–5 | 6 | 7 | 8–10 | 11 |
|---|---:|---:|---:|---:|---:|
| $s$ at least | 24 | 24 | 25 | 26 | 25 |

## Original argument

Work with ordered branches. Write $F$ in the untwisted Hodge line, so every nonseparating node parameter divides it twice. Let $b$ index a nonzero initial monomial, $\sum b_i=s$. At a pair collision on $Y$ write $u$ for the new node and $t_l$ for the original nodes. Put $D=\sum_{l\ne i,j}b_l$. The bubble joined twice to $X$ has genus eleven. Smoothing $t_i,t_j$ gives the genus-eleven comparison with $m-1$ attachments. Its first symbol of degree $r$ yields a nonzero marked section with degree $144+r-168$ on a covering K3 pencil. Thus
$$
 F\in (u,t_l\ (l\ne i,j))^{24}.
$$
This persists on the ordered deeper branch by vanishing of the lower symbols. The independent parameters $t_i,t_j$ do not enter the ideal. The $b$ coefficient has order at least $24-D$ in $u$. Ordinary differential frames on $Y$ lose exactly $b_i+b_j$ powers at this collision, giving order at least $24-s$. Moving $k$ with general other marks gives $(20-2m)b_k\ge(m-1)(24-s)$. In particular $m=11$ already forces $s\ge25$.

## Stronger bound by returning to the original graph

For $m\le10$, on the genus-eleven comparison give the distinguished edge $u$ weight **one** and the other $m-2$ edges weight **two**. Take a nonzero monomial of the first weighted symbol. Write $v$ for its $u$ exponent and $A$ for the sum of its other exponents. This symbol is intrinsic since changes of labelled smoothing parameters multiply each one by a unit. On the genus-eleven factor we obtain a nonzero section of $12\lambda+\sum c_l\psi_l-2\Delta_{\rm irr}$ with $\sum c_l=v+A$.

At the bridge carrying the distinguished mark, the genus-eleven component becomes a genus-ten curve and a rational bubble attached twice. The two bridge nodes and the $m-2$ undistinguished edges are exactly the $m$ original attachments after smoothing $u$. Consequently the section just obtained has bridge order at least $s-A-4$. Indeed the original order $s$ is independent of $u$, extraction spends $A$, and removing the nonseparating squares spends four at the bridge.

On a general primitive genus-eleven K3 fix the $m-1$ general marked points downstairs. Their linear system is $\mathbb P^{12-m}$ and the section pulls back to a nonzero polynomial of degree $v+A-24$. Curves singular at the distinguished point form a nonempty codimension-two linear space. Hence
$$
 v+A-24\ge s-A-4,\qquad v+2A\ge s+20.
$$
For clarity, this uses just the marked-node argument of [JetReferee](JetReferee.md). The one double point leaves nine vector dimensions before imposing at most eight other points. The general singular member there is ordinary nodal and otherwise smooth by jet separation and Bertini, and remains so for the general additional points by incidence. The full system misses the bad locus in codimension one by the same incidence count. The degree follows from a general good pencil. At the marked node the universal curve gives the stabilizing map, the two bridge parameters vanish on the linear space, and the line frames agree up to a unit by extension across codimension two. Coverage for nonvanishing comes from varying the K3 and the marks first.

Since this bounds the **minimum weighted degree**, it holds for every term, including at the original deeper graph. The ordinary $b$ coefficient on $Y$ therefore has pair orders at least
$$
 s+20-2D-b_i-b_j=20-s+b_i+b_j.
$$

## Counting conditions on one smooth curve

For $h=11-m\ge2$, general points impose independent jets successively up to exhaustion of a linear series in characteristic zero, by its nonzero Wronskian. Allow negative orders as poles first. They increase $h^0(K_Y^{b_k})$ by exactly their total allowance since $b_k\ge2$. Thus every $k$ satisfies
$$
 (2b_k-1)(10-m)>20(m-1)-(m-2)s+(m-2)b_k .
$$
For $m=10$ use zero on the left and a weak inequality by degree. Even the original estimate with this jet count excludes $m=8,s=23$ since some $b_k=2$ and six dimensions cannot meet seven conditions.

At $m=6,s\le23$ the stronger inequality requires every $b_k\ge4$. At $m=7,s\le24$ it likewise requires every $b_k\ge4$. At $m=8,9,10$ with $s\le25$ the respective caps are $3,2,2$. At $s=25$ their sums are too small, and reducing $s$ by one lowers each cap by at least one. For $m=3,4,5$ use the ordinary covering K3 pencil on $Y$ in genera $8,7,6$ through $m$ base marks, giving degree $s-24$ directly.

The weighted argument stops at ten attachments because at eleven the singular linear space in the marked pencil is generally empty. These are boundary orders only.
