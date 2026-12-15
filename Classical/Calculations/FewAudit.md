# Research check of FewPieces

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

15 December 2026. I find no gap in the count or in the charge bound, conditional on the indicated earlier results. There is a short way to remove the appeal to the independent three-involutions argument in the count.

## The centers lie in one triple

If $p,q$ are orthogonal stresses, then $(L^p_0 q,q)=(p,q^2)=0$ and $L^p_0$ is nonnegative. Thus $L^p_0 q=0$. The zero-energy primary is in the vacuum family for $p$, so its parity fixes $q$. By naturality the parity signs commute on the full VOA. By Tricritical these are the signs of the two associated real Ising centers.

Choose distinct centers $e,f$ if possible. Their signs are distinct by sign injectivity. They commute, so $\tau_e$ fixes $f$, again by injectivity applied to the conjugated sign. In the cited pair table the normalized vectors are $2e,2f$, hence $256\alpha=[e,f]$. Here $256\beta=256$, forcing $[e,f]=32$. The converse peak construction and sign product rule of FourPeaks give the triple $T$ containing $e,f$. Its remaining axis is unique since its sign must be $\tau_e\tau_f$.

**Any other center $g$ belongs to $T$.** Otherwise $e,g$ lie in a second triple through $e$. The distinct-peak angle conclusion of FourPeaks gives $[f,g]=4$. But $f,g$ have distinct commuting signs, forcing $[f,g]=32$. This contradiction needs no independent binary-rank theorem. It only uses the local overlap conclusion of FourPeaks in the absence of Moonshine. The original argument using three independent involutions also works under the cited theorem.

## Counting and cost

For a peak at $e$ with other Ising axes $u,v$, $u+v=(e+5p)/4$ by FourPeaks. Hence $p=(4u+4v-e)/5$ and its triple and center determine it. Distinct triples through a center give distinct peak lines because a fixed line determines the unordered pair. Three is the maximum number of lines by the four-peak criterion.

Two distinct choices of center in the same triple would give inner product $3/5-1/4-1/4+1/32=21/160>0$. For different centers with both triples outside $T$, the cross estimate is
$$
 25[p,q]\ge32-4(8)-4(8)+16(4\cdot4)=224.
$$
The four cross terms include multiplicities. Repeated axes would contribute 256 each and cannot decrease this bound. Thus the triples outside $T$ have one common center. There are at most two of them, as $T$ already uses one of that center's three available lines. This remains true if $T$ itself contributes no family member or contributes one centered elsewhere. With just one center the three-line bound applies directly.

For the final step one needs CommutingRank, including its transport input, and TwoCharges. Independence of the 27 real primary vectors permits adjoining the unit, since it is orthogonal to primary weight two. Their multiplication matrices must commute on the whole table. Among 28 or more pieces, at most one costs $1/2$ and at most three cost $7/10$. Omitting the two charges excluded by TwoCharges, every remaining cost is at least $25/28$. The stated bound is $841/35=24+1/35$. Having fewer cheap pieces only increases it. The input assumptions and existence of such a commuting space remain separate issues.
