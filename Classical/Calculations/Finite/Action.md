# A finite matrix recipe for the Monster

*AI-generated calculation for independent review, 15 December 2026*

The action is explicit. A fresh [50,680-byte first certificate](first.json) adapts the method of Höhn and Seysen, and a new [3,751-byte witness](transports.json) replaces their second transition matrix. The [checker](check_action.py) and [orbit routine](first.py) recover both counts. The local action and centralizer theorem remain substantial inputs.

### The action and its visible subgroups

Start with the binary Golay code, Parker's signed code loop and the Leech lattice. Use [Seysen's generator formulas, §§5–10](https://arxiv.org/pdf/2002.10921) on

$$
 \mathcal B=\mathrm{Sym}^2(\mathbb Q^{24})\oplus\mathbb Q^{98280}
             \oplus(\mathbb Q^{4096}\otimes\mathbb Q^{24}).
$$

The middle coordinates correspond to opposite pairs of shortest Leech vectors. The last sector uses the extraspecial group's representation. In the package notation $d,x,y,p,l$ generate $G=2_+^{1+24}.\mathrm{Co}_1$ and $t$ adds triality $\tau$ of order three. The letters $d,x,y,p,t$ exhibit $2^{2+11+22}.(M_{24}\times S_3)$. Put $M=\langle G,\tau\rangle$. The matrices use signed permutations and scaled Hadamard blocks. They preserve a dyadic product and positive form, fixing the unit line with complement of dimension $196883$. See [Seysen §6](https://arxiv.org/pdf/2203.04223#page=9) and [Höhn–Seysen §2.1](https://arxiv.org/pdf/2508.01037#page=4).

**Small field, exact action.** Let $X$ be the orbit of a short axis $P$. Each $v\in X$ satisfies $v^2=16v$ and $L_v$ has eigenvalues $16,0,4,1/2$ by [Höhn–Seysen Lemma 2.4](https://arxiv.org/pdf/2508.01037#page=7). Distinct axes stay distinct modulo $127$. Otherwise write $w=v+127^e d$ with $e>0$ and $d$ primitive at $127$. Subtract the two equations and divide to obtain $(2L_v-16)d=0$ modulo $127$. The eigenvalues of this operator are $16,-16,-8,-15$, all units. This is impossible. The product coefficients are dyadic by [Seysen §10.1](https://arxiv.org/pdf/2002.10921#page=34). Since $X$ spans by [Höhn–Seysen Theorem 2.7](https://arxiv.org/pdf/2508.01037#page=9), reduction is faithful on this $M$, proving finiteness.

### First count by reversible moves

Write $Q=2_+^{1+24}$, $Z=\langle z\rangle$ its center and $w$ the standard frame class in $Q/Z=\Lambda/2\Lambda$. We use the local facts in [Höhn–Seysen §§2.1, 3.2](https://arxiv.org/pdf/2508.01037#page=19). The frame stabilizer $K=G_w$ has shape $Q.(2^{11}:M_{24})$ with the $2^{11}$ coming from coordinate signs. The local triality relations imply that $K$ permutes the two cosets $\tau G,\tau^{-1}G$ by left multiplication. Indeed an index-two subgroup of $K$ is normalized by $\tau$ and an element of the other half inverts it.

The checker exhibits twelve axes $r_i\in X$ with distinct $G$-invariants $\operatorname{tr}(A_i^2)\bmod127$, where $A_i$ is the symmetric block. Put $O_i=r_iG$. For each $i$ four verified elements fixing $r_i$ generate a subgroup $C_i\le G$. The certificate gives roots $\lambda$ and words $g\in G$ with $\lambda g=w$. Breadth-first traversal of the $\lambda C_i$ on binary vectors proves disjoint coverage of $8\,292\,375$ classes in $wG$. This exhausts that orbit because the plus-type quadratic space has $2^{23}+2^{11}-1$ nonzero singular classes, of which $98280$ are short and $w$ is not. The checker also traverses the $196560$ signed short labels, the first orbit $U=PG$.

For each root verify the two words carrying $r_i g\tau^{\pm1}$ back to listed representatives by elements of $G$. For $\lambda c$ with $c\in C_i$ use $c^{-1}g$ instead, and every other choice differs on the right by $K$. Thus the unordered two destinations are constant throughout each root orbit. This proves closure, so the list covers $X$. The 251 roots cost 502 word checks.

Let $T_{ij}$ count destinations in $O_j$, weighting each sign by the root orbit size. Then

$$
 |O_i||K|T_{ij}=|G|\sum_{e=\pm1}\#\{x\in O_i:x\tau^e\in O_j\}.
$$

Indeed $gK$ is labeled by $wg^{-1}$, and as $g$ varies over $G$ the point $r_i g$ is uniform on $O_i$. Reversing the move gives $|O_i|T_{ij}=|O_j|T_{ji}$. Traversing this connected graph starting at $196560$ recovers all sizes, summing to $97\,239\,461\,142\,009\,186\,000$. The checker compares with [Höhn–Seysen Table 1](https://arxiv.org/pdf/2508.01037#page=16) only after calculating the sizes. Compare their [Appendix D](https://arxiv.org/pdf/2508.01037#page=35).

### Counting ordered pairs

Choose $P,N$ the two short axes over one Leech line, so $(P,N)=0$. Write $Y=(P,N)^M$. For a representative $r_i\in O_i$ count the short partners $u\in U$ with $(u,r_i)\in Y$. If $A_i$ is its symmetric block and $x_i(\ell)$ its middle coordinate, test

$$
 \ell^{\mathsf T}A_i\ell\ \pm\ 32x_i(\ell)=0\pmod {127}
$$

over the $98280$ integral Leech representatives of norm squared 32. Indeed the short axes have blocks $(\ell\ell^{\mathsf T}/16,\pm2e_\ell,0)$. This is a necessary condition and counts both signs. It gives an upper bound even if some modular zeros are spurious.

For the lower bound the witness gives ten pairs of words $a,b$ with $b\in G$, $Pa=P$ and $Nab=r_i$. Each yields $(Pb,r_i)\in Y$. Apply twelve further words in total, each in $G$ and fixing its own $r_i$, to enumerate the short first entries reached from these seeds. All axis equalities lift by the preceding argument. The lower counts match the upper counts term for term. In Table 1 order the rows are

| | 2A | 2B | 4A | 4B | 4C | 6A | 6C | 8B | 6F | 10A | 10B | 12C |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\operatorname{tr}(A_i^2)\bmod127$ |4|64|52|29|24|39|32|87|22|88|118|126|
| $n_i$ |93151|4440|506|63|16|1|3|0|0|1|0|0|

The twelve traces identify the labels by squaring and summing the eigenvalues of $256A_i$ in [Seysen Table 1](https://arxiv.org/pdf/2203.04223#page=14), then dividing by $256^2$. Count $Y\cap(U\times X)$ by either coordinate. By transitivity on $U$,

$$
 |N^{M_P}|=\frac{\sum_i |O_i|\,n_i}{196560}=11\,707\,448\,673\,375 .
$$

This proves the count for the **full** stabilizer. Closure under $\langle G_P,\tau\rangle$ alone would leave its possible larger orbit untested.

### Order and simplicity

The involutions read off from $P,N$ by their $1/2$ eigenspaces multiply to the central involution $z$ of $G$. The pair fixer thus lies in $C_M(z)=G$, an essential [local input, Höhn–Seysen Theorem 2.9](https://arxiv.org/pdf/2508.01037#page=10). Conversely $G_P$ fixes $N$ by the signed short action. Its order is $|G|/196560$, using $|G|=|wG||K|=8\,292\,375\cdot2^{36}\cdot244\,823\,040$ from the [Mathieu group order](https://brauer.maths.qmul.ac.uk/Atlas/spor/M24/). Therefore

$$
 |M|=|X|\cdot|N^{M_P}|\cdot\frac{|G|}{196560}
 =2^{46}3^{20}5^97^6\,11^2 13^3\cdot17\cdot19\cdot23\cdot29\cdot31\cdot41\cdot47\cdot59\cdot71.
$$

For simplicity start with [Höhn–Seysen Lemmas 5.3–5.4 and Theorem 5.6](https://arxiv.org/pdf/2508.01037#page=24). A normal subgroup disjoint from $G$ admits $z$ acting with no nonidentity fixed point. In a finite group the map $u\mapsto uzu^{-1}z$ is then bijective, so $z$ acts by inversion. Triality cycles three such involutions in a four-group. Their product is one, forcing triviality.

If $D\cap G\ne1$ for a normal subgroup $D$, then $D\cap Q\ne1$ since $C_G(Q)=Z$ by faithfulness of $G/Q$ on $Q/Z$. The extraspecial commutator gives $z\in D$, so $z^\tau\in D\cap Q$ projects to $w$. The checker verifies that $wG$ spans all 24 bits. Hence $Q\le D$. An odd cocode element in $Q$ inverts triality, forcing $\tau\in D$ and therefore $y_d=x_d^\tau\in D$ for every Parker loop label $d$. These supply all coordinate signs modulo $Q$.

The last step uses two checked words and simplicity of $M_{24}$. Write $\xi=l_1$ and use hexadecimal labels on $Q/Z$. The word $\xi y_{200}\xi^{-1}$ fixes $w=800000$ and sends $200$ to $800600$, changing the coordinate pair $\{2,3\}$ to $\{0,1\}$. Coordinate signs alone preserve the pair. Thus $D\cap K$ has nontrivial normal image in $M_{24}$, forcing $K\le D$. Finally $\xi y_{400}\xi^{-1}$ sends $w$ to $w\xi=400$, so $\xi\in KD=D$. Since $G=\langle K,\xi\rangle$, this proves $D=M$.

**Replay and scope.** Run the linked Python checker with NumPy and [mmgroup 1.0.8](https://pypi.org/project/mmgroup/1.0.8/). The end-to-end run here took about five seconds. The supplied words were found using Seysen's sample axes and reduction routines. Verification uses only generator actions, Leech coordinates and signed labels. This run recovered both orbit counts. It trusts the package's low-level conventions, the local construction, the centralizer theorem and Mathieu group facts. The separate [maximal-subgroup database](https://arxiv.org/abs/2411.12230) provides many more explicit words.
