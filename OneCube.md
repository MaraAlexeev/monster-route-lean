# One tensor cube determines inversion

Private, independently reviewed simplification of [ThreeExtensions](ThreeExtensions.md). Use the same strongly rational fixed algebra $U$, the same split prime grid, and the same one-point columns $C_{aj},F_{ab},G_{ab}$ and row convention. Keep the original conformal holomorphic source $V=\bigoplus_j W_{0j}$. Only one further holomorphic extension is needed. This is an alternative to importing the split modular law in [the paper](PaperProof.md), §6.

Explicitly, $p$ is prime and $U$ is strongly rational of charge 24. Its simple modules are indexed without repetitions by the full split grid, with fusion by addition, residues $ij/p$ and positive lowest weights away from the vacuum. Both axes are quiet for the application to reflection. Assume the source $V$ is strongly rational. The algebraic recovery of the labels works without quietness. For each insertion of square weight $k$ put
$$
F_{ab}(v,\tau)=\sum_j\zeta^{bj}C_{aj}(v,\tau),
\qquad G(v,\tau)=\tau^{-k}F(v,-1/\tau),
$$
where $C$ is the ordinary one-point trace with exponent shifted by $-1$ and $\zeta=e^{2\pi i/p}$.

## One support

In $U^{\otimes3}$ use the summands

$$
W_{ai}\otimes W_{aj}\otimes W_{-i-j,a}
\qquad (a,i,j\in\mathbb F_p).
$$

The labels form a subgroup of size $p^3$ in a nonsingular grid of size $p^6$. The weight numerator $ai+aj+(-i-j)a$ vanishes identically. Thus the subgroup is its own perpendicular, including at two. The factors are strongly rational, the product simples are simple currents and every nonidentity product has positive lowest weight, as in §4 of the paper. [EMS, Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=11) gives a strongly rational holomorphic extension $E$. No automorphism interchanging the labels has been used. Swapping the labels of the last factor here simply specifies a list of modules.

Take three independent square-homogeneous tests. On each joint grade only the three separate zero modes contribute to the diagonal trace. For ordinary homogeneous components this follows by separate weight shifts, then by linearity. Square weights add by the tensor conformal vector. Holomorphic inversion applies to both $V$ and $E$, with scalar one by the vacuum at $i$, exactly as in the longer note. On $V$ it gives $G_0=F_0$, where $0=(0,0)$.

Write $D=\mathbb F_p^2$, $\zeta=e(1/p)$ and $K(x,y)=\zeta^{-\det(x,y)}$. Inverting the finite Fourier transform in each factor, the trace on $E$ is $p^{-2}H(F(u),F(v),F(w))$, with

$$
H(f,g,h)=\sum_{x,y\in D} K(x,y) f_x g_x h_y.
$$

Indeed, put $k=-i-j$. For Fourier indices $b,c,d$ the exponent is $-bi-cj-da$. Summing over $i$ at fixed $k$ forces $b=c$ and leaves $bk-da=-\det((a,b),(k,d))$. Inversion preserves $H$ when replacing all three $F$ by the corresponding $G$.

## Recover the labels and their addition

On a disk of spanning tests as in the longer note, take a basis of $F$ columns. The form $H$ has zero radical in each slot since $K$ is an invertible character table. Hence the matching $G$ columns are independent too. They define an invertible $M$ preserving $H$. Testing against the basis in the other slots shows $G=MF$ for every test, so $(Mf)_0=f_0$.

For distinct coordinate vectors $e_x,e_y$ we have $H(e_x,e_y,-)=0$. Thus $H(Me_x,Me_y,-)=0$. Invertibility of $K$ implies that these two columns have disjoint supports. The square invertible matrix $M$ is therefore monomial. Write $(Mf)_{\sigma x}=d_x f_x$. The fixed coordinate gives $\sigma 0=0$ and $d_0=1$. Testing on $e_0,e_0,e_y$ gives $d_y=1$ for **every** $y$. Testing on $e_x,e_x,e_y$ now gives

$$
\det(\sigma x,\sigma y)=\det(x,y).
$$

Nondegeneracy and surjectivity imply additivity by pairing with every $\sigma y$. The prime field makes this linear. In particular there is no cube-root ambiguity at three.

The basis formula makes $M$ holomorphic on the disk, hence constant among finitely many permutations. Continue each equality analytically. With $g=\sigma^{-1}$ we have $G_x=F_{xg}$. The [last calculation](ThreeExtensions.md#which-permutation) now gives $g=S$ by the slash relations and the vacuum limit, using quietness of the source. This proves the claimed normalized matrix.

The [exact finite check](Energy/cube.py) expands the tensor in the opposite direction for primes through 11. It checks both the sign and the factor of $p^2$.

One can also work in the span of pairs $(F,G)$ at each point. The test identities extend by linearity in each argument. Take pairs $(e_x,h_x)$. Testing in the last two slots on $h_y,h_0$ reads off each coefficient of a linear combination of the $h_x$, so they form a basis. As above they have disjoint supports and hence are permuted coordinate vectors with scalar factors. The same tests determine every paired column. This is the version used in the formal argument.

## What this saves

This needs just the original source and one holomorphic tensor cube, including their grade decompositions. The cube has central charge 72. This is a conditional argument for deriving the analytic law without a formal Verlinde theorem. On paper EMS already proves the law. Invoking EMS to justify the availability of the cube makes no claim of an independent proof of the EMS construction. In Lean the first missing construction on this route is still the actual split module theory and extension with the indicated summands. The checked work for the three-support route supplies the analysis after the common permutation has been recovered.
