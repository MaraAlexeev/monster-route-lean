# Review of the quadratic frame argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private mathematical review of the proposed argument. I find the proof valid with the normalizations below. The most delicate steps are excluding arbitrary Virasoro output weights and recovering the entire change of parentheses when several channels have the same total dimension. Both admit direct checks. This reviews the proposed theorem and does not certify its hypotheses for any particular ambient theory.

I also checked the argument in [Energy in every direction](HairFrame.md), §§1–4, including the cubic singular relation. The frame sum, boundedness and positivity give the stated Jordan copy, and the unitary weight-one constraint gives the stated upper bound. The conventions below use twice that article's Jordan product. The separate extension argument lies outside this review.

## Scope and a counterexample

Take a unitary VOA of CFT type with $`V_1=0`$ and **central charge 24**. Take a copy of the real symmetric matrix algebra in $`V_2`$, fixed pointwise by the unitary conjugation, with the free oscillator products, sharing the stress tensor. Equivalently for this normalization one can specify preservation of the two-point form in place of the central charge. The generated conformal VOA is the simultaneous even part of the rank-24 Heisenberg VOA, with its given quadratics identified.

The charge qualification matters. Diagonal sums of corresponding quadratics in the tensor square of the even oscillator VOA have exactly the required multiplication and share the stress tensor. The central charge there is 48. Also, a bare abstract real form need not give positive adjunction in its chosen basis. Here the reality condition refers to the actual unitary structure.

Write $`e_i`$ for the model $`\tfrac12 h_i(-1)^2\mathbf1`$ and $`X_{ij}`$ for $`h_i(-1)h_j(-1)\mathbf1`$. Write $`a*b=a_1 b`$. Then $`e_i*e_j=2\delta_{ij}e_i`$, $`\sum e_i=\omega`$, $`e_k*X_{ij}=(\delta_{ki}+\delta_{kj})X_{ij}`$, $`X_{ij}^2=2(e_i+e_j)`$ and $`X_{ij}*X_{jk}=X_{ik}`$ for distinct indices. The invariant form makes the $`e_i`$ orthogonal and perpendicular to all the $`X_{jk}`$ by their eigenvalues. Pair the square relation with either endpoint to obtain equal diagonal norms. Their sum is $`c/2`$, hence $`(e_i,e_i)=1/2`$ and $`(X_{ij},X_{ij})=1`$.

## Frame and discreteness

Skew symmetry gives $`(e_i)_0e_i=T e_i`$. The other singular coefficients follow from the product, $`V_1=0`$ and the norms. These are precisely the charge-one Virasoro relations. Write $`L_i(n)=(e_i)_{n+1}`$. Since all of $`V_2`$ is quasi-primary, reality gives $`L_i(n)^*=L_i(-n)`$. For $`i\ne j`$, the singular products of $`e_i`$ with $`e_j`$ vanish in modes at least one. The remaining term $`L_i(-1)e_j`$ has zero norm by $`[L_i(1),L_i(-1)]=2L_i(0)`$. Positivity kills it. Thus all factors commute. The $`X_{ij}`$ are joint primaries by the same weight and form checks in positive modes.

The generated subalgebra $`W`$ contains the conformal vector and is stable under conjugation. Its normalized invariant bilinear form is nondegenerate by positivity. Any proper ideal is orthogonal to the vacuum and then to all of $`W`$ by invariance, so $`W`$ is simple. The commuting factors decompose $`W`$ algebraically into simple tensor products. Indeed, take joint eigenvectors of all the self-adjoint $`L_i(0)`$ in the least remaining total weight. They are highest vectors. Each cyclic module is simple because any proper submodule misses its top and is orthogonal to its descendants by adjunction. Split orthogonally grade by grade and continue. Every fixed total weight is finite dimensional. In particular the vacuum frame is $`F=L(1,0)^{\otimes24}`$.

The needed fusion statement allows **arbitrary irreducible target**. For square input weights $`r^2,s^2`$, with nonnegative integer labels, the dimension is at most one and can be positive only at $`k^2`$ for $`|r-s|\le k\le r+s`$. Use [Milas, Proposition 3.2, equation (9)](https://arxiv.org/pdf/math/0003225#page=9), ordering the two inputs by skew and taking $`m=2\max(r,s)`$ and $`n=2\min(r,s)`$. The progression runs in steps of two in Milas's labels, as defined on the preceding page. The vacuum input is immediate. Only the upper bound from the singular relation is needed. A fusion table restricted from the outset to discrete targets would leave a gap here. [Abe, Dong and Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7) gives the external product isomorphism on intertwiner spaces as soon as one factor space is finite dimensional, including dimension zero. Iterate it. Projecting any product in $`W`$ to a simple summand gives an ordinary intertwiner because $`F`$ is conformal. Thus the sum of square-labelled summands is closed and contains the generators. It is all of $`W`$.

## The reference fields supply every channel

Set $`L=V_{A_1}^{\otimes24}`$, $`G=SO(3)^{24}`$. Write $`U_a=\bigotimes_i L(1,a_i^2)`$ and $`R_a`$ for the product of spin $`a_i`$ representations. Then


```math
L=\bigoplus_a R_a\otimes U_a,\qquad W=\bigoplus_a M_a\otimes U_a.
```


Here $`M_a`$ is finite dimensional and can be zero. For the first decomposition see [McRae, Example 4.12](https://arxiv.org/pdf/1810.00747#page=28), restricting the weight lattice to the root lattice, hence to even highest labels for $`SU(2)`$. This leaves ordinary VOA products. No cocycle from the odd labels enters.

Every summand $`R_e`$ of $`R_a\otimes R_b`$ occurs nontrivially in multiplication. Fix nonzero vectors of $`U_a,U_b`$ and restrict the field map $`L\otimes L\to L((z))`$ to their multiplicity slots. It is equivariant and injective by [McRae, Lemma 3.4](https://arxiv.org/pdf/1810.00747#page=16) applied to the nonzero field of the simple adjoint module. A copy of $`R_e`$ can land only in the corresponding isotypic part. This also proves existence in the preceding fusion bounds. Choose equivariant projections $`p_{ab}^e`$ with reciprocal equivariant inclusions $`s_{ab}^e`$ and the canonical unit conventions. Normalize the unique intertwiner $`I_{ab}^e`$ by writing that part of $`Y_L`$ as $`p_{ab}^e\otimes I_{ab}^e`$. Write the corresponding part of $`Y_W`$ as $`m_{ab}^e\otimes I_{ab}^e`$.

## Recoupling, including coincident weights

Fix $`a,b,c,d`$. Let $`P_e=p_{ec}^d(p_{ab}^e\otimes1)`$ and $`Q_f=p_{af}^d(1\otimes p_{bc}^f)`$. They are two bases in the same equivariant Hom space. Write $`P_e=\sum_f S_{ef}Q_f`$. Use $`B_e`$ for the corresponding iterate of the normalized Virasoro intertwiners and $`D_f`$ for their product in the other bracketing. Test on **all three module vectors and all restricted dual output vectors**, varying descendants. There is no claim of independence after evaluating on one choice of vectors.

For each such test the two expressions $`\sum_e P_e B_e`$ and $`\sum_f Q_f D_f`$ are expansions of the same rational function by ordinary VOA associativity in $`L`$, with the iterate variable $`z_0=z_1-z_2`$. Taking coordinates in either Hom basis is a finite linear combination of external multiplicity tests. It follows that each separate block has a rational representative and


```math
D_f=\sum_e S_{ef}B_e
```


in common coordinates. This avoids a convergence or associator hypothesis on an ambient category of all Virasoro modules.

The $`B_e`$ are independent as families of tests. Take the simultaneous inner field $`\bigoplus_e I_{ab}^e`$ over the admissible left intermediates. Its coefficient span, allowing both inputs to vary, is stable under $`F`$ by the intertwiner commutator formula. It projects nontrivially to every simple $`U_e`$. These simples are mutually inequivalent even if their total lowest weights coincide. Thus the span is the whole direct sum, since a submodule of a finite sum of pairwise inequivalent simples is a sum of summands. Expand any proposed relation in the iterate region, extract the inner coefficients and use this span. Each scalar in the relation kills its corresponding nonzero outer intertwiner, so all vanish.

Now $`W`$ associativity gives $`\sum_e m_e B_e=\sum_f n_f D_f`$ with $`m_e,n_f`$ the corresponding composite multiplicity maps. Therefore


```math
m_e=\sum_f S_{ef}n_f.
```


No complex conjugation, choice of orthonormal bases or orthogonality of $`S`$ is involved.

## Transfer and the character

Let $`P^e,Q^f`$ be the reverse trees of the chosen inclusions. They are dual to the projection bases under composition to $`\operatorname{End}_G(R_d)=\mathbb C`$. In particular $`Q^f=\sum_e S_{ef}P^e`$. Thus $`\sum_e m_e\otimes P^e=\sum_f n_f\otimes Q^f`$. Evaluating on covectors in the three inputs proves associativity of


```math
A=\bigoplus_a M_a\otimes R_a^\vee,\qquad
 (m\otimes\alpha)(n\otimes\beta)=
 \sum_e m_{ab}^e(m,n)\otimes (s_{ab}^e)^\vee(\alpha\otimes\beta).
```


For commutativity write $`p_{ba}^e\tau=t p_{ab}^e`$. Skew symmetry in $`L`$ gives $`I_{ab}^e(u,z)v=t e^{zT}I_{ba}^e(v,-z)u`$. Skew in $`W`$ then gives $`m_{ba}^e\tau=t m_{ab}^e`$ while $`\tau s_{ba}^e=t^{-1}s_{ab}^e`$. The factors cancel. The vacuum supplies the nonzero unit.

Any maximal quotient of $`A`$ is $`\mathbb C`$. It is a field of at most countable vector-space dimension, whereas a transcendental element $`t`$ would give uncountably many independent $`(t-\lambda)^{-1}`$ by partial fractions. For the resulting character $`\chi`$, define $`\alpha(f_a m)=\chi(m\otimes\alpha)`$. Multiplicativity on all covectors gives


```math
f_a m\otimes f_b n=\sum_e s_{ab}^e f_e(m_{ab}^e(m,n)).
```


Projecting shows that $`\bigoplus f_a\otimes1`$ respects all fields. It fixes the frame and vacuum and is injective by simplicity. No positivity of $`\chi`$ is required.

## Recovering the oscillators over the complex numbers

In $`L`$ each image $`X_{ij}`$ lies in the tensor product of the two three-dimensional current spaces, since it is at joint top weight. In one factor let $`B(u,v)\mathbf1=u_1v`$ and $`[u,v]=u_0v`$. The bracket identifies the exterior square with the current space by the $`\mathfrak{sl}_2`$ structure. The projection of the square product to joint weight $`(1,1)`$ takes the simple pole in each factor. For $`X=\sum C_{ab}u_a\otimes v_b`$ it is


```math
2\sum_{a<c,\ b<d}
 (C_{ab}C_{cd}-C_{ad}C_{cb})[u_a,u_c]\otimes[v_b,v_d].
```


The prescribed square has zero projection. Hence every minor vanishes and $`X`$ has rank one. For $`X=u\otimes v`$ its fourth pole against itself gives $`B(u,u)B(v,v)=1`$, so neither line is isotropic. This step matters because the embedding so far is complex.

For distinct $`i,j,k`$ the product $`X_{ij}*X_{jk}`$ contracts the middle currents by $`B`$ and leaves the two outer vectors. The result $`X_{ik}\ne0`$ forces the line at $`i`$ to agree for edges $`ij`$ and $`ik`$. Thus choose one unit vector $`h_i`$ per vertex. Write $`X_{ij}=t_{ij}h_i\otimes h_j`$. Now $`t_{ij}^2=1`$ and $`t_{ij}t_{jk}=t_{ik}`$, so signs at individual vertices absorb every $`t_{ij}`$. The complex inner group $`PSL_2(\mathbb C)=SO(3,\mathbb C)`$ acts by VOA automorphisms in each lattice factor and carries a unit line to the standard Cartan line. Equivalently, the square relation on each separate axis gives $`2e_i=h_i(-1)^2\mathbf1`$ directly. These are independent Heisenberg currents with the shared conformal vector.

Finally the given quadratics generate all simultaneous even states. The separate translations $`L_i(-1)`$ produce every mixed $`:\!\partial^a h_i\partial^b h_j\!:`$ for $`i\ne j`$. In


```math
:\!h_i\partial^b h_j\!:(z)\,:\!\partial^n h_i h_j\!:(0)
```


choose $`b>m+n`$ and take the pole of order $`b+2-m`$. The $`i`$ contraction alone has pole order at most $`n+2`$ and the double contraction has strictly higher pole order with no fields left. Only the $`j`$ contraction contributes, giving $`(-1)^b(b+1)!/m!`$ times $`:\!\partial^m h_i\partial^n h_i\!:`$. Thus all quadratic derivatives occur. Taking normal products gives every even oscillator monomial by induction on length, since contractions lower length. The reverse containment follows by the simultaneous sign symmetry.

The final identification can also preserve the unitary structure. Choose the standard Heisenberg conjugation sending each positive-OPE unit current to its negative. It fixes all the displayed quadratics. The transported conjugation agrees on these generators, hence everywhere, and the normalized invariant form is unique. This last step concerns the generated subalgebra. Nothing here extends the currents to states of the ambient $`V`$.
