# A rank-one even Heisenberg algebra and the missing current

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private independent review

**Verdict.** The recognition argument passes under the stated embedding and unitarity hypotheses. I found two steps that need actual proofs. Projecting the ambient vertex operator requires a power of the variable before applying the rank-one fusion rules. Reading distant poles requires identifying the formal Laurent coefficients with a meromorphic function, including on twisted oscillators. Both steps work. The cleanest variant differentiates once and reads cubic poles. The twisted bottom is exactly one. The character calculation gives the existence of weight-one states. It does not canonically transport a specific missing vector.

Assume a strongly rational unitary holomorphic VOA $`V`$ of charge 24 with $`V_1=0`$. Let $`A=M(1)^+`$ be a PCT-stable copy with the usual conformal splitting. Write $`L=L^A+L^C`$, with commuting Virasoro actions, and assume $`A`$ lies in the commutant of the complementary stress. In particular $`L_n|_A=L_n^A|_A`$ for $`n\geq -1`$. This argument does not produce such an embedding.

## 1. Restriction, projection and the sign

If the embedding hypothesis specifies only commuting stresses and translation agreement on $`A`$, the commutant condition follows in the unitary setting with self-adjoint stresses. Indeed $`L^C_0\geq0`$ by the lowering argument in §4. For $`u\in A`$, translation agreement gives $`0=\|L^C_{-1}u\|^2=\|L^C_1u\|^2+2\langle L^C_0u,u\rangle`$. Thus $`L^C_0u=0`$ and all higher positive modes vanish by energy. For a PCT-stable graded copy the partial stress is fixed by PCT, since it spans $`A_2`$ and has fixed idempotent normalization. Ambient $`V_1=0`$ makes it quasi-primary, giving the requisite adjoints.

The self-adjoint complementary energy $`L_0^C`$ commutes with all $`A`$ modes. Diagonalize it separately on each finite total grade. In a fixed eigenspace with value $`d`$, the internal grading equals the total grading minus $`d`$. It is bounded below and has finite pieces. Orthogonal complements of graded submodules are submodules, since the ambient adjoint formula for an $`A`$ mode uses only $`A`$ modes by PCT stability and agreement of $`L_1`$ and $`L_0`$. At the first occupied grade choose a minimal invariant space for the degree-preserving mode algebra on that grade, including degree-zero products. It generates a simple module. Indeed any proper submodule misses this top, and its orthogonal complement would then contain the generators. Iterating in orthogonal complements exhausts each finite grade. This gives an algebraic sum with one complementary energy per copy, without assuming rationality of $`A`$ or the coset.

By [Abe, Dong and Li, Theorems 3.3 and 4.6](https://arxiv.org/pdf/math/0310425), the possibilities are $`H^\pm=M(1)^\pm`$, nonzero Focks $`M(1,\lambda)`$ modulo sign, and $`T^\pm`$, the even and odd parts of the half-moded module. We use the convention that $`T^+`$ contains the ground vector. Their respective top weights are $`0,1,\lambda^2/2,1/16,9/16`$.

For copies $`M,N,P`$ set $`I(u,x)v=\pi_PY_V(u,x)v`$. This satisfies the $`A`$ Jacobi identity. The two energy commutators give

```math
I(L^A_{-1}u,x)=\partial_x I(u,x)+(d_M+d_N-d_P)x^{-1}I(u,x).
```

Indeed $`[L_0^C,I]=(d_P-d_N)I`$ on the selected inputs. Subtract the internal $`L_0^A`$ commutator from the ambient one. Thus $`x^{d_M+d_N-d_P}I`$ satisfies the derivative identity, retains Jacobi and lower truncation, and is an ordinary intertwiner. The cited fusion table allows an even number of $`T`$ labels in every nonzero triple. Consequently the sign $`s`$ on the $`T`$ copies preserves all products. It fixes the vacuum and the stress, since $`A`$ and the complementary stress are of vacuum $`A`$ type. Its nontriviality will follow from poles.

## 2. Four functions and their convergence

Write $`q=e^{2\pi i\tau}`$, $`t=2\pi i\tau`$. Put $`R_0=\{1,2,\ldots\}`$ and $`R_1=\{1/2,3/2,\ldots\}`$. Define

```math
B_{ab}=q^{a/16}\prod_{r\in R_a}(1-(-1)^b q^r)^{-1}.
```

Each copy with complementary energy $`d`$ carries the factor $`Q=q^{d-1}`$. An $`H^\epsilon`$ contributes $`QB_{00}/2`$ to $`F_{00}`$ and $`\epsilon QB_{01}/2`$ to $`F_{01}`$. A $`T^\epsilon`$ contributes $`QB_{10}/2`$ to $`F_{10}`$ and $`\epsilon QB_{11}/2`$ to $`F_{11}`$. A nonzero Fock contributes its full $`Qq^{\lambda^2/2}B_{00}`$ to $`F_{00}`$. Count each actual copy once. Then $`\sum F_{ab}=Z_V`$ and $`\sum(-1)^a F_{ab}=Z_V(s)`$.

Write $`N`$ for a copy's original total top. The sum of $`R^N`$ over copies is bounded by $`\sum\dim V_N R^N`$ for $`0<R<1`$. Replacing parity projections by full traces lowers the starting weight by at most one. On compact subsets of the upper half-plane this costs a bounded factor and the absolute oscillator products are uniformly bounded. This proves normal convergence even if there are infinitely many momenta or coset energies. Individual pieces can have half-integral powers. Their exponents are locally finite, including after unprojecting.

## 3. What the square brackets mean

Normalize the external Heisenberg current by $`h_1h=\mathbf1`$. In the full rank-one algebra form $`v_k=h[1-k]h`$ using $`Y[h,z]=e^zY(h,e^z-1)`$. Every $`v_k`$ is even, $`v_0=\mathbf1`$, and there are no negative $`k`$ terms. Its square weight is $`k`$. The ambient square $`L[0]`$ on $`A`$ agrees with the internal one, since it involves only $`L_0`$ and positive modes and the central vacuum shift contributes nothing to this coefficient. This does not require the ambient and internal square conformal vectors to coincide. Apply $`o`$ linearly on ordinary weight components. In particular $`v_2=2\omega_A-\mathbf1/12`$.

[Zhu's one-point theorem](https://doi.org/10.1090/S0894-0347-96-00182-8) applies in $`V`$ to every $`v_k`$. The common one-dimensional $`S`$ scalar equals one by evaluating the vacuum character at $`\tau=i`$. Thus for the formal series

```math
G(z,\tau)=\sum_{k\geq 0}Z_V(v_k,\tau)z^{k-2}
```

we have $`G(z/\tau,-1/\tau)=\tau^2G(z,\tau)`$. No two-point modularity theorem with $`h`$ inserted in $`V`$ is available or necessary.

## 4. A direct meromorphic realization

Set

```math
D_0(z)=\frac1{4\sinh^2(z/2)},\qquad
D_1(z)=\cosh(z/2)D_0(z),\qquad
K_{ab}(z,\tau)=\sum_{\ell\in\mathbb Z}(-1)^{b\ell}D_a(z-\ell t).
```

Both $`D_a`$ are even and equal $`\sum_{r\in R_a}r e^{-rz}`$ on $`\Re z>0`$. They decay exponentially as $`|\Re z|`$ grows. The image sums and their derivatives converge normally off the period lattice. At $`z_0=2\pi i m+nt`$ only $`\ell=n`$ is singular. The double coefficient is $`(-1)^{ma+nb}`$.

Here is the crucial local check. Compute inside a full auxiliary oscillator module, ordinary or twisted. For the homogeneous field $`X(h,x)=xY_M(h,x)`$ take the degree-preserving part of $`X(h,x_1)X(h,x_2)`$ at $`x_1=e^zx_2`$. Its local expansion is the degree-preserving part of $`X(Y[h,z]h,x_2)`$. This follows from [Doyon, Lepowsky and Milas, Theorem 4.7, equation (4.16)](https://arxiv.org/pdf/math/0311151) with branch $`s=0`$, also valid at period one. First multiply by the prescribed clearing factor and then cancel $`(e^z-1)^k`$ in Laurent series. In the twisted case choose $`x_1^{1/2}=e^{z/2}x_2^{1/2}`$. Taking degree zero yields precisely the ordinary zero modes of the bracket coefficients. An oscillator parity insertion can be made after this identity. One must keep both intermediate parities.

For an occupation vector the diagonal product equals the contraction $`D_a(z)`$ plus a finite sum $`\sum_r r n_r(e^{-rz}+e^{rz})`$ and the possible scalar $`\lambda^2`$ from the ordinary zero mode. This follows by moving annihilators to the right. The infinite vacuum contraction is summed before expanding at zero. The two constant terms $`-1/12`$ and $`1/24`$ of $`D_0,D_1`$ match $`2L_0^A-1/12`$ on the two oscillator vacua. This checks the twisted correction that naive normal ordering could miss.

In the signed trace the normalized occupation is $`u_r/(1-u_r)`$ for $`u_r=(-1)^bq^r`$. Thus the oscillator kernel is

```math
D_a(z)+\sum_{r\in R_a}r\frac{u_r}{1-u_r}(e^{-rz}+e^{rz})=K_{ab}(z,\tau).
```

Expand geometrically on $`0<\Re z<-\Re t`$ and use evenness for the negative translates. The thermal sum is normally convergent, with all derivatives, near zero. The occupation calculation can first be done at each grade, where only the common vacuum contraction is infinite. This justifies the Laurent matching without any general convergence assertion for two missing fields.

The only extra term in $`G`$ is independent of $`z`$, the sum of $`\lambda^2`$ times the Fock characters. For an immediate proof differentiate formally, eliminating it. The preceding estimates identify the germ

```math
\partial_zG(z,\tau)=\sum_{a,b}F_{ab}(\tau)\partial_zK_{ab}(z,\tau).
```

All interchanges can equivalently be made one Fourier coefficient at a time, followed by the normal convergence bounds above. To keep $`G`$ itself, unitarity bounds $`0\leq\lambda^2/2\leq N`$ since both Virasoro energies are nonnegative. For either commuting action, repeatedly lower a negative-energy eigenvector to a vector killed by all positive modes, which is possible by bounded total grade. Its $`L_{-1}`$ norm identity contradicts negativity. A factor $`N`$ is harmless on a slightly smaller $`q`$ disk.

## 5. Reading the coefficients and recovering the orbifold

By analytic continuation the differentiated identity transforms with weight three on the entire punctured plane. Its cubic coefficient at $`2\pi i(m+n\tau)`$ is

```math
-2\sum_{a,b}(-1)^{ma+nb} F_{ab}(\tau).
```

Speak of coefficients at possible poles, since cancellation is allowed. Dividing the argument by $`\tau`$ gives indices $`(n,-m)`$ for $`-1/\tau`$. The cubic scale cancels the weight-three factor. Inverting the four parity sums gives $`F_{ab}(-1/\tau)=F_{ba}(\tau)`$.

The vacuum contributes $`1/2`$ to $`[q^{-1}]F_{01}`$. A negative contribution would require an $`H^-`$ copy with original top one, excluded. Hence $`F_{10}\ne0`$, and $`s`$ has order exactly two. The transformed twining series is

```math
Z_V(s,-1/\tau)=F_{00}-F_{01}+F_{10}-F_{11}.
```

This is the sum of full positive characters obtained by swapping both pairs of parities while keeping $`d`$ and the nonzero Focks. The changes in total top are $`+1,-1,+1/2,-1/2`$ on $`H^+,H^-,T^+,T^-`$ respectively. Apart from the unique vacuum copy, every original top is at least two. The minimum after replacement is exactly one. Its multiplicity is one plus the number of $`H^-`$ copies originally starting at two.

[Dong, Li and Mason, §10](https://arxiv.org/pdf/q-alg/9703016) give proportionality by a nonzero constant to the unique twisted character, also stated in [Möller, equation (1)](https://arxiv.org/pdf/1803.03702). This already proves strict positivity and type zero. The normalized equality follows as well from [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142). Equality of these scalar series alone supplies no branching isomorphism for the actual twisted space.

By the same cyclic orbifold theorem and its inverse construction after Theorem 5.16, $`W=V^s\oplus V(s)_{\mathbb Z}`$ is strongly rational holomorphic and its dual sign recovers $`V`$ by orbifolding. All of $`W_1`$ is dual-odd and $`W_1\ne0`$. Thus its Lie bracket lands in the zero fixed weight-one space. [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005) gives $`W=V_\Lambda`$ for the Leech lattice. In particular there must have been precisely 23 copies of $`H^-`$ starting at two, a consistency check using normalized equality.

The dual involution acts as minus identity on the full Heisenberg space. Composing with the standard inversion lift fixes that space pointwise, hence scales each momentum line by a lattice character by multiplication of the leading exponentials. Every such complex character has a square root and inversion inverts characters. Conjugating by a square root therefore removes the discrepancy. The inverse orbifold is the Frenkel–Lepowsky–Meurman Moonshine construction, also described in [the Leech orbifold literature](https://arxiv.org/pdf/1705.09022).

The conclusion is a VOA isomorphism under the stated hypothesis. It supplies neither the initial rank-one embedding for arbitrary quiet $`V`$ nor a distinguished extension of the chosen copy by a specified current.
