# The thermal trace estimates

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private review of [§§1–2](HairBeyondCurrents.md).** Both estimates pass under the stated hypotheses. The factor in the scaled anomaly is exactly $`-t/(2\pi)`$ inside the common phase. The primary used for the rank bound even has an explicit commutator polynomial, positive on the whole positive real axis. This check stops at the half bound and the singular value estimate.

## Conventions and the two traces

Use $`Y[b,z]=Y(e^{zL_0}b,e^z-1)`$, square conformal vector $`\omega-c_V\mathbf1/24`$, and $`o`$ extended linearly from ordinary weights. Write $`F_b(\tau)`$ and $`F_{b,c}(\tau)`$ for the traces of $`o(b)`$ and $`o(b)o(c)`$ divided by the vacuum character, with the same factor $`q^{L_0-c_V/24}`$ in every trace. Here $`c_V`$ is the central charge. We only divide on the positive imaginary axis.

The needed references in [Zhu](https://doi.org/10.1090/S0894-0347-96-00182-8) are (4.2.15), Proposition 4.3.5, Theorem 4.4.1 and Theorem 5.3.2 **with the note immediately following it** on square-homogeneous states. Rationality and $`C_2`$-cofiniteness hold by hypothesis. Unitarity supplies the spanning by Virasoro descendants used in Zhu’s original treatment. In each grade the orthogonal complement of the descendants from lower grades is killed by every positive Virasoro mode. Induct on the grade.

For square weights $`r,s`$, put $`d=r+s`$. Holomorphicity makes the modular multiplier common to all insertions, so

```math
F_b(-1/\tau)=\tau^r F_b(\tau).
```

Zhu’s formal recursion and one-point convergence give absolute convergence of the graded product trace throughout $`|q|<1`$ after removing the common vacuum power. In our convention the recursion reads

```math
F_{b,c}=F_{b[-1]c}-\sum_{m\ge1}G^*_{2m}F_{b[2m-1]c}.
```

The sum is finite. Changing Zhu’s coordinate from $`2\pi i z`$ to $`z`$ puts $`(2\pi i)^{-2m}`$ in $`G^*_{2m}`$ relative to the lattice Eisenstein series. In particular $`G^*_2=-E_2/12`$, where $`E_2=1-24\sum_{n\ge1}\sigma_1(n)q^n`$. The weight-two law is

```math
G^*_2(-1/\tau)=\tau^2G^*_2(\tau)-\tau/(2\pi i).
```

All higher terms transform homogeneously. Since the corresponding insertions have weights $`d-2m`$, substitution at $`\tau=it`$ gives exactly

```math
t^d F_{b,c}(it)=i^{-d}
\left(F_{b,c}(i/t)-\frac{t}{2\pi}F_{b[1]c}(i/t)\right).
```

At $`i/t`$ each normalized trace is its grade-zero value plus $`O(e^{-2\pi/t})`$. On the one-dimensional vacuum space $`o(b)`$ acts by the ordinary vacuum coordinate $`b_\emptyset`$. Thus the leading limits of $`t^r F_b(it)`$ and $`t^d F_{b,c}(it)`$ are $`i^{-r}b_\emptyset`$ and $`i^{-d}b_\emptyset c_\emptyset`$. The sign also checks against $`b=c=\omega-c_V\mathbf1/24`$. One gets the positive leading variance $`t^4\operatorname{Var}(L_0)=c_V t/(24\pi)+O(e^{-2\pi/t})`$, in agreement with differentiation of the character.

## Ordinary modes and positivity

The triangular formula $`L[0]=L_0+\sum_{j>0}d_j L_j`$ identifies the top square component $`a^{[h]}`$ of $`a\in V_h`$ as the unique square weight $`h`$ lift with ordinary top $`a`$. All other components have weights below $`h`$. Hence $`\lambda(a)=i^{-h}(a^{[h]})_\emptyset`$, and both scaled trace estimates extend to ordinary weights with error $`O(t)`$. Since $`W`$ is Virasoro stable and has zero vacuum space, $`\lambda(W_h)=0`$.

Write $`\theta`$ for PCT. Coefficient extraction in [Dong–Lin, Definition 2.2](https://arxiv.org/pdf/1308.2361#page=3) gives

```math
(a_{h-1+D})^*=(-1)^h
\sum_{r=0}^h \frac{(L_1^r\theta a)_{h-r-1-D}}{r!}.
```

At $`D=0`$, putting $`T=t^h o(a)`$, the two-trace estimate therefore gives $`\langle T^*T\rangle-\langle T^*\rangle\langle T\rangle=O(t)`$. Conjugacy of the means holds grade by grade. Adding $`|\langle T\rangle-\lambda(a)|^2`$ proves (1).

For $`D=pN`$, adjunction gives opposite moving modes with extra factors $`t^r`$. In the mode commutator the $`\ell`$th state has weight $`h+g-1-\ell`$, and the resulting index is that weight minus one plus the sum of the two shifts in the mode labels. This proves (2) and its opposite version. The coefficient $`t^\ell\binom{h-1+pN}{\ell}`$ differs from $`(p\delta)^\ell/\ell!`$ by $`O(t)`$ at fixed $`\delta,p`$. Hence (1) gives (3), including its $`O_2(\sqrt t)`$ rate.

To justify cycling, let $`B`$ lower by a positive integer $`D`$, taking either the moving mode or its adjoint. The raw trace series satisfy

```math
\operatorname{Tr}(q^{L_0} B^*B)=q^D\operatorname{Tr}(q^{L_0} BB^*).
```

This is formal by equality of rectangular matrix traces. The commutator series converges absolutely by finite reduction to one-point traces at each frozen shift. Dividing by $`1-q^D`$ proves convergence of both positive series. Subsequently (3) and adjunction bound the normalized commutator mean, while $`1-q^D\to1-e^{-2\pi|p|\delta}>0`$. Thus both moving second moments stay bounded for fixed $`\delta>0`$. No uniform operator bound or interchange of limits enters.

## Exact primary check and rank

Normalize the vacuum to norm one. PCT is antiunitary since the conjugated pullback form satisfies the same adjunction and normalization, which determine every pairing by moving $`a_{-1}`$ off $`a=a_{-1}\mathbf1`$. Thus $`\theta W=W`$. Likewise $`U`$ preserves $`W`$ since the displayed adjoints of its modes are sums of its modes. In particular the first occupied grade of $`W`$ consists of primaries of some weight $`h>0`$. Take a unit real vector there for $`\theta`$ and multiply by $`i`$ for odd $`h`$, obtaining $`\theta x=(-1)^h x`$. Then $`x_{h-1+D}^*=x_{h-1-D}`$ and $`x_{2h-1}x=\mathbf1`$ by pairing with the vacuum. In particular this choice fixes the sign even for odd $`h`$.

The primary $`x`$ also has square weight $`h`$. For $`0\le\ell<2h`$, $`x[\ell]x`$ has square weight $`2h-1-\ell`$ and agrees with $`x_\ell x`$ modulo lower ordinary grades by expansion at zero. It is therefore the required lift. The ordinary vacuum coefficient of $`Y[x,z]x`$ is $`e^{hz}/(e^z-1)^{2h}`$. Summing the residues and changing variable to $`u=e^z-1`$ gives

```math
\begin{aligned}
P_{xx}(X)
&=i^{1-2h}\operatorname{Res}_{z=0}
\frac{e^{(h+iX)z}}{(e^z-1)^{2h}}\,dz\\
&=i^{1-2h}\binom{h-1+iX}{2h-1}
=\frac{X\prod_{j=1}^{h-1}(X^2+j^2)}{(2h-1)!}.
\end{aligned}
```

For $`p>0`$ let $`C=A_{-p}(x)`$ and $`P=P_{xx}(p\delta)>0`$. Grade by grade $`C^*C\ge[C^*,C]`$. By (3) the thermal fraction of commutator eigenvalues below $`P/2`$ is at most $`4\|[C^*,C]-PI\|_2^2/P^2=O_\delta(t)`$. Intersect the good spectral space with $`U`$ in each grade. The lost codimension is at most the bad count, and $`C`$ is bounded below there by $`\sqrt{P/2}`$. Skew symmetry puts $`CU`$ in $`W`$. Summing image dimensions with the shifted weights yields

```math
\chi_W/\chi_V\ \ge\ q^{pN}\big(\chi_U/\chi_V-O_\delta(t)\big).
```

Consequently the hot limsup of $`\chi_U/\chi_V`$ is at most $`(1+e^{-2\pi p\delta})^{-1}`$ for each fixed $`\delta>0`$. Taking $`\delta\downarrow0`$ gives the claimed half bound.
