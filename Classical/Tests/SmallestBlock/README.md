# What the smallest block detects

**14 December 2026 · Classical research note and proposed tests for human review**

A measurement in 222 dimensions controls a family of much larger measurements.

**Question.** Could a single multiplication table satisfy the pointwise trace laws at the spectrum below? Averages of squared entries discard signs. We use a trace of three multiplication matrices to test which products must agree.

**Conditional result.** Inside a block of dimension 8,613, consider all the symmetric matrices obtained by multiplying by a zero-energy vector. Even after adjoining the identity and every symmetrized product of two of these matrices, their span must miss at least **82,161 independent symmetric matrices**. We exhibit the missing matrices as restrictions of multiplication by vectors of the first positive energy. After compressing these missing matrices to any subspace of codimension 222, at least **64,585** remain independent. Orthogonality is asserted before compression.

This concerns one spectrum. It supplies neither an invariant subspace for the whole algebra nor a Monster automorphism.

## Input and notation

Take the [real weight-two algebra](../../Notes/SharpSign.md#1-statement) with a positive invariant metric and assume the mixed primary traces through four, the fifth with a repeated input, and the [seventh identity](../Traces/Seventh.md#the-identity) on arbitrary primary inputs. At a positive local maximum of the cubic on the unit sphere, rescale the direction to $`e^2=2e`$. On $`E=\{e,\omega\}^\perp`$ use the six energy spaces $`E_j`$ of multiplication by $`e`$. For this conditional calculation assume the dimensions below. The table rounds the energies for display. The charge and five positive energies must each be within $`10^{-20}`$ of their respective centers in [check.py](check.py).

| $`j`$ | $`d_j`$ | $`h_j`$ |
|---|---:|---:|
| 0 | 16,320 | 0 |
| 1 | 106,913 | 0.03734813 |
| 2 | 62,014 | 0.11271189 |
| 3 | 8,613 | 0.41073168 |
| 4 | 2,800 | 0.60453620 |
| 5 | 222 | 0.85756692 |

Take $`c=2(e,e)\simeq0.99990423`$, $`t=c/12`$, $`x=e-c\omega/24`$, $`a=2-2t`$, $`r_j=h_j-t`$. Primary means perpendicular to $`\omega`$. Write $`F_b`$ for primary multiplication and $`R_j(b)`$ for multiplication compressed to $`E_j`$. Put $`X=F_x`$. Its eigenvalue on $`x`$ is $`a`$ and on $`E_j`$ it is $`r_j`$.

Use the following three block conditions as explicit hypotheses.

* Multiplication by $`y\in E_0`$ preserves each positive block and the space $`\mathbb R x+E_0`$ after primary projection.
* $`R_j(v)`$ is traceless for transverse $`v`$.
* For $`y\in E_0`$ and $`v`$ in any positive block, $`\operatorname{tr}(R_j(y)R_j(v))=0`$.

We also assume eleven **pointwise** squared-product identities. For a unit $`v\in E_i`$, let $`w_{jk}(v)`$ be the sum of $`(vb,d)^2`$ over orthonormal basis vectors $`b\in E_j,d\in E_k`$. For $`j\lt k`$ include both orders in $`w_{jk}`$. The first condition and invariance allow only $`(0,i)`$ and the fifteen unordered positive pairs when $`i\gt 0`$. The identities used at $`i=1,3`$ are
```math
\sum_{j\le k} w_{jk}(v)\,P_i(h_j,h_k)=b_i .
```
The functions `column` and `rhs` in [the checker](check.py) define the two eleven-component vectors $`P_i`$ and $`b_i`$. Writing $`s=y+z`$, $`d=(y-z)^2`$, the first nine components are $`1,s,s^2,d,sd,s^2d,d^2,sd^2,d^3`$. The last two are $`(y^3+z^3)/2`$ and $`H_5-(a+r_i)H_4`$, where $`H_k=\sum_{m=0}^k(y-t)^m(z-t)^{k-m}`$. The [seventh variation](../Cubic/Global.md#the-second-variation-of-the-seventh-identity) explains the correction in the last identity. The trace-free block condition makes that correction vanish. This test takes the rows as inputs. Their derivation from VOA axioms and the existence of a table realizing them are separate questions.

## One block determines the five measurements

For $`y,z\in E_0`$ and $`v\in E_i`$ with $`i\gt 0`$, put
```math
A_j(v)(y,z)=\operatorname{tr}(R_j(y)R_j(z)R_j(v)),\qquad 1\le j\le5.
```
This is symmetric in $`y,z`$ by transposition and cyclicity. **If $`R_5(v)=0`$, then all five forms vanish.**

Here is the calculation. Abbreviate $`A_j(v)(y,z)`$ to $`A_j`$ and sum over the five positive blocks. The third, fourth and fifth trace identities with $`y,z,v`$ and zero, one or two copies of $`x`$ give
```math
\sum_j r_j^k A_j=0,\qquad k=0,1,2.
```
Indeed the $`x`$ insertions act by scalars within each positive block. There is no trace on $`\mathbb R x+E_0`$ because $`F_v`$ has zero diagonal block there. Every scalar contraction on the right with a single positive-energy input vanishes. This follows from closure of $`\mathbb R x+E_0`$ under the primary product and orthogonality. The repeated $`x`$ removes the alternating fifth term.

For the fourth equation substitute $`w=x+\alpha y+\beta z+\gamma v`$ in the seventh identity and take the coefficient of $`\alpha\beta\gamma`$. The pure trace contributes $`210\sum r_j^4 A_j`$. In $`\operatorname{tr}(F_w^5 F_{w*w})`$, where $`*`$ is primary multiplication, the constant term of $`w*w`$ gives $`60a\sum r_j^3 A_j`$. Its linear terms give $`40(2r_0+r_i)\sum r_j^3 A_j`$. The quadratic terms pair a zero-energy input with a positive one, or $`x`$ with a positive input. Their traces vanish by the three conclusions above. Multiplying the mixed trace by $`-7/4`$ and dividing by 210 yields
```math
\sum_j \big[r_j^4-(a/2+(2r_0+r_i)/3)r_j^3\big] A_j=0.
```
Set $`L=\sum_{j=1}^5 h_j`$, $`\delta_j=\prod_{1\le k\le5, k\ne j}(h_j-h_k)`$ and $`\sigma_i=L-1-2t-h_i/3`$. In powers of $`h_j`$ the last polynomial starts with $`h_j^4-(1+2t+h_i/3)h_j^3`$. By interpolation the first three equations give $`A_j=(b+h_j d)/\delta_j`$. Using $`\sum h_j^4/\delta_j=1`$ and $`\sum h_j^5/\delta_j=L`$ in the fourth gives $`b=-\sigma_i d`$. Therefore
```math
A_j(v)=\frac{\delta_5}{\delta_j}\frac{h_j-\sigma_i}{h_5-\sigma_i}A_5(v).
```
All five denominators $`h_5-\sigma_i`$ exceed 0.013. The ratio depends on $`i`$. Apply this formula separately on the energy components of a mixed input.

## Counting independent matrices

The map $`R_5`$ on $`E_1`$ takes values in the traceless symmetric matrices of size 222. Their dimension is $`222\cdot223/2-1=24,752`$. Thus $`K=\ker(R_5|_{E_1})`$ has dimension at least $`106,913-24,752=82,161`$.

Let $`Q=R_3(E_0)`$, write $`U\circ V=(UV+VU)/2`$ and put
```math
D=\mathbb R I+Q+\operatorname{span}\{U\circ V : U,V\in Q\}\subseteq\operatorname{Sym}(E_3).
```
For $`v\in K`$, tracelessness, the mixed overlap and the new identity give $`R_3(v)\perp D`$ in the trace inner product. We need injectivity to count these matrices.

Two inequalities from the [eleven individual rows](#input-and-notation) suffice. With Frobenius norm and an orthonormal basis $`b`$ of $`E_1`$, they are
```math
\begin{aligned}
\|R_3(v)\|_F^2 &>12.504\|v\|^2 &&(0\ne v\in E_1),\\
\sum_b\|R_3(b)u\|^2 &<495\|u\|^2 &&(0\ne u\in E_3).
\end{aligned}
```
For a unit input in block $`i`$, group squared entries by unordered output pairs. The permitted pairs are $`(0,i)`$ and the 15 unordered positive pairs. Unequal labels count both orders. The first certificate is a linear combination of the eleven rows bounded above by the indicator of $`(3,3)`$ at each pair. Its required value exceeds 12.504. The second dominates half the indicator of $`(1,3)`$ and has value below 495. The factor one half accounts for both orders. The [checker](check.py) contains all coefficients and verifies the signs by outward rounding.

The first inequality proves injectivity. For the compression claim let $`P`$ project onto a subspace of codimension $`r`$ in $`E_3`$. Take an orthonormal basis $`v_1,\ldots,v_m`$ of the kernel on $`K`$ of $`v\mapsto P R_3(v)P`$. In a basis adapted to the projection, every nonzero entry of $`R_3(v_k)`$ has at least one index in the removed space. Summing over an orthonormal basis $`u`$ of that space gives, for $`m\gt 0`$,
```math
12.504m < \sum_k\|R_3(v_k)\|_F^2
\le 2\sum_{u,k}\|R_3(v_k)u\|^2 <990r.
```
For $`r=222`$ this allows at most 17,576 lost dimensions. In fact no compression removing at most 1,037 coordinates can kill all the matrices.

## A control for the rank argument

Rank and orthogonality alone admit an easy example. Split the 8,613-dimensional block into two spaces of dimensions 13 and 8,600. Place $`Q`$ in the block-diagonal symmetric matrices. Its symmetrized products remain block diagonal. The off-diagonal symmetric matrices then supply $`13\cdot8,600=111,800`$ orthogonal directions, enough for an injective map on all of $`E_1`$, even after prescribing a lower norm bound by rescaling. But removing just 13 coordinates kills that entire image. The compression estimate rules out this explanation. This is a test of the linear algebra alone.

## What would rule out this spectrum?

It would suffice to show $`\dim(D^\perp\cap R_3(E_1))\lt 82161`$ under the same hypotheses. One cannot assume the matrices are generic. The subspace of omitted matrices need not be preserved by the whole multiplication table.

## Checking the arithmetic

Run `python3 -B check.py` in this directory with Python 3.9 or later. The script checks the denominator bounds, the two sets of sixteen polynomial inequalities, their right sides and the dimension bounds by integer interval arithmetic. The algebraic steps above await human review.

The idea to compare the number of measurements after projection came from [Alex Gu’s lattice packing draft](https://zenodo.org/records/25206915). The trace argument uses the hypotheses above. Gu's lattice construction prescribes a symmetry group.

[Return to the research guide](../../Discoveries.md#what-the-averages-miss)
