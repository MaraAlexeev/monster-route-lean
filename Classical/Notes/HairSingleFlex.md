# One moving stress tensor gives an even free boson

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private proposed proof. The main point to check independently is the separation of the two coordinates in §3. Everything there takes place in ordinary rational four-point functions. The complementary Virasoro theory need not be rational.

**Claim.** Let $`V`$ be a unitary VOA of CFT type with $`V_1=0`$. If a real charge-one Virasoro vector $`e`$ in $`V_2`$ is a limit of other real Virasoro vectors in $`V_2`$, then $`V`$ contains a PCT-compatible rank-one $`M(1)^+`$ with stress tensor **that very $`e`$**. The other charges can be left unspecified. Neither holomorphicity nor total charge 24 enters.

Here real means fixed by PCT. Use the full product $`ab=a_1b`$ in weight two. It is commutative with invariant positive form on real points. Put $`f=\omega-e`$. The two Virasoro algebras commute, by the usual complementary-vector calculation using $`V_1=0`$. Both have nonnegative energy by adjunction on the finite ambient grades. At energy zero the corresponding translation kills the vector by the norm identity. Each algebra decomposes orthogonally into simple highest-weight modules by taking lowest remaining ambient grades. All these choices can be made real.

## 1. What an arc gives, even at its singular endpoint

Real Virasoro vectors satisfy $`aa=2a`$, which conversely suffices by skew symmetry and $`V_1=0`$. Semialgebraic curve selection gives an analytic arc


```math
a(t)=e+t^k u(t),\qquad u(0)=v,\quad \|v\|=1.
```


Rescale the parameter for the last normalization. Write $`E=e_1`$ and $`P`$ for its orthogonal eigenprojection at one. Then


```math
2(E-1)u=-t^k u^2,\qquad Pu^2=0.
```


Thus $`Pv=v`$ and $`Pv^2=0`$. The bidegree of $`v`$ is $`(1,1)`$. Positive modes kill it in each factor by absence of weight one and the two lower energy bounds.

The $`e`$-Virasoro fusion of two primary weight-one inputs has possible highest weights $`0,1,4`$, with each allowed three-point coupling determined by its top coefficient. We justify the use of this rule with spectator multiplicities in §3. At total degree two the $`e`$-weight two channel consists here only of the descendant $`e`$ of the vacuum. A descendant of a weight-one top at that degree would require $`V_1`$. Invariance gives $`(v^2,e)=1`$, and $`\|e\|^2=1/2`$. Therefore


```math
v^2=2e+b,\qquad b\text{ of bidegree }(0,2).
```

In fact $`\|b\|^2=2`$. For an ordinary arc with $`k=1`$ this is just third-order solvability. To include all $`k`$, set $`p=Pu`$, $`q=u-p`$. Inverting $`E-1`$ on the complement gives


```math
q=t^k(-e+b/2)+O(t^{k+1}).
```


Now $`Pp^2=O(t^k)`$ since $`Pu^2=0`$. The cubic $`(p,p^2)`$ starts at zero and its derivative $`3(p',Pp^2)`$ is $`O(t^k)`$. Hence $`(p,p^2)=O(t^{k+1})`$. Take the coefficient of $`t^k`$ in


```math
0=(p,u^2)=(p,p^2)+2(p^2,q)+(p,q^2).
```


It gives $`(2e+b,-e+b/2)=0`$, as required.

## 2. The local identity

In fact one can stop assuming motion here. Take any real unit primary $`v`$ of bidegree $`(1,1)`$ satisfying $`Pv^2=0`$. Write $`J`$ for the orthogonal projection of $`v_{-1}v`$ onto the $`e`$-primary vectors of bidegree $`(4,0)`$. We will prove


```math
\boxed{\quad \|b\|^2=\frac23+2\|J\|^2.\quad}                 \tag{1}
```


In particular $`\|b\|^2>2/3`$ is a sufficient local test. For the arc, $`\|J\|^2=2/3`$.

## 3. Separate the coordinates by derivatives

Use the insertion order $`\infty,1,y,0`$, with $`v`$ in every slot. Write $`D=L^e_{-1}`$. Define the rational functions


```math
R_r(y)=\langle v,Y(v,1)Y(D^r v,y)v\rangle
```


using the normalized invariant bilinear form. Their poles in the finite plane lie only at 0 and 1. We claim there is a rational function


```math
F(x,y)=\sum_{s=0}^2 F_s(x) G_s(y),\qquad
       (\partial_x^r F)(y,y)=R_r(y)\quad(r\ge 0).                  \tag{2}
```


Here $`F_s`$ is the central-charge-one Virasoro four-point block for four external weights one and intermediate weight $`h=s^2`$, normalized to start with $`x^{h-2}`$ with leading coefficient one. We need the following facts, including the exact normalization of $`G_s`$.

**The three blocks are rational.** In the rank-one root lattice VOA $`V_{A_1}`$ take three currents $`j_i`$ with $`j_i(1)j_k=\delta_{ik}\mathbf1`$. The $`SO(3)`$ multiplicity spaces of $`L(1,s^2)`$ are the spin-$`s`$ representations. The pair of currents decomposes into the scalar, antisymmetric and symmetric traceless tensors, each once. Projecting the two inner current indices onto one of these spaces thus isolates the indicated Virasoro block, up to a nonzero constant for a suitable choice of outer currents. The three top couplings are nonzero by the current double pole, the Lie bracket and the product of two equal positive root exponentials with leading state of weight four. Pair against duals for the two outer currents. This realizes each block by rational functions with poles only at collisions. Their distinct leading powers make them independent. In particular


```math
F_0(x)=\frac19\sum_{i,j=1}^3
      \langle j_i(\infty)j_i(1)j_j(x)j_j(0)\rangle,               \tag{3}
```


where currents at infinity use the limit with the usual positive coordinate power $`z^2`$. Indeed contraction traces out just the scalar channel, with leading term $`x^{-2}`$.

**Spectator multiplicities.** Choose a real orthonormal basis of $`e`$-highest vectors $`w`$ in simultaneous bidegrees $`(h,d)`$, so that the copies they generate are orthogonal. Project the inner vertex operation on two copies of the module generated by $`v`$ onto the copy generated by $`w`$. As an operation on those $`e`$-modules it is $`y^{d-2}`$ times a Virasoro intertwiner. To see this, the Jacobi identity against the Virasoro subalgebra survives the projection. Multiplication by the scalar monomial preserves it. For $`e`$-homogeneous inputs $`a,b`$ with fixed complementary weights one, projection to $`e`$-weight $`H`$ has power


```math
H-\mathrm{wt}_e(a)-\mathrm{wt}_e(b)+d-2
```


by ambient grading. Removing $`y^{d-2}`$ gives exactly the $`e`$-grading identity. Comparing with the commutator of $`E`$ yields the $`D`$-derivative identity for the stripped operation. Lower truncation is immediate. The same argument works on the outer leg with the corresponding spectator shift, evaluated at one.

Thus the ordinary fusion bound applies. For this special case the null relation $`(L_{-1}^3-4L_{-2}L_{-1}+2L_{-3})v=0`$ in the first factor gives $`(a+1)(a^2-4)=0`$ on the highest coefficient of exponent $`a=h-2`$. The Virasoro Ward recursion determines everything from this coefficient. See also the fusion rule in [Carpi, Gaudio and Giorgetti, (17)](https://arxiv.org/pdf/2609.00347#page=33). In particular only the three designated intermediate weights occur. For a surviving channel $`d`$ is an integer.

Let $`c_w`$ be the coefficient at $`w`$ in $`Y(v,y)v`$ after suppressing its power of $`y`$. It is real. The top coefficient of the outer leg is the **same** since $`v`$ is real, ambient quasi-primary of even weight two and the insertion is at one. Resolving the intermediate space copy by copy now gives, as formal Laurent series at zero,


```math
R_r(y)=\sum_{s=0}^2 F_s^{(r)}(y) G_s(y),\qquad
 G_s(y)=\sum_{w:\ h=s^2}c_w^2 y^{d-2}.                           \tag{4}
```


Indeed inserting $`D^r v`$ differentiates the stripped inner intertwiner alone. Sewing within that one intermediate copy is exactly the normalized block times the two top coefficients. Per ambient coefficient the sum is finite. There is no convergence assumption on spectator blocks.

**No spurious poles.** Taking $`r=0,1,2`$ in (4) expresses $`G_s`$ as rational functions, since the Wronskian is nonzero already in its leading term. All the other identities now hold rationally too. At any $`y_0\ne 0,1`$ in the finite plane, a pole of maximal order among the $`G_s`$ would give a nonzero constant combination of the $`F_s`$ whose derivatives of **all** orders vanish at $`y_0`$, by the leading pole in (4). This contradicts independence. This argument avoids even a check of the ordinary points of the null-vector differential equation.

**Crossing in both coordinates.** We have


```math
F(x,y)=F(1-x,1-y)=x^{-2}y^{-2} F(1/x,1/y).                       \tag{5}
```


Here is a way to verify this without choosing any recoupling conventions. The Taylor series in $`t=x-y`$ in (2) is the ordinary four-point function with $`\exp(tD)v`$ at the moving slot, coefficientwise. Reflection $`z\mapsto1-z`$ sends $`t`$ to $`-t`$ by covariance, exchanging the equal external insertions at zero and one. Inversion exchanges zero and infinity, fixing the remaining outer insertion at one. All three outer states are ambient primaries of weight two, so there is no sign. At the moving insertion the inversion law is


```math
e^{yL_1}(-y^{-2})^{L_0} e^{tD}v
     =x^{-2}y^{-2} e^{(1/x-1/y)D}v.
```


This follows from the two commuting Möbius triples. In the first use
$`e^{aL_1^e}e^{bD}v=(1-ab)^{-2} e^{bD/(1-ab)}v`$ and in the second use primarity. The two minus signs cancel. Thus both equalities in (5) hold in their Taylor series on the diagonal and hence rationally.

## 4. Read off the two coefficients

At $`y=0`$ the double pole of $`F`$ has coefficient


```math
A(x)=F_0(x)+\|J\|^2F_2(x).
```


Indeed $`d=0`$ in (4) can only give the vacuum, a missing weight-one state, or the specified pure weight-four projection. The simple pole is zero. At $`d=1`$ the three possibilities are absent as follows.

* For $`s=0`$ this would be an ambient current.
* For $`s=1`$ this would come from $`Pv^2`$.
* For $`s=2`$ the top $`w`$ has total degree five. It is killed by the positive modes in the $`f`$ factor too. In particular $`L^f_1w=0`$ by transposing against translation on energy zero. Hence $`L_1 w=0`$. Pair skew symmetry $`Y(v,y)v=e^{yL_{-1}}Y(v,-y)v`$ with $`w`$. The required power is odd, so its coefficient vanishes.

By (5) the other finite pole in $`y`$ has principal part $`A(1-x)/(1-y)^2`$. The limit at infinity is $`x^{-2}A(1/x)`$. Rationality and the absence of other poles give the whole answer


```math
F(x,y)=\frac{A(x)}{y^2}+\frac{A(1-x)}{(1-y)^2}
                          +x^{-2}A(1/x).                           \tag{6}
```

Compare $`x^{-2}y^0`$. On the left only $`G_0`$ contributes, giving $`\|b\|^2`$ by (4). On the right the two crossed vacuum terms contribute $`1/3`$ apiece. In (3) their double contractions require $`i=j`$, giving three instead of nine choices. Consequently


```math
\|b\|^2=2/3+C\|J\|^2
```


for a universal constant $`C`$. **This already proves nonvanishing on an arc**, with no evaluation of $`C`$.

To determine $`C`$, use the simultaneous sign invariants of two independent unit free bosons $`h,k`$, with $`e`$ the stress of $`h`$ and $`v=h(-1)k(-1)\mathbf1`$. This is unitary, has no currents and gives $`b=k(-1)^2\mathbf1`$ of squared norm two. The $`f`$-vacuum part of $`v_{-1}v`$ is $`h(-3)h(-1)\mathbf1`$. In degree four the even rank-one space has dimension three and the vacuum descendants span two dimensions. The orthogonal primary is proportional to


```math
\big(h(-1)^4-2h(-3)h(-1)+\tfrac32 h(-2)^2\big)\mathbf1,
```


as checked by $`L_1^e,L_2^e`$. Its squared norm is 54 and pairing with the displayed vacuum part is $`-6`$. Thus $`\|J\|^2=36/54=2/3`$ and $`C=2`$. This proves (1).

## 5. One pure primary suffices, with the given conjugation

The complementary energy-zero space is a unitary subalgebra with conformal vector $`e`$. Indeed $`D_f`$ and all higher nonnegative Virasoro modes of $`f`$ vanish there, so the fields commute with that Virasoro algebra, and the ambient translation and Möbius operations restrict to those of $`e`$. Generate $`U`$ there by $`e`$ and the nonzero real $`J`$. It is simple by unitarity and CFT type. It decomposes only into $`L(1,s^2)`$ for nonnegative integers $`s`$. One may apply the discrete fusion rule successively to generator modes, using orthogonal projections to irreducible copies as above. No restriction on the spectrum of all of $`V`$ is needed.

[Carpi, Gaudio and Giorgetti, Theorem 5.6](https://arxiv.org/pdf/2609.00347#page=35) identifies $`U`$ with $`V_{A_1}^H`$ for a compact subgroup, conjugated into the standard $`SO(3)`$. This discrete theorem is unconditional in their preprint. Neither the later spectrum condition nor the rationality of the icosahedral orbifold is required. The fixed algebra has its standard unitary structure. By [Carpi, Kawahigashi, Longo and Weiner, Proposition 5.19](https://arxiv.org/pdf/1503.01260#page=40) we may adjust the identification to intertwine the normalized unitary structures, hence PCT.

The multiplicity of the weight-four primary in the root lattice theory is the spin-two representation. Therefore $`H`$ fixes a nonzero real traceless symmetric matrix, taking a real or imaginary part in the standard real model if necessary. It preserves a simple eigenline. Even if all eigenvalues differ this gives a line, so there is no need to prove uniaxiality of the specific matrix. The stabilizer of the line is the torus normalizer. Its fixed algebra in the root lattice is the PCT-stable even free boson, by torus charge zero followed by inversion. This subalgebra of $`V_{A_1}^H`$ pulls back to precisely the required inclusion with stress $`e`$.

## 6. Sharpness of the local threshold

Take diagonal $`SO(3)`$ invariants in $`V_{A_1}\otimes M(3)`$, where $`M(3)`$ has three free currents $`k_i`$ rotated in the standard way. This is a unitary CFT-type example with no currents. Let $`e`$ be the first stress tensor and


```math
v=3^{-1/2}\sum_{i=1}^3 j_i\otimes k_i.
```


Choose orthonormal current coordinates negated by PCT, so $`v`$ is real. It has norm one and bidegree $`(1,1)`$. The free currents have only scalar double poles, and the diagonal root currents satisfy $`j_i(-1)^2\mathbf1=2e`$ by rotation from a Cartan current. Thus $`v^2=2e+(2/3)f`$ where $`f`$ is the rank-three stress. This satisfies both the tangent equation and the second-order obstruction $`Pv^2=0`$, with $`\|b\|^2=2/3`$. But the complementary vacuum space is precisely $`V_{A_1}^{SO(3)}=L(1,0)`$, so there is no even free boson with stress $`e`$. The third-order condition from motion has real content. This example makes no holomorphicity claim.

The argument proves a local implication. It supplies no reason by itself why a moving charge-one vector has to exist.
