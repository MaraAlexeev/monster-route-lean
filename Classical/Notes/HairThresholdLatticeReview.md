# What the first transverse shell determines

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** In the FLM model the shell determines the Leech lattice with its marked line up to isometry. There are exactly two answers in fixed coordinates. They agree on every momentum visible through spectator energy $`5/4`$ and share **no complete frame** in those coordinates. Nevertheless three shell momenta already give a common norm-eight vector. On either completion its triality sends exactly half of the 552 threshold states into the twisted sector.

The data needed to *see* the configuration are available at total weight two, including some three-point measurements. Merely counting the states at the selected stress does not measure their directions.

## The finite measurement

Use the [sparse line](HairSparseLine.md) with generator $`u`$, $`u^2=6`$, unit vector $`a=u/\sqrt6`$ and stress $`e`$. Subscripts on states denote VOA modes. At weight two let $`W(h)`$ be the $`e_1`$ eigenspace with eigenvalue $`h`$. Its spectator energy is $`2-h`$.

Reducing a momentum modulo $`\mathbb Zu`$ leaves longitudinal squared length at most $`3/2`$. Equality in the off-line transverse bound $`5/2`$ therefore requires a reduced vector of norm four with $`|(u,q)|=3`$. Choose the representative of each inversion pair with positive pairing. Write


```math
q(v)=u/2+v,\qquad v\perp u,\qquad v^2=5/2.
```


The partner $`u-q(v)=q(-v)`$ is a different inversion pair. For different projected lines both $`v+w`$ and $`v-w`$ are lattice vectors of norm at least four. Evenness forces $`|(v,w)|=1/2`$. The two signs of the 276 lines give 552 states. See [Cohn and Kumar, Table 1 and p. 103](https://arxiv.org/pdf/math/0607446#page=5) for this precise Leech construction.

One can check the count using just moments. On the norm-four shell let $`m=(u,q)`$. Then $`|m|\le3`$ by the minimum applied to $`q\mp u`$. The sums of $`m^2,m^4,m^6`$ over 196560 vectors are respectively $`196560,544320,2332800`$. These are spherical averages times the shell size. The harmonic theta series of degrees $`2,4,6`$ vanish since their weights are below 24 and their cusp orders at least two. Solving gives $`552`$ vectors with $`m=3`$ and $`11178`$ with $`m=2`$.

The $`e_1`$ spectrum on ordinary oscillator pairs is $`0,1,2`$, on ordinary momentum tops it is $`m^2/12`$, and on twisted weight two it is $`1/16,9/16`$. Consequently $`W(3/4)`$ consists precisely of the 552 inversion-even tops, and $`W(1)`$ consists precisely of the mixed oscillators


```math
D(d)=a(-1)d(-1)\mathbf1,\qquad d\perp a .
```


The two-point form makes $`d\mapsto D(d)`$ a real isometry in the positive conventions. The mode $`D(d)_1`$ on a momentum top acts by $`(a,q)(d,q)`$, the product of the two current zero modes. This is unchanged by inversion. Thus the restrictions of the mixed operators to $`W(3/4)`$ commute, with joint eigenvalues


```math
D(d)\longmapsto\sqrt{3/2}\,(d,v).
```


In particular their common eigenspaces are one-dimensional. Take an orthonormal basis of the **observed** $`W(1)`$, measure those 23 matrices on the observed $`W(3/4)`$ and identify joint linear functionals with vectors by the metric. Dividing by $`\sqrt{3/2}`$ recovers the signed shell. No momentum basis or measured weight-one current is needed. These probes themselves cost spectator energy one, outside the strict original band.

Another possible measurement uses calibrated variations of the stress. The derivative of $`e`$ towards $`d`$ is $`D(d)`$. The first slopes of the 552 energy branches give the same list of eigenvalues in that direction. Even unordered lists in sufficiently many known directions suffice in exact arithmetic. Interpolate the characteristic polynomial as a polynomial in the direction and factor it into its monic linear factors. This assumes access to a neighborhood and a metric for directions. Neither experiment follows from a single histogram or from the original sparse count.

## Recovering the perpendicular lattice

Write $`K=\Lambda\cap u^\perp`$. Generate $`K_0`$ over $`\mathbb Z`$ by all differences of the 552 signed projections, including $`2v`$. These are differences of lifts, so $`K_0\subset K`$. In fact **$`K_0=K`$**.

Pick one $`v_i`$ per line. For $`R=x^2`$ in the 23-space,


```math
\sum_i(x,v_i)^2=30R,\qquad \sum_i(x,v_i)^4=9R^2.
```


Here is a direct verification. The 276 symmetric matrices $`P_i=v_iv_i^t`$ have trace Gram matrix $`6I+J/4`$, with $`J`$ all ones. They form a basis. Pairing with that basis gives $`\sum_iP_i=30I`$. The operator $`A\mapsto\sum_i\operatorname{tr}(AP_i)P_i`$ is $`6A+3\operatorname{tr}(A)I`$ by testing each $`P_j`$. Apply this to $`xx^t`$.

Take a shortest representative $`x`$ of any coset of $`K_0`$ in $`K`$. Each $`t_i=(x,v_i)=(x,q(v_i))`$ is integral. Comparing $`x`$ to $`x\pm2v_i`$ gives $`|t_i|\le5/2`$, hence at most two. Comparing to translates by $`\pm v_i\pm v_j`$ gives $`|t_i|+|t_j|\le3`$ for distinct lines, since every such translating vector has norm at most six. At most one absolute value is two. Hence


```math
9R^2-30R=\sum_i(t_i^4-t_i^2)\le12 .
```


This fails already at $`R=4`$ and thereafter. The minimum forces $`x=0`$.

## The two completions

The remaining argument uses unimodularity of the ambient lattice. Primitivity of $`u`$ implies that $`(u,\Lambda)=\mathbb Z`$. Choose a lattice element $`u/6+w`$ pairing to one, with $`w\in K^*`$. The kernel of the pairing is $`K`$, so $`\mathbb Zu\oplus K`$ has index six and $`\det K=6`$. The class $`g=w+K`$ has order six by primitivity on the line. Thus $`K^*/K`$ is cyclic, and the only possible lattices in these coordinates are


```math
\Lambda_{\pm}=\{m u/6+y\mid m\in\mathbb Z,\ y\in K^*,\ y+K=\pm m g\}.
```


This is constructive. Compute the dual using any integral basis of the recovered $`K`$ and take either generator. One choice is known to exist in the stated setting. Reflecting the longitudinal coordinate gives the other, fixing every transverse vector. Both have the same lifts because $`3g=-3g`$. Even if one requires an isometry fixing $`u`$ itself, negating the transverse space interchanges the answers and preserves the unlabelled configuration.

The lifts generate exactly the common intersection


```math
M=\{x\in\Lambda:(u,x)\in3\mathbb Z\},
```


since they generate $`K`$ by differences and contain a vector pairing to three. This has index three. Without the unimodular completion requirement even $`M`$ itself gives the same shell. All states with spectator energy at most $`5/4`$ lie in $`V_M^+`$, including at arbitrarily large total weight. The twisted floor is $`23/16`$, and the tube bound puts every permitted momentum in $`M`$. Ordinary products of these inputs stay there. The two embeddings can therefore agree on this entire common algebra, with compatible lattice conventions. Such internal products cannot choose the embedded completion.

One extra measurement resolves the ambiguity while keeping total weight two. Use $`W(1/3)`$ at spectator energy $`5/3`$. The same mixed operators recover projections $`y`$ with $`m=2`$ by dividing their joint eigenvalues by $`2/\sqrt6`$. Even one such joint vector gives the class $`2g`$ or $`-2g`$, which are distinct. This selects the glue relative to the same mixed coordinates.

## A shared vector and two different frames

Orient three projections with all mutual products $`+1/2`$. Such a triple exists. Otherwise orient every other vector negatively against the first. Any positive pair among those others would give the desired triple after reversing the first. All pairwise products among the 276 vectors would then equal $`-1/2`$, giving a negative square for their sum.

Set $`q_i=q(v_i)`$ and $`b=q_1+q_2-q_3`$. The lifts have mutual products two. Hence


```math
b^2=8,\qquad (b,u)=3,\qquad (b,q_1)=4,\qquad (b,u-q_1)=-1 .
```


In either completed lattice enumerate the norm-eight vectors congruent to $`b`$ modulo twice that lattice. The [frame count](LeechReason.md) gives exactly 24 orthogonal pairs. This recovers a meeting frame in each reconstruction, up to the choice of triple and completion.

There cannot be any full frame common to both completions. For representatives $`b_i`$ of any such frame, Parseval gives


```math
\sum_{i=1}^{24}(u,b_i)^2=8u^2=48.
```


If all lay in $`M`$ this would be divisible by nine. For the particular class of $`b`$ all pairings are odd and one equals three. The same identity forces exactly three absolute threes and 21 absolute ones. Thus 21 of the 24 frame directions here require the missing glue.

## Exactly what mixes

Use the [FLM rotation and extension argument](LeechReason.md) at $`b`$. The common algebra is $`V_L^+`$ for $`L=\{x:(b,x)\in2\mathbb Z\}`$. Among $`q(v),q(-v)`$ exactly one has odd pairing with $`b`$ because their sum is $`u`$. Its inversion-even state lies in the moving ordinary module and goes to the twisted half. The other lies in the common algebra, which the turn preserves. In particular $`u-q_1`$ gives an explicit moving example. **Exactly 276 independent states of the threshold band go to twisted states.** This counts the dimension of the subspace mapped wholly into the twisted half.

The turn cannot preserve the original stress, since twisted weight two has no $`e`$-energy $`3/4`$. The stress itself lies in the common algebra and stays ordinary. The norm-six direction is not one of the meeting positions. The turn fixes the frame stresses individually by the single-factor Sugawara identities. Its existence and product preservation use the neighboring lattice, fusion and lifting in FLM. The shell selects possible starting vectors for that argument. It does not single out a frame, a lift, or a global symmetry of an unspecified theory.
