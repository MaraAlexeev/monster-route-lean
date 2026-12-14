# Reviewer 2 · Shared path completion

**Pass for the named tests.** I ran [shared.py](../array/shared.py) on both final arrays, with and without `--second`. Each passed all 1,125 signed contractions, the outer Gram and partial trace checks, both unsigned totals and all 240 inner positivity tests. I found no missing condition from [the original proposal](../../Averages/Reviewer2.md#the-two-other-proposals). This is a simultaneous completion of the auxiliary data. It does not produce a multiplication tensor with these paths.

## Index and scaling checks

* In $S_{AB;jk}$, the pairs $(A,B)$ and $(j,k)$ are opposite edges of the four-factor contraction. Exchange of the two pairs and reversal within either pair preserve it. Setting $A=0$ gives $r_j r_k W_{jkB}/n$ because $F_0=X/\sqrt n$. This remains correct when more indices are radial. The subtraction in `small` visits the intersection of the two radial cases once.
* The two opposite-pair contractions use weights $1$ and $r_j$. The adjacent-pair contractions sum $S_{i k;j l}$ with weights $1,r_k,r_kr_l$. The missing-looking weight $r_l$ is the transpose in $i,j$ of the $r_k$ calculation. Indeed the weight $r_k$ gives $\operatorname{tr}(X F_{u*v} F_u F_v)$ summed over $u\in i,v\in j$. Thus the term with coefficient $-116$ uses $r_i$. The two weights give the [repeated-input fifth trace](../path/double.md), including $178H_2/3$. Opposite weights $r_j r_k$ on the two free edges in a *single* pair would be a different, sixth-order test.
* The dimension factors in the projection onto $1,r$ belong in the indicator decompositions. The contracted arrays are already block **totals**. The final direct substitutions in `test_sums` check this independently of the recipe for choosing unspecified entries.
* In $R_{AB;jj}$, removing the scalar block contributes $U_{jA}U_{jB}/d_j$. The residual at the minimum receives the test weighted by $r_{\max}-r$, divided by $r_{\max}-r_{\min}$. The maximum receives the other test. These two weights span the affine functions. The zero residual for radial $A$ follows from $K(P_0)=X^2/n$.
* For the transverse inner tests let $Y=R\pm S$. The symmetric entrywise floor error in $1000Y$ has operator norm at most 15 by the absolute row sums. Checking $\lfloor1000Y\rfloor-16I\succeq0$ therefore certifies $Y\succeq I/1000$. Radial outer pairs are checked without rounding.

## The unsigned Gram data even admit positive matrices

One can realize $R$ by common positive diagonal matrices $M_A$ with $\operatorname{tr}(P_j M_A)=U_{jA}$. This addresses a potential positivity issue when the residual is concentrated at just two endpoints.

On endpoint $j$, put $d=d_j$ and $E_{AB}=R_{AB;jj}-U_{jA}U_{jB}/d$. I checked exactly, for both endpoints and arrays,
$$
 \sum_{A>0}\frac{d E_{AA}}{U_{jA}^2}<\frac12.
$$
The largest sum is below $0.225$. To reproduce the check in the namespace of [shared.py](../array/shared.py), use

```python
for j in (1, 14):
    width = max(r) - min(r)
    assert sum(dd[j]*res[j][i-1][i-1]/(width*u[j,i]**2)
               for i in I) < Q(1, 2)
```

Write $E$ as the Gram matrix of $z_A$ in at most 14 coordinates, with $z_0=0$. Start every entry of $M_A$ on this block at $U_{jA}/d$. For coordinate $l$ choose the least positive even integer $m_l$ strictly above $\max_{A>0} d^2 z_{Al}^2/U_{jA}^2$. Their sum is below $d/2+28<d$. On disjoint groups of $m_l$ positions add $+z_{Al}/\sqrt{m_l}$ and $-z_{Al}/\sqrt{m_l}$ equally often. All entries stay positive. The corrections give exactly the desired Gram residual and zero trace. The two kernel vectors $1,r$ of $E$ imply $\sum_A z_A=\sum_A r_A z_A=0$, preserving both partial sums as matrix identities. Use the baseline alone on every other block.

These matrices need not come from $K(P_A)=\sum_{u\in A}F_u^2$ for common slices $F_u$ that also produce the specified $S$. That joint factorization remains an additional requirement.
