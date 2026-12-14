# A sharper plane estimate and its limit on the fourteen levels

**Reviewer 2.** The primary plane estimate improves the near-flat constant. On the given fourteen levels the resulting pair test follows from older conditions. It cannot distinguish the new arrays.

## The estimate

Suppose the full cubic has maximum $M$ with associated charge $c=8/M^2<8$. As in [Global §1](../../Cubic/Global.md), set $t=c/12$, $a=2-2t$, $n=c(24-c)/48$, and $r_i=h_i-t$. Let
$$
 \delta_i=1-h_i,\qquad B_i=1+r_i/a=3/2-\delta_i/a,
 \qquad
 F_{ijk}=\delta_i B_j B_k+\delta_j B_i B_k+\delta_k B_i B_j.
$$
Here $0\le h_i\le1$ and $B_i>0$. With $W_{ijk}$ the sum of squared entries on an ordered triple of transverse blocks and $d_i$ their dimensions, we have
$$
 \sum_{k:F_{ijk}>0}\frac{W_{ijk}}{F_{ijk}}\le\frac{2a}{3n}d_i d_j.
 \tag{1}
$$
Entries whose denominator vanishes are zero. For any union $T$ of these blocks it follows that
$$
 \sum_{i,j,k\in T}W_{ijk}
 \le \frac{2a}{n}\max_T B_i
 \left(\sum_{i\in T}d_i B_i\right)\left(\sum_{i\in T}d_i\delta_i\right)
 \le \frac{9a}{2n}d\Delta,
 \tag{2}
$$
where $d,\Delta$ are the dimension and the sum of the deficits with multiplicities. The last constant divided by $9M^2/4$ is $2(12-c)/(24-c)$.

**Proof.** Testing the primary cubic on the plane through the primary maximizing direction and $y$, then homogenizing, gives
$$
 |f(y,y,y)|^2\le (2a/n)(y,\delta y)(y,By)^2.
$$
Use $z=B^{1/2}y$, $D_i=\delta_i/B_i$, and $g(z,z,z)=f(y,y,y)$. For any $s>0$, AM–GM gives
$$
 |g(z,z,z)|^2\le \frac{2a}{n}\frac{4}{27s^2}
              (z,(D+sI)z)^3.
$$
By the [maximizing-triple argument](../../Cubic/Peak.md), the bound in this metric holds on three independent inputs. Fix two original Euclidean basis labels in blocks $i,j$. Taking the dual norm over the third slot bounds the sum of squared $g$ entries divided by $D_k+s$ by
$$
 \frac{2a}{n}\frac{4(D_i+s)(D_j+s)}{27s^2}.
$$
At $s=D_i+D_j>0$ this is at most $2a/(3n)$ since the factors add to $3s$. If both deficits vanish take $s\downarrow0$. The original cubic vanishes on the flat space, so polarization removes every all-flat triple. Undo the rescaling and sum the fixed pairs to get (1).

Equivalently the left side in (1) is the sum of squared rescaled entries divided by $D_i+D_j+D_k$. Restrict to $T$ and multiply by $B_i B_j\max_T B_k$ to dominate the same sum with original entries. Multiply by $D_i$ and sum over $i,j\in T$. By symmetry the left side now dominates one third of the total original mass in $T^3$, giving (2).

## A certificate that the pair tests are redundant on this grid

Use $h_i=i/15$ for $1\le i\le14$ and the dimensions of [Controls](../../Cubic/Controls.md). Write $U_{ij}=\sum_k W_{ijk}+\delta_{ij}d_i r_i^2/n$ where $\delta_{ij}$ is the Kronecker symbol, and $V_{ij}=(z_i,z_j)$ for $z_i$ the sum of primary squares in block $i$. Put $H=155/3$, $A=13858/3$, $N=196883$. The two [projected bounds](../../../AxisMoments/MatrixTest.md) imply
$$
 -T\preceq U\preceq T,\qquad
 T=H\operatorname{diag}(d)+(A-H)dd^t/N+(899-H)V/A .
$$
Indeed the lower bound plus $T$ is positive semidefinite since $H-7/3>0$ and both other coefficients are positive. Testing the two signs on rescaled sums and differences gives $|U_{ij}|^2\le T_{ii}T_{jj}$ even if $U$ is indefinite.

* If all transverse sums vanish, $V_{ii}/d_i^2=r_i^2/n$ and $T_{ii}/d_i^2<0.252$. The minimum of $(2a/(3n))F_{ijk}$ is $10658/20625>0.516$. This proves (1) with room to spare.
* Allow arbitrary transverse sums and use the [mean-square bound](../../../AxisMoments/ChargeTwo.md) $V_{ii}/d_i^2<1.69^2$, available since every dimension exceeds 268. Then $T_{ii}/d_i^2<0.658$. Only the pair $(14,14)$ can have a smaller threshold.

For that last pair write $b=23/30$, $l=-1/10$, $s=1/F_{14,14,1}$ and $q=1/F_{14,14,14}-s$. A majorant on $z=r_j,w=r_k$ is
$$
 \frac{1_{j=14}}{F_{14,14,k}}\le
 s\frac{(z-l)(z-1/4)^2}{(b-l)(b-1/4)^2}
 +q\frac{(w-l)(z-1/30)^2}{(b-l)(b-1/30)^2}.
$$
Both terms are nonnegative, and at $z=b$ their sum is the chord of the convex reciprocal as a function of $w$. Multiply by $W_{14,j,k}$, sum over $j,k$ and divide by $d_{14}$. The original six mixed rows make the upper bound $9519222410828500/24722632830753<386$, against an allowance $18640/33>564$.

Run the [rational certificate](plane.py) with `python3 -B Classical/Tests/BlockTests/review/plane.py`. It uses no preassigned masses.

## Applying the global construction

The old Gaussian comparison applies unchanged on this spectrum if the variance cap and all 560 inequalities for the positive $\mu_i$ are rechecked. The number of distinct unordered basis triples, endpoint margin and Bernstein estimates depend only on the fixed dimensions and spectrum. In the comparison, Jensen uses the **mean** Gaussian radius, and the independent sphere draws are on unordered triples before symmetrization. The construction sets the transverse sums to zero. An array requiring nonzero sums would need a different realization. Passing these numerical tests and the signed inequalities does not make the random tensor satisfy the entrywise trace laws.

For the radial skew projection, the lower cost per vector is $ar_i-r_i^2+n/3=h_i(2-h_i)$. Zero cost annihilates the entire cross row by positivity, regardless of the affine weight. Check this row before skipping its quotient. The complementary cost is $282n-h_i(2-h_i)$.
