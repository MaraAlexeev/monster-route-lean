# Stronger input gaps give seven and nine percent tolerance

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research addendum to [FivePercent](FivePercent.md), 15 December. Conditional on the stated VOA inputs. The parameter change here has had an arithmetic check only. It does not address existence of the row.

Suppose a real primary row has at least **93 percent** of its squared Frobenius norm on 100,627 output dimensions. Then an axis exists under the unitary minimal-model list and the four trace laws. Under the additional proposed [signed spectrum exclusion](../AxisMoments/SignedSpectra.md), **91 percent** suffices for the alternative of an Ising maximum or a Potts maximum. To conclude that an axis exists also in the latter case one can invoke the separate proposed [Potts reconstruction](../AxisMoments/PottsRotations.md), which makes substantial additional use of VOA inputs.

Here is the change from the earlier proof. At a maximum of the full cubic of positive value $M$, the charge is $8/M^2$ and every transverse energy is at most one by second variation. Without an axis, unitarity then gives $M^2\le 10$. Indeed charge $7/10$ cannot give a maximum since its six permitted highest weights and moments through degree five force one transverse state at energy $3/2$ by the [earlier calculation](../AxisMoments/triangle_potts.py). The next charge is $4/5$. Under the extra signed exclusion, in the absence of both types of maximum one has $M^2\le320/39$.

For a ceiling $m$ in either case use [the reviewer's shift](FivePercentReview.md) of $p/36$. With $v=p^2$ and $b=\|x*x\|^2$, the same tilt gives
$$
 v\le b\le V-\tfrac25(V-v),\quad
 V=\frac{(m^2-2/3)^2}{m^2-1/3}<10 .
$$
The slope allowed by the two-plane inequality is $(1-1/(3m^2))/2-(1+2/(3m^2))/(3m^2-2)>2/5$ in both cases. The same shifted square gives
$$
 196882-k-5\eta_k\le H(b,v)=35014+6171b-36b^2-73bv/18+95777v^2/23328-76897v/54 .
$$
On this square $H_b>5400$ and $H_v>-1500$. Increase $b$ to the affine bound and then increase $v$ to $V$. The resulting [rational checks](row_thresholds.py) give

| $m^2$ | $V$ | Strict lower bound on $k+5\eta_k$ |
|---|---|---|
| $10$ | $784/87$ | 122,009 |
| $320/39$ | $28812/3991$ | 129,472 |

The total norm squared is 61,008. Taking $k=100627$ gives the stated percentages. Even the stronger alternative does not reach the [charge-one reference row](FivePercentReview.md), which captures only about 79.54 percent. Improving this constant alone is unlikely to settle the global question.
