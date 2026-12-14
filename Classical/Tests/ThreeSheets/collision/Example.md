# An exact example inside Moonshine

This calculation makes Reviewer #2’s construction explicit. It tests the **ordered** comparison with extra fields placed at three ordinary values of the map. The same calculation also shows why one must say which measurement is being averaged. We can symmetrize the added fields and still see the signal, provided we retain the choice of sheets for the handle.

## The surface

Take the following map from one sphere to another.

$$
 f(t)=\frac{A(t)}{B(t)}
 =\frac{(t+5)(t+3)(t-2)}{(t+2)(t-3)(t-5)}.
$$

Three ordinary fibers have particularly simple coordinates.

| Point on the base | Points above it |
|---|---|
| $0$ | $-5,-3,2$ |
| $\infty$ | $-2,3,5$ |
| $-1$ | $-1,0,1$ |

Its derivative is $-12(t^4-14t^2+5)/B(t)^2$. There are four simple ramification points, with $t^2=7\pm2\sqrt{11}$. They lie over four distinct values since two double points in one fiber would require degree at least four. The six finite zeros and poles are simple, and infinity on the upper sphere is unramified.

## A vanishing measurement

Moonshine contains [48 mutually commuting Ising factors](https://arxiv.org/pdf/q-alg/9707008#page=2). Choose fourteen and arrange them into seven pairs. In pair $i$, subtract the two stress tensors and multiply by $\sqrt{2}$. The result $E_i$ is a primary field of weight two because the two central terms cancel. Its two-point function on the sphere is $(s-t)^{-4}$. Fields from disjoint pairs have factorized vacuum expectations. Define $U=E_1E_2E_3$ and $W=E_4E_5E_6$, taking products at the same point in disjoint factors.

First put one $E_1,E_2,E_3$ on each of the three zeros of $f$, and $E_4,E_5,E_6$ on the poles. Choose two different points $k,l$ above $-1$. Insert $U$ at $k$ and $W$ at $l$ and subtract the amplitude with the assignments reversed. In the common upper coordinate this gives

$$
G=A(k)^{-4} B(l)^{-4}-A(l)^{-4} B(k)^{-4}=0.
$$

The equality follows from $f(k)=f(l)$. It holds throughout the analogous family as the map varies. Changes of external coordinates multiply both terms by the same factor. In contrast, moving one point off the shared fiber need not preserve the equality.

Insert the stress tensor at $t$ to measure that variation. Write $H_{kl}$ for the common value of the two terms. By the [conformal Ward identity](https://arxiv.org/pdf/hep-th/9108028#page=14) the double poles are multiples of $G$ and cancel. The residues are the derivatives with respect to the eight insertion points. They give

$$
 Q_{kl}(t)=4H_{kl}\frac{f'(t)}{f(t)}
       \left(\frac{1}{t-l}-\frac{1}{t-k}\right).
$$

This has a simple zero at each ramification point. Those zeros are the source of the inverse-square-root term in the target coordinate.

## Removing the choice of labels on all three external probes

Independently sum over all six permutations of the entries of each of the following three tensors. Use coordinates $f$, $1/f$ and $f+1$ at the three target marks.

| Mark | Fields on the three sheets before the sum |
|---|---|
| $0$ | $(E_1 E_7,E_2,E_3)$ |
| $\infty$ | $(E_4,E_5,E_6)$ |
| $-1$ | $(U E_7,W,\mathbf1)-(W E_7,U,\mathbf1)$ |

In each difference $E_7$ stays in the first listed slot. Its two-point function multiplies the previous zero. All **216 assignments** give zero. For the derivative, the extra field weights the terms unequally. Write $a_i$ for the three zeros of $A$ and define

$$
 b_k=\sum_i\frac{1}{f'(a_i)^2 f'(k)^2(a_i-k)^4},
 \qquad C_{kl}=\frac{H_{kl}}{(f'(k)f'(l))^6}.
$$

After removing a common nonzero factor, the resulting stress insertion is

$$
 \frac{f'(t)}{f(t)}
 \sum_{k<l} C_{kl}(b_k-b_l)
          \left(\frac1{t-l}-\frac1{t-k}\right)
 \ \propto\
 \frac{f'(t)}{f(t)}\frac{306t+905}{t(t^2-1)}.
$$

For an independent check the attached arithmetic script sums the derivatives of all 216 assignments using only the two-point functions. It checks the residues at all nine marked points, including the factor $f'(k)/f(k)$ at the third fiber. The single extra zero $-905/306$ is rational, so cannot be one of the four ramification points.

## Reading the answer

Denote the final expression on the right by $Q(t)$, suppressing $(dt)^2$. On each sheet the normalized reading at $z=f(t)$ is $Q(t)/f'(t)^2$. A common sign depends on whether we name the omitted or the active sheets. The stress transformation’s additive coordinate term is proportional to $G=0$.

The three readings sum to zero. For example, their sum times $(dz)^2$ is regular at the branch values because the two singular parts cancel. It can have at most simple poles at the three marked values. A nonzero quadratic differential on a sphere has degree $-4$, so three simple poles cannot suffice.

Near a simple branch put $z-z_0=x^2$. Upstairs the differential has the form $(a x+O(x^2))(dx)^2$ with $a\ne0$. Its two readings differ by $a/(2\sqrt{z-z_0})+O(\sqrt{z-z_0})$. This happens at **all four** branch values. The normalized coefficient can grow while the physical change stays small. We take the infinitesimal handle limit first.

The earlier bound of twelve concerned a holomorphic differential with no extra probes. Here there are nine marked points upstairs where poles are allowed. These are different hypotheses. Our example uses the known Moonshine theory to test a proposed universal cancellation law. It cannot establish a second currentless theory.
