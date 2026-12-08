# Fractional Jacobi with the existing integral residue theorem

Private argument. The analytic specialization passed independent AI review on paper. [CyclicRegularity](CyclicRegularity.md) needs Jacobi only on fixed states. To construct the samples in [CyclicTable](CyclicTable.md), take a unital associative action of the actual source algebra object on a finite sum of **ordinary** modules in the same logarithmic tensor category of the cofinite canonical fixed algebra. Assume its double braiding is canceled by the twisting automorphism $g$, as proved for the indicated free actions there. Here is the extra argument for moving states. It uses the same analytic continuation theorem as LeanVOA v1.1. The individual series identifications still need translation.

Take homogeneous eigenstates $u,v$, a homogeneous input $w$ and a linear test on one output weight. Write $u_a$ for the action mode and $u_{(j)}v$ for the ordinary product in the source. There are no logarithms by [ordEquiv](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modules/LogTensorOrdinary.lean). Applying the positive skew transformation twice to the action on a $g$-eigenstate of eigenvalue $e(\alpha)$ multiplies its power $z^{-a-1}$ by $e(-a)$. Cancellation with the eigenvalue forces $a\in\alpha+\mathbb Z$. This is also the coefficient reading of [twisted_intertwiner](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5Twisted.lean) with identity projector.

In [TwistedModule](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modularity/Twisted.lean), take the permitted first index $m=k/N$, second index $b=l/N$ and product index $L\in\mathbb Z$. Thus $m$ lies in the coset of $u$. If $b$ lies outside the coset of $v$, every term vanishes, including the iterate by equivariance of the ordinary product. Otherwise put $D=m+b+L$. All terms land at weight
$\mathrm{wt}(u)+\mathrm{wt}(v)+\mathrm{wt}(w)-D-2$. Extend the test to the carrier by projection onto this weight. Abbreviate the pairing by brackets.

**Implementation choice after comparing existing proofs.** The [preferred argument](CyclicTable.md) now uses moving inputs only for invertible orbits. In that case the main calculation below already has a Lean counterpart in [FractionalLaurent](VOAProof/FractionalLaurent.lean), [ChannelResidue](VOAProof/ChannelResidue.lean) and [PhaseJacobi](VOAProof/PhaseJacobi.lean). In particular complex binomial convolution, a slit continuation and the reverse interval are already handled. Connect actual tensor associativity to their forward comparison. The rest of this note gives an independent check and an alternative if working directly with the upstream logarithmic series.

### Clear the fractional power once

Place $u$ at $z$, $v$ at 1 and multiply both real comparison identities by $z^m$ for **positive** real $z$. In the two product regions this leaves only integer powers. Their coefficients at $z^k$, in the outside and inside expansions respectively, are
$$
s_k=\langle u_{m-k-1}v_{D-m+k+1}w\rangle,\qquad
t_k=\langle v_{D-m+k+1}u_{m-k-1}w\rangle .
$$
For the iterate put $r=z-1$. Its original coefficient at $r^k$ and the coefficient after multiplying by $(1+r)^m$ are
$$
d_k=\langle (u_{(-k-1)}v)_{D+k+1}w\rangle,\qquad
q_k=\sum_{j\ge0}\binom mj d_{k-j}.
$$
Truncation bounds $s$ above and $t,d$ below, so each convolution coefficient is finite. Absolute convergence on $0<|r|<1$ follows from the iterate convergence and the [complex binomial series](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/GenusOneG1eSeries.lean). This also justifies the Cauchy product after removing the finite pole. On both real intervals the binomial branch gives the positive real power, even for negative $r$ there.

### Check the analytic inputs

Apply [residue_of_channels](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5bGlue.lean) to $s,t,q$.

* The first row required there consists of $s_{K-j}$ for $j\ge0$, with $K$ a sufficiently large upper cutoff. This is exactly the outer product row with first mode $m-K-1+j$ and second mode $D-m+K+1-j$. The intermediate weights start at $\mathrm{wt}(v)+\mathrm{wt}(w)-D+m-K-2$ and increase by integers. Thus the row is one of the logarithmic product theorem's rational Fuchsian rows, taking both log indices zero and allowing the theorem's initial shift. The fractional **starting weight** is allowed. There is no claim that multiplying an arbitrary solution by a multivalued power preserves the slit continuation. The theorem is applied to the reindexed coefficients themselves.
* The inside product has the corresponding reversed row, so its power series converges absolutely in the punctured disk. For the iterate use the unshifted integer powers from the ordinary inner field and the convolution above.
* On $1<z<3/2$ use [completed associativity](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5bAssoc.lean). On $1/2<z<1$ use its shifted version for the reversed product and translate the skew **inner source** field as in [channel_CD](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5bChannels.lean). Concretely start the inner logarithm at $\log(1-z)-\pi i$, so the positive skew shift gives $\log(1-z)$. Only the ordinary inner field sees the negative argument, with integer powers. The actions at $z$ use $\log z$ on both sides. Thus clearing $z^m$ introduces no extra phase. The fixed-state hypotheses in the existing series lemmas must be replaced by the coset computation above.

### Read the single residue

Use the integer arguments **zero** and $L$. The [three residue definitions](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5bResidue.lean) give
$$
\sum_{j\ge0}(-1)^j\binom Lj
  \bigl(s_{j-1-L}-(-1)^L t_{-1-j}\bigr)=q_{-1-L}.
$$
Substituting yields, before pairing,
$$
\sum_{j\ge0}(-1)^j\binom Lj
\left(u_{m+L-j}v_{b+j}-(-1)^L v_{b+L-j}u_{m+j}\right)w
=\sum_{j\ge0}\binom mj (u_{(L+j)}v)_{m+b-j}w.
$$
Tests separate vectors, and all sums here are actually finite by truncation. This is the required fractional Jacobi identity, including arbitrary negative $L$. Linearity gives general $v,w$ and general $u$ in its prescribed eigenspace. Vacuum and the conformal action restrict to those of the base by the unit law. Taking mode $k/N$ at integer slot $k$ gives the remaining support, truncation and grading fields from the ordinary finite sum.

**Status.** This is a paper specialization. It does not claim that the existing fixed-input theorem applies unchanged to moving states. On the alternative direct logarithmic route the first missing series step in Lean is the fractional version of [product_series](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/McRaeO5bSeries.lean), with $D$ allowed to be fractional. The positive skew half-turn, the initial row shift and the coefficient conversion from complex binomials to the library convention all need to be checked in the final application.
