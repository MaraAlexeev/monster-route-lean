# Checking the calculations

Use Python 3.9 or newer with assertions enabled. No dependencies are required. In the directory `Classical/WeightTwo/free-points` run

    python3 verify.py
    python3 shell.py

The first checks the existing certificate without importing its generator. To regenerate all three CSV files, run **python3 rank.py** and repeat the checks.

## The input table

**currents.txt** records the dimensions, simple ideals and levels of the 70 nonzero weight-one algebras. The identifiers follow [Möller and Scheithauer, Table 2](https://arxiv.org/pdf/1910.04947#page=37). A colon in the data separates type and level. An asterisk gives multiplicity. R denotes the abelian Leech case. For entry 45 we used $A_{5,1}E_{7,3}$, as in [van Ekeren, Lam, Möller and Shimakura, entry C1](https://arxiv.org/pdf/2005.12248#page=23). In particular, the $E_7$ level must be three, since $18/3=168/24-1$. The code checks $h^\vee/k=d/24-1$ for every simple ideal and checks total dimensions. Both programs share this transcription. The [later independent audit](../double-top/GenusReferee.md) compares the classification data and recomputes the complete original matrix.

## How the two computations differ

For one simple ideal write $D$ for its dimension and $h$ for its dual Coxeter number. Normalize the split Casimir $K$ as in the prism formula. Its restriction to the alternating square is $-h$ on the adjoint summand and zero on the rest. In the symmetric square it is $-2h$ on the invariant line. The remaining possible eigenvalues are $2,-\beta,-\gamma$ in the normalization $\alpha=-2$ of [Isaev and Krivonos, Table 3](https://arxiv.org/pdf/2106.04470#page=9). Their Killing-form convention requires multiplying the eigenvalues by $2h$. See also [their general formulas](https://arxiv.org/pdf/2102.08258#page=40).

The total trace vanishes and $\operatorname{Tr} K^2=4h^2 D$ by the adjoint trace pairing. Subtracting the known pieces gives the zeroth, first and second moments for the remaining part,
$$
D(D+1)/2-1,\qquad hD+2h,\qquad 3h^2 D-4h^2 .
$$
The generator interpolates multiplicities at the distinct possible eigenvalues. It merges repeated values and checks nonnegative integer multiplicities. The verifier instead uses explicit dimension formulas for each series and small tables for the exceptional types. It recomputes the 4,900 selected entries and computes the determinant by clearing row denominators and using fraction-free integer elimination. This provides a second arithmetic check. Both rely on the same Lie-theoretic identification of the operator.

- **matrix.csv** contains the selected 70 measurements. The determinant residues use this row and column order, before clearing denominators.
- **detector.csv** gives coefficients $w$ such that $w^t A=(1,\ldots,1)$. Subtracting this measurement from the vacuum coefficient extracts the Moonshine coefficient on the standard span.
- **control13.csv** gives the signed combination passing every indicated test through cost 13. The verifier enumerates these tests separately by the number of prisms.
- **shell.py** checks the sector counts and polynomial sums by exact spherical moments. The counts are 98,280 shortest pairs in rank 24 and 26,208,000 in rank 48. The two rank-48 constants differ because one trace removes derivatives.

## Questions for an independent reviewer

1. In the common sphere sewing chart, can any coordinate or bilinear normalization introduce a theory-dependent factor in the prism evaluation?
2. Does the rank-48 projection onto quasiprimary states remove every descendant correction when the other operators act between its two endpoints?
3. For a genuinely current-free theory at charge 24, what property of its higher-weight sewing coefficients forces a charge-one vector with two top states? The finite rank computation supplies no such existence argument.

The checks verify rational arithmetic. The geometric interpretation and the VOA deductions are separate mathematical arguments.
