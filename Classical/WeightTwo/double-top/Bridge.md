# What the genus bounds tell us

Write $B_g(V)$ for the coefficient of $q_1^2\cdots q_g^2$ in the free-point sphere sewing series. This is a rational function in $2g$ positions. Let $S_g$ be the complex span of these functions for the 71 standard examples. Assume the same central-charge-24 hypotheses as above.

**For every $g\ge14$, if $V_1=0$ and $B_g(V)\in S_g$, then $B_g(V)=B_g(V^\natural)$.**

Apply the [71 independent measurements](Anchor.md) to the first 14 handles. Use singleton fourth poles on any additional handles. On the standard examples the matrix stays invertible, since each column has only acquired a nonzero scalar factor. On any theory with no currents every measurement involving a trace on currents is zero. The remaining measurements give the universal factor $196884$ for each closed cycle. These are exactly Moonshine's answers. In the span the measurements determine the function, as claimed.

**At $G=2\,952\,000$, membership in $S_G$ would force the full Moonshine VOA.** Equality with Moonshine's function supplies every connected multiplication contraction needed for the [global inequality](Global.md). After establishing equality one may multiply component values. The inequality forces a [steep direction](Local.md), hence a perpendicular pair of Ising vectors. The global note also gives a proof of this implication independent of the rank calculation.

Thus any counterexample would give a 72nd independent function in this specific genus using only weight two. We have no upper bound of 71 for all candidates. We also have no proof that genus 14 alone suffices for full VOA recognition.

## What is reproducible

The first genus-14 test used weight zero and weight one. Its 70 by 70 matrix and a reconstruction from an independent classification table agree in all 4,900 entries. The stronger test uses only weight two and includes Moonshine directly in a 71 by 71 matrix. Its 5,041 entries are in **word14.csv**.

- **check_anchor.py** uses the moment formula and Weyl characters. It compares all 156 candidate rows with the direct calculation when passed **--compare**.
- **check_word.py** uses the earlier dimension formulas, separates the symmetric and alternating squares and computes the selected rational determinant by integer elimination.
- **anchor_adams.py** recovers the difference between the symmetric and alternating spectra by doubling the adjoint weights. This checks the flip signs without assuming the alternating-square formula.

The determinant is $46300$ modulo $65537$ and $776340561$ modulo $1000000007$. These are residues for **word14.csv**, a different matrix from the original certificate.
