# Independent review of the one-row motion

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Pass** for [RowMotion](RowMotion.md) under the stated trace, positivity and coordinate assumptions. I found no counterexample to the path or the matrix obstruction. There is a small qualification about the tied-vector statement and a stronger numerical bound below.

**Path.** The joint multiplicities give the four mixed moments $1271/4,403/8,403/8,197/32$ and the correct marginals after removing the two axis lines. The primary kernel jumps from 46,852 to 96,256 at $t=0$. In units of $1/(256N)$, the tail above the kernel consists of all $ZW$ and $ZH$ up to $t_*=\sqrt{31/192}$. At $t_*$ the last 2,300 places split a $ZH\oplus WZ$ tie of dimension 49,404. Above it and below 1 they split $WZ$ alone. At 1 the tail uses 49,404 places in $ZW\oplus WZ$ of dimension 94,208. The other blocks stay above the cutoff. This gives the stated formula, strict increase and endpoint values, including $89148/29$ at $1/3$. At 1 the smallest positive eigenvalue exceeds $1/5$, which proves local minimality for the penalized score on the full sphere.

**Ties.** Every active quadratic majorizes the tail and agrees at the candidate, so each separately has a local minimum. If $r$ out of $m$ tied directions are selected, then $r-1\le m-2$ allows the same remaining directions for any two tested lines. At $P=e+f$, unit vectors $z$ in $WZ$ and $ZW$ give $(e,R_zP)=(2-1/16)/16$ and $0$ respectively. Thus the tied-vector test really fails. I would write “the argument only requires equality of the vectors” in place of “need not be parallel.” If every strictly lower eigenvalue is zero, then $R_zx=0$ for those lower directions by alternation, so the common vector at a hypothetical minimum must actually be parallel to $x$. This includes the spectrum at the charge-one center.

**Matrix bound.** The block subtraction checks. In particular $\|x*x\|^2=2u-1/3$ and $\sum_{i<j}(d_i-d_j)^4=24u+12$. The cap gives $397807/44$ as claimed, with distance bound $0.159434\ldots$. Diagonalizing the input uses no symmetry of the momentum configuration.

One can improve the bound with just tracelessness. Cauchy gives $d_i^2\le23(2-d_i^2)$, hence $d_i^2\le23/12$. At fixed sum 2 the sum of squares of these nonnegative numbers is largest by filling one to the cap and putting the remainder in another. Thus $u\le265/72$ and the momentum second moment is at most 22,564. With $a=2/3$ the same argument gives
$$
\eta_{100627}\ge24576+20160-\frac49\,22564-\frac{100627}4
=\frac{343829}{36}>9550.
$$
This lowers the captured fraction to at most $84.35\%$ and gives distance greater than $0.170$ for every unit input with tail at most 3,103.
