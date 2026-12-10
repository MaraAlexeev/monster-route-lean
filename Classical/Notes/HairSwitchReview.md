# Referee check of the exact switch

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** The argument works. Under the hypotheses on \(V\) in the question with unitarity removed, assume the invariant bilinear form restricts nondegenerately to the conformal subalgebra \(U\), with \(U_1=0\). If the upper limit is \(1/2\), then the linear map \(J=1_U\oplus(-1)_{U^\perp}\) is a VOA involution. The proof uses no classification or restriction to charge 24. I checked the proposed argument against §§1–2 of *HairOneBit*. This is a mathematical review, with the ambient character estimate taken as given.

## Where the hypotheses enter

In fact the argument needs only CFT type, finite grades, a nondegenerate invariant form on \(V\) and on \(U\), a shared conformal vector, \(0\ne V_1\subset W=U^\perp\), and \(v_{n+1}/v_n\to1\) with eventual nonvanishing. Weight spaces are orthogonal by invariance. Nondegeneracy on \(V_1\) supplies one nonisotropic complex \(x\). Also \(L_1 V_1=0\) by pairing against the vacuum. Thus \(x_1x=b\mathbf1\) with \(b\ne0\), \(x_0x=0\) by skew symmetry, and transposition gives \(x_j^t=-x_{-j}\). No Hermitian estimate enters. Modes of \(U\), in particular all Virasoro operators, preserve both summands by invariance. Skew symmetry gives \(w_mU\subset W\) for every \(w\in W\).

Use the centered maximizing sequence \(N\) of §1. For each fixed integer \(t\) both summands at level \(N+t\) have dimension \((1/2+o(1))v_N\). For each fixed degree take homogeneous maps modulo maps of rank \(o(v_N)\) on **every** \(V_{N+t}\). Write \(\equiv\) for equality there. This is a two-sided graded ideal under composition, stable under transpose and the projections. Using only rank on \(V_N\) would leave a genuine gap. All interpolations below use finitely many fixed indices and maps of common total degree.

The oscillator proof in §§1–2 now applies verbatim with bilinear transpose. In particular for \(k<0\), \(x_k U\) fills \(W\) up to negligible codimension in every shifted grade. The commutator test with \(i>0\), \(i\ne-k\), puts a subspace of \(U\) of negligible codimension inside \(x_k W\). The source of \(x_k|_W\) is a shifted grade, of the same leading size. Hence its projection to \(W\) has negligible rank. Transposing this block gives the positive indices too. Thus \(x_i\) is odd modulo the ideal for every \(i\ne0\). We need no assertion about \(x_0\) at this stage.

## The two-variable test

For homogeneous \(w\in W_h\), write \(D_m=(w_m)^+\), where signs on maps denote the even and odd projections for conjugation by \(J\). Crucially \(D_m U=0\) **exactly**. For \(i\ne0\) the mode commutator gives

\[
 [D_{t-i},x_i]\equiv [w_{t-i},x_i]^-
 =\sum_{r=0}^{h}\binom{t-i}{r}\big((w_r x)_{t-r}\big)^- .
\]

The weight of \(w_r x\) is \(h-r\). The degree bound \(h\) is uniform even as \(t\) varies. Negative upper binomial indices cause no problem.

Fix \(s\in\mathbb Z\) and \(k<0\), and put

\[
 F(i,j)=D_{s-i-j-k}\,x_i x_j x_k P_U,\qquad i,j\ne0 .
\]

For fixed \(j\), the term with \(D\) moved past \(x_i\) vanishes modulo the ideal, since \(x_jx_kP_U\) takes values in \(U\) there. Applying the displayed commutator with \(t=s-j-k\) proves polynomial dependence of \(F(i,j)\) on \(i\) of degree at most \(h\). For fixed \(i\), \(F(j,i)\) is polynomial in \(j\) by the same reasoning. **Separate polynomiality of the same expression in both indices is unnecessary.** Exactly,

\[
 F(i,j)-F(j,i)=i b\,\delta_{i,-j}\,D_{s-k}x_k P_U .
\]

Choose \(A>|k|\). Use the \(h+2\) consecutive indices \(A,\dots,A+h+1\) for \(i\), and \(-A,\dots,-A+h+1\) for \(j\), increasing \(A\) so that \(A>h+1+|k|\). The only opposite pair is the initial corner \((A,-A)\). Apply the forward difference of order \(h+1\) in each variable. The two terms on the left vanish modulo the ideal, each killed by its own difference. The surviving corner on the right has coefficient \(Ab\ne0\). Thus \(D_{s-k}x_kP_U\equiv0\). Since \(x_kU\) fills \(W\) up to negligible codimension at every fixed shift and \(D\) kills \(U\), we obtain \(D_{s-k}\equiv0\). Varying \(s\) proves oddness for every mode of every \(w\in W\), including zero modes.

## Why asymptotic parity detects actual states

For homogeneous \(a,b\in W\), every commutator \([a_m,b_{t-m}]\) is even modulo the ideal. Taking the odd part of the finite commutator formula and varying \(m\) separates the coefficients of \(\binom m r\). Hence \(((a_r b)_q)^-\equiv0\) for all \(r\ge0\) and all \(q\). By the result above and exact preservation by \(U\), these odd parts equal the modes of \(P_W(a_r b)\) modulo the ideal.

Here is the needed faithfulness statement. Suppose every mode of a nonzero homogeneous \(c\) is negligible. The identity

\[
 [L_1,c_m]=(L_1c)_m+(2\,\mathrm{wt}(c)-m-2)c_{m+1}
\]

passes this property to \(L_1c\). Take the last nonzero iterate \(z\), of weight \(d\). If \(d=0\) the vacuum identity mode already contradicts negligibility. Otherwise choose \(y\in V_d\) pairing nontrivially with \(z\). Since \(L_1z=0\), invariance gives

\[
 z_{2d-1}y=(-1)^d (y,z)\,\mathbf1
\]

with vacuum norm one. Every commutator \([z_m,y_{t-m}]\) is negligible. Binomial inversion again makes every nonnegative product mode negligible. Taking \(t=2d-2\) extracts the \(-1\) mode of this nonzero vacuum multiple, impossible. The dual \(y\) need not be quasi-primary. This test does not require faithfulness of any individual mode or any bound uniform over fields. Applying it to \(P_W(a_r b)\) proves \(a_r b\in U\) for \(r\ge0\).

For \(m<0\), \(a\in W_h\), \(b,c\in W\), invariance gives

\[
 (a_m b,c)=(-1)^h\sum_{r=0}^{h}\frac{1}{r!}
 \big(b,(L_1^r a)_{2h-2-m-r}c\big).
\]

Every \(L_1^r a\) lies in \(W\), and the displayed index is at least \(h-1\ge0\). Thus the right side vanishes. Nondegeneracy and the graded orthogonal decomposition give \(a_m b\in U\) also for negative \(m\). This proves exact parity of all products. The vacuum and conformal vector are fixed, and \(V_1\ne0\) makes \(J\) nontrivial.

## Consequence and scope

All currents now anticommute with \(J\) as fields, so \(V_1\) is abelian directly from \(x_0y\in U_1=0\). This bypasses a possible error in a complex version of the earlier argument. A nonzero complex bracket need not be nonisotropic, so one should drop the old claim of injectivity for the bracket's creation mode unless separately justified. Only the single chosen nonisotropic oscillator is needed here.

The proof identifies \(U=V^J\) at any charge under the stated growth hypothesis. It does not by itself classify such involutions or their extensions. Nondegeneracy on \(U\) really is used for this argument, especially to form the projections and transpose the diagonal block. I found no additional positivity, rationality of \(U\), or PCT requirement.
