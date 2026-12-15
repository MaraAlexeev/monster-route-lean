# Which calculations move the existence question?

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research assessment, December 14. These are classical arguments for review. The [research question](../../ResearchStatus.md) starts with an **unmarked** table or theory. None of tonight's calculations yet supplies the first pair in that setting.

1. **Give the next unmarked calculation to [Antipodal](Antipodal.md).** It explains why bending the path buys nothing. The odd cut also constrains an actual extremizer, as shown below. [Half](Half.md) now proposes a lower bound above 1/2 on the squared second eigenvalue. A large gap remains to 8.
2. **Keep the [mixed split](MixedSplit.md) as a control.** The projected currents explain why the separate ends can lose their extra states. Iterated middle products can retain the frame. The construction starts with the frame in the known theory. Finding a moving split in an unknown theory, much less one with those products, remains open. Test the weight-two and weight-three obstruction separately from the all-grade claim.
3. **Stop searching for peaks on the common kernel of [4B](FourB.md).** A strict local maximum explains why small perturbations can stall. The [reference check](PeakPairs.md) gives zero peaks on the proposed common kernel and 69,615 in a neighboring family. Try that family only if deliberately taking the five axes as given.
4. **Bank the [surface result](BridgeRecursion.md) and identify what a new order would unlock.** The marked-node argument propagates a vanishing condition using independent smoothing parameters. The pair arithmetic below reaches 61 and [the separate Hessian proposal](BridgeBreaker.md) goes farther. All these bounds control just the middle channel. Comparison through genus 19 is an input for the partition-function application. It does not follow that every genus-20 coefficient agrees.

## First experiment — the two exceptional eigenvalues

As independently observed by [Reviewer Two](ReviewerTwo.md), at the nonparallel critical point furnished by Antipodal set \(Y=x^2,\ u=\tau^2,\ f=(x,Y),\ v=Y-fx\) and \(A=L_Y+2L_x^2-uI\). Then \(xY=ux\). Differentiation gives

\[
 Ax=2ux,\qquad \nabla g_u=Av,\qquad
 (Av,v)=(Y^2,Y)+u^2-2uf^2\ge 2u\|v\|^2>0 .
\]

The last step is Norton. The cut is regular here and the squared norm of the square is maximal on it. Its spherical Hessian is \(4A\) on the tangent space. Hence \(A\le0\) on \(\{x,Av\}^{\perp}\). Splitting off \(x\) and then \(v\) orthogonally for this quadratic form gives

\[
 3L_x^2-uI\ \le A\ \le 2uxx^t+\frac{(Av)(Av)^t}{(Av,v)} .
\]

In particular \(A\) has exactly two positive eigenvalues, one radial. On \(\langle x,Y\rangle\), multiplication by \(x\) has eigenvalues \(+\tau,-\tau\). Every other eigenvalue has absolute value at most \(\tau/\sqrt3\), by the left inequality and the positive index. This uses no trace assumptions.

**Small test.** Subtract these two known atoms from the first five traces of \(L_x\). Form the two \(3\times3\) moment matrices with entries \(\sum (\tau/\sqrt3\pm t)t^{i+j}\) over the residual eigenvalues, \(0\le i,j\le2\). The unit \(e=\omega/2\) obeys \((e,x)=f/u\), so expansion along it and \(xY=ux\) leave only \(u,f\) in these traces. Feed the resulting restriction on \(f\) into the mixed estimate of [Half](Half.md). Seek an excluded interval for \(u\) above 1/2, first testing the spectral gap itself in the unequal diagonal example and 4B. If low \(u\) still passes, retain a feasible numerical witness to deter further scalar-only tests. This asks about the saddle an arbitrary algebra must have.

## 4B audit

I reran both arithmetic scripts. The ambient quadratic loss exceeds 5, conditional on positive contractions off the subalgebra. In the last paragraph the differentiated left side is \(2A_{d m_1(y)}v_1\), and the right side is \(2\mu A_d y\). The commutator norm uses **twice** the difference of the two trace orders. The cross products \(ab'\) and \(a'b\) vanish, leaving \(2(aa',bb')\). The Gram operator is therefore \(2\mu^2P^*P\), with nonzero eigenvalue \(180/49\) of multiplicity 21,658. The two projections in the application act on different tensor spaces. A fixed product slice need not have the rank of either projection. I found no failure of the stated implication from two additional lines, conditional on the cited VOA identities.

**The search fails its reference control.** [PeakPairs](PeakPairs.md) counts actual reference peak lines using the proposed sixth moment. The common zero-energy space \(N\) contains none. Since total rank at most 2353 forces a peak, the proposed two lines cannot occur even in Moonshine. The same reference calculation finds 69,615 lines fixed by the first sign, negated by the second, and at overlap \(1/7\) with the first peak. They already give the desired pair.

## Second experiment — the cubic on 1,105 variables

[PeakPairs](PeakPairs.md) converts the populated row to a symmetric cubic \(b(y)=(y,T_y y)\) on \(Y\). It suffices that one value on its unit sphere exceeds \(17\sqrt{10}/45\), about 1.195. The reference maximum is \(\sqrt3\). For unit \(y\) the first three traces of \(T_y\) are \(0,54,-83b(y)/9\). At a maximizer with value \(B\), every transverse eigenvalue \(z\) satisfies \(-B\le z\le B/2\) by the ordinary sharp cubic inequality and second variation.

**Small test.** The [one-peak version](PeakPairs.md) assumes only a 2A pair in the stated VOA and uses 1,938 variables. The additional stress fixes a fourth moment, yet the four traces and angular energies still admit a formal maximum \(B=1\). Next test whether this spectrum can couple to a second direction. Use the operator \(F(A)=\sum T_i A T_i\) of PeakPairs. Evaluate \(F(T_y)=-(44/3)T_y\) on each of the six transverse blocks of that control. Together with the second trace it imposes nonnegative symmetric sums of squared entries between blocks, with known row sums and weighted row sums. Then impose the eigenvalue constraints of the stress \(r\) on the same products. Try to exclude the low spectrum, checking the reference multiplicities first. These are small consistency tests for a table that genuinely contains a 2A pair.

## Why the bridge arithmetic alone stops at 61

Here is an alternative to the [three-jet argument](RefereeSurface.md) using only the pair inequalities in BridgeRecursion. At genus nine replace \(a\) in \((a,b)\) by \(p\ge q,\ p+q=k+4\). At genus eight let \(i,j\) be the costs of replacing \(b,p\) respectively. Then \(i\ge18-k\) by the genus-seven total 26. In the child retaining \(b,q\), its degree \(b+q+j-20\) must cover the cost at \(b\), at least \(16-q-j\). Hence \(j\ge18-b/2-q\ge16-(b+k)/2\). Now \(b+k-20\ge i+j\) gives \(5k+3b\ge108\). Add the reversed inequality and use \(k+k'\le a+b-24\) to get \(a+b\ge42\).

Equality forces \(p=q\), so \(k\) is even, and \(i=18-k\). The child replacing \(b\) has total 26 and degree two. Its costs at \(p,q\) sum to at least \(p+q-12=k-8\), so \(k\le10\). But \(5k+3b=108\) forces \(3\mid k\), hence \(k\le6\), and likewise \(k'\le6\), contradicting \(k+k'=18\). Thus the total is at least 43 and the genus-ten order at least 61. I independently checked all mark choices by integer recursion. The pair-only tests at total 43 permit \((16,27),(17,26),(19,24),(20,23),(21,22)\) up to exchange. The referee's witness at \((21,22)\) also passes the three-mark tests. Numerical feasibility says nothing about the existence of a section.
