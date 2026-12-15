# Why one spectrum fails and a joint bound of 5/9

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proof proposal, requiring independent review. Under the hypotheses and notation of [Half](Half.md), the proposed improvement is **τ² > 5/9**. By [Antipodal](Antipodal.md) this holds for the minimum of H² on some entire circle. A cubic zero there has A > 5/9. Existence near 8 remains open.

## The residual test has slack

Take f=t=0, u=51/100. After deleting ±√u the moments in degrees 0 through 5 are

    196882, 0, 4620−2u, 0, 216u+156−2u², 0.

Indeed z=x and z*z=y, and the odd traces vanish since (x,y)=0 and z*y=rz. A positive measure with exactly these moments puts mass 5687987/50 at zero, 153643/6 on the pair ±1/5 and 4313632/75 on ±1/4, equally split within each pair. All five points lie strictly inside the required interval, so both 3 by 3 tests are positive definite. The same two nonzero squared nodes bracket the ratio of the fourth to second moments even at u=1/2. This tests measures only. The masses are fractional and impose no joint compatibility.

## A stronger control on the outlier

Suppose 1/2 < u ≤ 5/9, using Half for the lower bound. Write e=p²−up and Q=||e||². We have (e,j)=(e,x)=0, (e,p)=δ, so δ²≤rQ. Also l≤1/3+4√r<9/4 by the operator norm bound in Half applied to V. The centering estimate in Half gives t<1/5 here too. Its four corners on [1/2,5/9] times [1/25,1/3] all exceed 100 while the upper estimate is below 100. Thus U≥41/100.

On x perpendicular split off v/√U and write

    R = [u+a, bᵗ ; b, C],     X² = diag(u,F),
    a=δ/U,                    a²+||b||²=Q/U.

Here b is a vector local to this argument. The second equality uses (R−uI)v=e. The one positive eigenvalue of K here implies C+2F−uI ≤ bbᵗ/(2u+a). Positivity of R−X² gives bbᵗ≤a(C−F), including at a=0 by the zero diagonal. Combining gives C≤(u+a/2)I. Hence l−u is bounded by the top eigenvalue of the symmetric matrix with diagonal a,a/2 and off-diagonal ||b||. Its squared Frobenius norm is at most 2Q/U. In particular

    Q ≥ (41/200)(l−u)².

## Retain a projection of the discarded square

Use B=(I+18V)Z, T=tr KBBᵗ. The exact identity of [HalfReferee](HalfReferee.md) holds with 12,36,72 replaced in the expansion of Half by 36,324,648. For the last term use

    ||XVZ||²_HS ≥ 2 tr(XVZ S)−tr S²,
    S = −I/1000 + V/125 + 7 Z²/100 + V²/8.

This follows by subtracting the square of XVZ−S. There is no assumption of commutation. In the notation of Half the four traces of XVZ against I,V,Z²,V² are

    D₂+4620tb,
    E−282δ+900th,
    D₄+tD₃,
    J−52[(2u−1)δ+Q]+t[216(rh−tq)+228br].

To check the second and fourth entries polarize the fourth and fifth repeated traces at Z+sV. In degree four, 2E+tr ZVZV = 216(q−2th+2w)+228(nr+2b²). In degree five, grouping the ten words into two cyclic classes and dividing by five gives

    J + tr ZVZV² = 12(4A₁+2A₂+4A₃)+24(nq+6bh+3rd),

where A₁ through A₃ are the trees of HalfReferee. Subtracting 2J gives precisely −52[(2u−1)δ+Q]. This subtraction needs the metric terms as well as the trees.

## Rational certificate

The [script](spectrum_pi.py) expands this lower bound, using [certify.py](certify.py) for the short traces and Bernstein conversion. It gives

    T ≥ P + (1809639/125−26406u−17496t²)δ + 7857Q,
    P > 88 + 12500t².

Here P is defined by that expanded lower bound at δ=Q=0. The second inequality uses positive Bernstein coefficients in the single rectangle [1/2,5/9] times [0,1/5]. Since δ²≤2Q/9, completing the square costs at most (193+17500t²)²/18000 after spending 1000Q. This is at most 3+1500t² by convexity in t² and both endpoints. With L=max(l,5/9) we obtain

    T > 85 + 11000t² + 1400(L−5/9)².

For the upper bound, ||18R−5I||≤18L−5 since L≥5/9. On x this factor has magnitude at most 5. Half’s positive index bound gives

    T ≤ (3/4+t)² [250/9+(L+5/9)(18L−5)²].

The lower bound exceeds the upper throughout [5/9,9/4] times [0,1/5] in L,t. The script checks strict positivity of all Bernstein coefficients after one midpoint split in L. This contradiction proves the proposal. Run from this directory with `python3 -B spectrum_pi.py`.

**Next direction.** The gain came from controlling a common matrix product and the action of R on the exceptional plane. Adjusting a handful of projection coefficients may slightly change the numerical threshold. For a qualitative step, try imposing the same joint compression on several interacting directions. A better scalar support test alone cannot rule out the displayed measure.

### Addendum on the scalar witness

The same test passes even with integer multiplicities, if eigenvalues are allowed to vary. Let $m_2=4620-2u$ and $m_4=216u+156-2u^2$ at $u=51/100$. Set $\mu=m_2/120000$ and $v=m_4/120000-\mu^2$. Take 30,000 copies of each of $\pm\sqrt{\mu+\sqrt v}$ and $\pm\sqrt{\mu-\sqrt v}$, and 76,882 zeros after removing the distinguished pair. The [rational checks](gap_checks.py) give $0<\sqrt v<\min(\mu,u/3-\mu)$. The second and fourth moments are immediate and odd moments vanish. This is still only one spectrum. The [joint review](MixedJointReview.md) strengthens the bound to $14/25$.
