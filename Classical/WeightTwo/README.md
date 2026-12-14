# Two states on a shortest line

**[Read the interactive chapter](https://maraalexeev.github.io/monster-route-lean/weight-two.html)** · [Short argument](double-top/Start.md) · [Download the numerical checks](https://maraalexeev.github.io/monster-route-lean/weight-two-checks.zip) · [Research guide](../Discoveries.md)

Assume $V$ is a simple unitary strongly rational holomorphic VOA of CFT type with $c=24$ and $V_1=0$. Write $B$ for the real form of $V_2$ with multiplication $xy=x_{(1)}y$. **Does some charge-one Virasoro vector $e$ have two independent eigenvectors of eigenvalue two in $B$?**

One eigenvector comes for free, since $e^2=2e$. In the Leech example a shortest line supplies the other. For a general candidate, a second eigenvector would give two perpendicular Ising vectors by the [cubic maximum argument](double-top/Preliminaries.md). [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) would then identify Moonshine. **Existence remains open.**

## Arguments and independent checks

| Claim to check | Argument | Further reading |
|---|---|---|
| The transposition of two copies singles out weight two through the Ramond zero mode. | [Exchange pairing](double-top/Pairing.md) | [Sector, sign and equivariance checks](double-top/TranspositionReferee.md) |
| Every quasiprimary of weight five comes from an alternating pair at weight two. | [Gram matrix calculation](double-top/WeightFiveReferee.md) | The last inequality forces interior multiplicity under a hypothesis on weight three. |
| The perpendicular part of a unit vector's square exceeding $\sqrt{1270/161}$ suffices. | [Local argument and equality case](double-top/Local.md) | [Check of the exceptional algebra](double-top/LocalAudit.md) |
| The 71 standard genus-14 functions are independent. | [Weight zero and one](free-points/Free.md) · [Weight two alone](double-top/Anchor.md) | [Original computation from roots](double-top/GenusReferee.md) · [Trace extraction](double-top/AnchorReferee.md) |
| At genus 2,952,000 an upper bound of 71 for the enlarged span would imply uniqueness. | [Comparison of the bounds](double-top/Bridge.md) · [Global integral](double-top/Global.md) | [Fourth poles and interpolation](double-top/GlobalReferee.md) |
| The coincidence has a concrete lattice interpretation. | [Ranks 24 and 48](free-points/Coincidence.md) | [Detecting shortest lines](free-points/Higher.md) |

**The rank problem.** Write $B_g(V)=[q_1^2\cdots q_g^2]Z_{V,g}$, keeping all $2g$ sphere positions free. At genus 14 the proposed proof gives a **lower** bound of 71. No argument here places every candidate in the resulting span. The large genus is a sufficient bound in a separate implication. Neither bound is claimed optimal.

These are AI-generated classical arguments and AI reviews. Arithmetic checks and the earlier Lean proof of the route theorem have different scopes. The new arguments need expert review.

## Reproduction

Run from the repository root or the extracted download with Python 3.9 or newer. No external packages are required for the numerical checks.

    python3 -B Classical/WeightTwo/double-top/replay.py

Compare with the [transcript](double-top/Verification.txt). The programs check the [first matrix](free-points/matrix.csv) and regenerate the [weight-two matrix](double-top/word14.csv) in an isolated directory. For the original data, see the [table conventions and the genus-13 control](free-points/Checks.md). See also the [data labels](double-top/README.md).

To rebuild the standalone page and download from the complete repository, install Quarto and run

    python3 -B Classical/WeightTwo/double-top/render.py

[Earlier attempts and counterexamples](../Tests/README.md) · [Research handoff](../../ResearchStatus.md) · [Licensing](../../LICENSING.md)
