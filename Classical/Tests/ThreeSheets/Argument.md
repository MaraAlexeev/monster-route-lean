# Where the argument stands

**Classical research proposal for review.** Consider strongly rational holomorphic vertex operator algebras of CFT type with central charge 24 and no weight-one states. Let $F_g$ be the difference between the vacuum partition section of a candidate and that of Moonshine, normalized as in [Carpi–Codogni §§7–9](https://arxiv.org/pdf/2605.26972#page=46). Alternatively take a single weight-two primary insertion at a free mark. Write $w=0$ for the vacuum comparison and $w=2$ for the marked case.

## What a handle measures

A trigonal curve has a degree-three map to a sphere. Pick a regular value and call the three points over it $a,b,c$. Connect $a$ to $b$ by a thin handle. Change a small disk about $c$ and the corresponding disk on the sphere by $z\mapsto z+q/z$. In the handle the two local coordinates satisfy $xy=q$ and the map to the sphere is $x+y$. For small nonzero $q$ this gives a new trigonal curve with one more handle. This is [Shepherd-Barron’s construction, Proposition 2.2](https://arxiv.org/pdf/1306.6253#page=4).

In ordinary sewing coordinates the lower curve changes at just one point, $c$. This infinitesimal change, called a Schiffer variation, evaluates quadratic differentials at $c$. As $c$ varies, these directions span the tangent space of the moduli of curves. A differential vanishing at every such point vanishes identically. A free mark permits a simple pole there and does not change the argument.

The needed comparison in local frames is

$$
F_{g+1}(s,q)=u(s,q)F_g(s)+O(q^2),\qquad u(s,0)\ne0.
$$

Here $s$ describes the lower curve with two gluing points, forgotten when evaluating $F_g$. The absence of weight-one states removes the term from a state propagating down the handle at order one. [Damiolini, Gibney and Tarasca, Theorem 8.5.1](https://arxiv.org/pdf/1909.04683#page=43) gives the sewing mechanism. For two theories the factors multiplying their lower sections must agree through first order. [Carpi and Codogni, Theorem 8.1](https://arxiv.org/pdf/2605.26972#page=47) supplies a common frame on specific charts. Reviewer #2 gives a proposed extension to ordinary one-node charts below. This comparison needs expert review.

**Conditional detection principle.** If the values vanish on trigonal curves in every genus $g\ge5$, then all derivatives vanish there. Induct on derivative order simultaneously in all these genera. If derivatives of orders below $m$ vanish, take $m-1$ derivatives of the upper section in arbitrary normalization directions along the constructed smoothing. At nonzero $q$ they vanish by hypothesis. Their coefficient linear in $q$ is the $m$th derivative of the lower section evaluated on those directions and the Schiffer direction at $c$, times the nonzero sewing factor. Lower derivatives contribute zero. Varying $c$ gives every direction. Analyticity would then give vanishing on all curves in each genus.

## Why that does not prove vanishing

It is tempting to run the argument in the opposite direction, using double zeros at nodal curves to establish agreement on each successive trigonal family. In that family the normalization varies as $s=s(q)$. At a zero of the lower section, the linear coefficient is

$$
u(s(0),0)\,dF_g\big(s'(0)\big).
$$

It can be nonzero precisely because the handle construction detects a change transverse to the trigonal family. The local model $F_g=s_1$, $F_{g+1}=s_1+q^2$ on $s_1=q$ demonstrates the error. It is only a counterexample to this inference.

## How far a finite calculation goes

Write $r_g$ for the order of vanishing in the entire moduli space at a general trigonal curve, with infinity for an identically zero section. The PI and Crackpot independently proposed the bound

$$
r_g\ge\min\{r_{g-1}-1,\ 2g+12-w\}\qquad (g\ge5).
$$

The first term pays for the motion of the normalization. The second uses a family with $7g+6$ singular fibers. Each leading derivative of order $j$ costs $j$ additional degrees along the family. When $j+1<r_{g-1}$ the lower section vanishes sufficiently strongly to retain a double zero at every singular fiber. The remaining degree is

$$
12g+w+j-2(7g+6)=j-2g-12+w.
$$

A negative degree rules out such a nonzero leading term. This step uses the extension of the conormal space inside the logarithmic cotangent bundle at a node. See the PI’s details and the separate referee check below. The background is [Deopurkar–Patel](https://arxiv.org/pdf/1211.2827#page=7), [Beorchia–Pirola–Zucconi](https://arxiv.org/pdf/1812.09248#page=5) and [Wolpert](https://arxiv.org/pdf/1204.3680#page=21).

If all curves give zero through genus $b\ge4$, the recurrence gives at least $3b+15-w-g$ orders in each genus $g>b$ until the number reaches zero. Positive order means value vanishing on trigonal curves.

| Starting range on all curves | Proposed last guaranteed genus on trigonal curves |
|---|---:|
| Vacuum through 12 as in [Carpi–Codogni §9](https://arxiv.org/pdf/2605.26972#page=48) | 50 |
| Vacuum through 19 if the [project’s proposed proof](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/Genus19Proof.md) holds | 71 |
| Primary insertion through 18 if the [marked proof](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/OneMark.md) holds | 66 |

The counts are checked arithmetic. The geometric implication remains conditional. Feeding the finite range into the detection principle yields derivatives only up to order $G-g$ at genus $g$ if values are known through $G$. Repeating these same implications does not extend the range indefinitely.

Reconstruction is a separate question. [Carpi–Codogni, Theorem 12.19](https://arxiv.org/pdf/2605.26972#page=68) identifies partition subalgebras and module actions under unitarity. [Their Theorem 14.5](https://arxiv.org/pdf/2605.26972#page=84) gives additional hypotheses for Moonshine uniqueness. No new Monster symmetry has been constructed here.
