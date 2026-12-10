# A numerical constraint in the icosahedral case

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The [ordinary lift](Unfold.md) and [rank argument](One.md) now address the obstruction described at the end of this calculation.

*Additional private calculation for review. Independent of the reviewed conclusions of [ForceMotion](ForceMotion.md). It gives further restrictions and no recognition theorem.*

Let $`A=V_{A_1}^{A_5}`$ be the entire complementary-zero algebra in the setting of that note. Distinguish the rotation representation $`3`$ from the other $`3'`$. Write $`E`$ for the eigenspace of weight-two multiplication by $`e`$ at eigenvalue one.

There are formal current counts transforming under the binary icosahedral group. The calculation below gives the following constraints. Use $`2`$ for the defining representation and $`2'`$ for its conjugate under $`\sqrt5\mapsto-\sqrt5`$. Write $`4_s,6_s`$ for the third and fifth symmetric powers of $`2`$. For some nonnegative integers $`a,b,c`$, put


```math
F=a\,2'+b\,4_s+c\,6_s .
```


The formal count, as a representation factoring through $`A_5`$, must be


```math
n_3\,3+n_{3'}\,3'+5(a+c)\,4+5(b+c)\,5+2\otimes F ,
```


where $`4,5`$ are the ordinary representations and


```math
n_3=1+\dim E,\qquad n_3+n_{3'}=24+5(b+c).
```


These constraints alone would allow the spin part $`F`$ to vanish. The [rotation counts](Rotation-counts.md) rule that out under the additional energy bound at a local maximum. Here is a way to obtain the constraints using only ordinary modular functions.

## Induced multiplicity series

Let $`b_i(\tau)`$ denote the complementary series of an $`A`$-module label as in ForceMotion §6, with $`S_A b(-1/\tau)=b(\tau)`$. For any subgroup $`D\le A_5`$ use $`B=V_{A_1}^D`$ and the nonnegative integer restriction matrix $`R_{ji}=[B_j:A_i]`$ for its simple modules. These entries are finite since stress is unchanged and each intrinsic top is finite. These regular algebras have the needed modularity by the cases already cited. Applying one-point inversion with arbitrary $`A`$ insertions gives
$`S_B R=R S_A`$ by test independence. Likewise for translation. Thus the column


```math
b^B=R b
```


has the inverse modular law for $`B`$. Combining these series as multiplicities with the $`B`$ tests gives modular forms with the usual weights. The combined grading is integral. Complementary energy zero contributes exactly one vacuum module. Indeed only $`b_0`$ has a zero term, once, and only the $`B`$ vacuum restricts with an $`A`$ vacuum (weight zero). Intrinsic and complementary energies remain nonnegative.

Write $`d_B`$ for the resulting formal dimension at total energy one. When $`D`$ is trivial or cyclic choose a Cartan current $`H`$ with root charges $`\pm2`$ and norm in the current OPE equal to two. Then


```math
d_B=24+6\operatorname{tr}_1 H_0^2 .
```


To verify this without an actual extension, apply the ordinary Zhu genus-one recursion on the $`B`$ factor. The weight-two bracket state $`H[-1]H`$ has trace equal to the charge-square trace minus $`(2/12)E_2`$ times the character in the $`z\mapsto e^z-1`$ convention, where $`E_2=1-24q-\cdots`$. Thus its constant term is
$`\operatorname{tr}_1 H_0^2-(d_B-24)/6`$. After contraction with $`b^B`$ it is a full modular form of weight two, holomorphic on the upper half-plane and meromorphic at the cusp. Its constant is zero by residues. One may equivalently use the Jacobi transformation of lattice characters and differentiate twice at zero.

## Current accounting

First take $`D=1`$. Restrict the root lattice vacuum and fundamental modules to $`A`$. Their multiplicity spaces are ordinary and spin representations, respectively, of the binary group. The corresponding nonzero multiplicity **modules over $`A`$**, one per irreducible representation appearing in the compact group decomposition, are simple and inequivalent by [Dong–Ren–Xu](https://arxiv.org/abs/1507.03306). Restriction therefore counts each such simple with multiplicity its group dimension. Equivalently one may write the formal complementary space for either lattice module as the sum of those group representations, dualized and tensored with the corresponding complementary multiplicities in $`V`$. Tensor this space with the lattice module, using the diagonal binary action. Its ordinary invariant part is exactly the contribution in $`V`$ of the two untwisted kinds. In particular it contributes no currents.

At weight one the lattice vacuum gives its own rotation triple and the complementary degree-one spaces. Write their sum as


```math
n_3\,3+n_{3'}\,3'+n_4\,4+n_5\,5.
```


There is no trivial summand. The intrinsic weight-one top occurs in the rotation module and nowhere else among the two untwisted kinds. It does not occur among the twists either, by the nonzero momentum shift modulo half-integers. Thus $`n_3=1+\dim E`$. The fundamental module can contribute only through its ground doublet paired with complementary degree $`3/4`$, giving $`2\otimes F`$. Absence of invariants excludes $`2`$ from $`F`$. The binary spin irreducibles are precisely $`2,2',4_s,6_s`$ (also checked by restricting the displayed characters and summing squares). Put $`t=\dim F=2a+4b+6c`$. Tracing $`H_0^2`$ gives eight on the lattice currents and $`2t`$ on the doublets. Consequently


```math
3(n_3+n_{3'})+4n_4+5n_5+2t=72+12t .
```

Now take $`D`$ generated by a rotation of order $`p=3`$ or $`5`$. Each nonidentity element of $`D`$ has centralizer exactly $`D`$ in $`A_5`$. A $`B`$ module coming from a nonidentity twist is still irreducible on restriction to $`A`$. Indeed the stabilizer used in the projective multiplicity-space theorem is unchanged (the whole cyclic centralizer acts, for instance by the Cartan implementation). Thus the diagonal term of this module in the formal $`B`$ spectrum already occurs in $`V`$ and brings no current. There is no requirement that restrictions of different twisted $`B`$ modules remain distinct.

The ordinary two kinds contribute precisely the $`D`$ invariants of the previous formal count. To see this explicitly, fix a lift of the rotation. In the vacuum or fundamental module each lift eigenspace is one simple $`B`$ module, without repetitions among these eigenspaces, again by the projective multiplicity-space theorem. Its restriction counts an ordinary $`A`$ label with multiplicity the corresponding eigenvalue multiplicity in the group representation attached to that label. Pairing with the dual eigenspace in the formal complementary space is exactly taking diagonal invariants. The full list of $`B`$ modules is exhausted by the ordinary and twisted kinds. The simultaneous central sign cancels between the two factors.

The fixed spin contribution has dimension


```math
t_3=2a+2b+4c,\qquad t_5=2b+2c .
```


For a rotation through $`2\pi/p`$ take lift eigenvalues $`\exp(\pm\pi i/p)`$. Count the matching eigenvalues on the spin representations. For $`2'`$ the rotation character is exchanged with the other rotation class at five, so neither eigenvalue matches there. At three the two doublet characters agree. Both other counts follow by summing odd powers from $`-3`$ to $`3`$ or $`-5`$ to $`5`$ in steps of two.

Every fixed spin current has squared charge one. The root currents are no longer fixed and all other fixed contributions have charge zero. Thus the two new formal dimensions are $`24+6t_p`$. Counting invariants on the ordinary representations gives


```math
n_3+n_{3'}+2n_4+n_5=24+5t_3,\qquad
 n_3+n_{3'}+n_5=24+5t_5.
```


Together with the previous dimension these give the stated constraints.

## First gap

Inducing multiplicity **series** only controls the numerical spectrum. It supplies neither an extension VOA nor a chain of cyclic moves to it. In particular the counts above cannot be treated as a known weight-one Lie algebra. Even a compatible extension would require a new argument relating the original nonabelian fixed theory to the cyclic recognition theorem. This calculation leaves the icosahedral obstruction open.
