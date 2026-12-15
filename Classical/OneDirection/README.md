# Can one direction force 24 coordinates?

**Classical proof proposal · 14 December 2026 · AI-generated for expert review**

[Read the typeset version](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [Research guide](https://maraalexeev.github.io/monster-route-lean/research.html) · [Reconstruction](https://maraalexeev.github.io/monster-route-lean/reconstruction.html)

Take a unit vector, square it, then remove the part parallel to the original vector. How large can the remaining part be?

**The upper bound on its squared length is 8.** We propose that one value within a billionth of 8 would suffice to recover the full Griess multiplication. The open problem is to prove such a direction exists. The [new path argument](https://maraalexeev.github.io/monster-route-lean/antipodal.html) improves the lower bound from 0.4935 to a strict 0.56.

## The question

Use a real commutative algebra $`B`$ of dimension 196,884 with positive invariant inner product, $`\omega x=2x`$ and $`\|\omega\|^2=12`$. Impose the [four mixed primary trace laws](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#Recovery-trace-rules-used). We assume no symmetry, lattice or vertex algebra. On the unit sphere put

```math
f(x)=(x^2,x),\qquad A(x)=\|x^2-f(x)x\|^2 .
```

The gradient of $`f`$ along the sphere is $`3(x^2-f(x)x)`$. Thus the question asks how steep this cubic must get.

* **What the laws force.** The [lower bound](Forced.md) uses extreme eigenvalues of one multiplication operator. Averaging over the span of 10,000 eigenvectors gives $`\max A\gt 0.4935`$.
* **What would suffice.** If $`A(x)\ge8-10^{-9}`$ for one $`x`$, the [near-maximum argument](FirstPair.md) produces two perpendicular unit vectors where the cubic is exactly four. The key step is a [gap in the possible charges](Gap.md) of solutions to $`e^2=2e`$.
* **What follows.** The [two peaks](PairRoute.md) give a copy of the real symmetric matrices of order 24, with product $`DE+ED`$ and inner product $`\operatorname{tr}(DE)/2`$. The separate [reconstruction argument](https://maraalexeev.github.io/monster-route-lean/reconstruction.html) would recover the 98,280 shortest Leech lines and the remaining products. Identification of the full group then uses the classical group theorem.

## Why the count is exact

Halve each peak and call the resulting axes $`a,b`$. Their sum $`e=a+b`$ is the first diagonal coordinate. The common half-energy space $`E`$ consists of the vectors $`p`$ with $`ap=bp=p/2`$. A trace calculation gives $`\dim E=23`$. Since $`ep=p`$, these are the infinitesimal directions of rotation at $`e`$.

Vectors killed by $`e`$ act on $`E`$ by symmetric matrices. The map taking such a vector to its matrix has at most 276 independent outputs. In the ordinary trace metric each squared singular value is at most two. The product rules give a total of 552, exactly twice 276. All 276 are needed and all must attain the bound. The equality conditions determine their products.

Together these entries give the complete space of symmetric matrices of order 24. This argument explains how two perpendicular peaks would suffice. It leaves open whether every table with the stated properties contains them.

## Review and reproduction

The charge gap uses the proposed [correction of approximate symmetries](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/FirstOrbit.md) and [sign rank theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/SignRank.md). The passage from the pair to the matrices uses the [repeated fifth trace](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#Foundations). Independent AI reviews checked the arguments. Human review is still needed, particularly of the error estimate in the charge gap and the equality case in the matrix construction. The Lean verification of the route theorem is separate.

From the repository root, run the following with Python 3.9 or later. The checks use the standard library and verify the arithmetic in the proofs.

```sh
python3 -B Classical/OneDirection/forced.py
python3 -B Classical/OneDirection/spectral_gap.py
python3 -B Classical/OneDirection/pair_check.py
```

[Lower bound calculation](forced.py) · [Gap estimates](spectral_gap.py) · [Trace and threshold checks](pair_check.py)
