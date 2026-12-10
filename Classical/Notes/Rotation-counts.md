# Six forced multiplicities in the icosahedral case

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Assume the hypotheses of the [icosahedral calculation](Icosahedral-boundary.md). Assume also that the charge-one stress comes from a local maximum of the real cubic on the unit sphere. We use this last assumption only for the bound of one on transverse energies. This is a special branch of the investigation.

Look at a rotation of order two or three. It singles out a line. Measure charge along the line. In the twisted part the charge is fractional, and the energy bound leaves no room for an oscillator. Thus the square of the charge, divided by four, gives the energy exactly. The two orientations count each original contribution twice. At order two one must account for the half-turns that reverse the line.

The modular equations determine the following dimensions in the **original** weight-two space.

| Rotation order | Absolute charge | Energy | Dimension |
|---|---:|---:|---:|
| 2 | $`1/2`$ | $`1/16`$ | 47,104 |
| 2 | $`3/2`$ | $`9/16`$ | 2,048 |
| 3 | $`1/3`$ | $`1/36`$ | 37,908 |
| 3 | $`2/3`$ | $`1/9`$ | 24,057 |
| 3 | $`4/3`$ | $`4/9`$ | 3,159 |
| 3 | $`5/3`$ | $`25/36`$ | 486 |

There is a further restriction on the spin representation $`F=a\,2'+b\,4_s+c\,6_s`$. Count the ordinary roots in the order-three calculation in two ways. The modular count gives $`66+10t_3`$. Matching the two nontrivial rotation characters gives $`46+10t-5t_3`$. Substituting $`t=2a+4b+6c`$ and $`t_3=2a+2b+4c`$ yields

```math
b=a+2.
```

In particular the spin part cannot vanish. These are restrictions on multiplicities. Constructing the corresponding extension and recovering a lattice remain open in this case.

The [derivation and independent check](Review-rotation-counts.md) spell out the restriction argument. The rational calculation (additional notebook, rotation_counts.py) eliminates the residue equations. Its fractional columns already divide out the two orientations. In each row the penultimate entry multiplies the unknown parameter on the left, and the last is the constant on the right.
