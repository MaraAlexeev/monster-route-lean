# Checking the two finite calculations

*15 December 2026 · AI-generated research proposals for independent review*

[Three sign changes and the order of the Monster](../../Papers/Crayon.md) · [Thirteen points and fifteen primes](../../Papers/TwoMoves.md)

## The order from an existing action

[Action and proof](Action.md) · [Checker](check_action.py) · [Binary orbits](first.py) · [First certificate](first.json) · [Second certificate](transports.json)

The first certificate implements the frame-vector calculation of [Höhn and Seysen](https://arxiv.org/abs/2508.01037) with both directions of triality and a detailed balance equation. The second uses upper and lower counts of ordered pairs. The starting assumptions include the actual local matrix representation, its product and axes, the centralizer theorem and facts about the Mathieu group. The computation checks the global counts conditional on these inputs. It uses no VOA calculation and no classification of the maximal subgroups of the Monster.

With Python 3.12, NumPy and [mmgroup 1.0.8](https://pypi.org/project/mmgroup/1.0.8/) installed, run from this directory with assertions enabled.

```sh
python3 -B check_action.py
```

The results should be 97,239,461,142,009,186,000 axes and 11,707,448,673,375 partners for a fixed first axis. The twelve published orbit sizes and the final order are regression checks. All group calculations depend on the low-level implementations named above. These files do not contain a new implementation of the Monster. The short data files use group words found with the help of the existing software.

## The independent arithmetic calculation

[The order formula and its limitation](Primes.md) · [The marked curve and a smaller group](Incidence.md)

These checks require only standard Python 3.9 or later. The first uses reduced quadratic forms with an analytic cutoff. The second counts points over the nine-element field and tests rationality of supersingular invariants independently for odd primes up to 119. The third compares the stored group-order tables and checks the small plane example.

```sh
python3 -B primes.py
python3 -B elliptic.py
python3 -B incidence.py
```

## Two generators and the fifteen primes

[Explicit generators, eleven periods and sources](Crayon.md). With the same mmgroup environment run

```sh
python3 -B crayon.py --plane --all
python3 -B incidence.py --direct
python3 -B check_orders.py --flag
python3 -B sensitivity.py
```

The first command computes 169 vector periods. The third verifies all 2,197 word orders up to rotation and simultaneous multiplication by three, using exponentiation and a separate vector. Its optional flag repeats the search with a different incident line using group-order calls. The fourth recomputes five tables of element orders and checks prime witnesses on one vector for both signs. Use `--read` for that last command to skip recomputing the tables. The two methods use the same software and are not independent implementations.

[Table 0](sensitivity-0.txt) · [Table 1](sensitivity-1.txt) · [Table 2](sensitivity-2.txt) · [Table 4](sensitivity-4.txt) · [Table 7](sensitivity-7.txt) · [Vector periods](trits.txt) · [Comparison](sensitivity-log.txt)

For the optional class multiplication comparison, follow [the CTblLib instructions](../../AxisMoments/README.md#reproducing-the-calculations). Run `python3 -B ../Calculations/Finite/known_pairs.py` from the directory containing the external table in Classical/AxisMoments. The existence of other generating pairs has no bearing on whether these lifts can be constructed directly from a plane.
