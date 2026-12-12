# What would count as a physics test of the Monster?

**12 December 2026 · AI-generated research for human review.** The calculations and simulations below were run on a classical computer. The laboratory experiments are proposals.

[Proof of the energy criterion](Notes/TwoCurrentTests.md) · [The geometric bound](Notes/TwoTwistedSpectra.md) · [Spin simulation](Notes/twisted_ring.py) · [Spectrum checks](Notes/twisted_counts.py)

## The idea in one minute

Imagine a system on a circle. When a state travels around the circle, we can require it to come back transformed by a symmetry. This is called a twisted boundary condition. It changes the allowed energy levels. Each symmetry is tested in a separate run.

In the theories considered here there are no continuous currents to begin with. Changing the boundary condition and forming the corresponding projected theory can reveal new currents. They let us construct part of the operator that describes the energy of the system. How much do they recover? Could two symmetry operations whose order matters **each recover the entire energy operator**?

Our proposed answer is that this selects the Moonshine theory, whose symmetry group is the Monster. The calculation starts without specifying the number 24 or a lattice. The two demanding hypotheses are the kind of quantum theory allowed and the requirement of complete recovery twice. We have no law of quantum gravity that requires either one.

The most useful test is to find a theory that could make the answer wrong. The most feasible laboratory step is to learn how to distinguish the order of two operations from their effects on the spectrum.

## What is being tested?

Use a strongly rational holomorphic bosonic chiral theory of positive central charge $c$, with one vacuum and no weight-one currents. We assume positive twisted ground weights. The [proof](Notes/TwoCurrentTests.md) gives the exact algebraic hypotheses. For the measurement interpretation use compatible unitary realizations. Take two ordinary order-two symmetries $A,B$ that do not commute. Let $k_A,k_B$ count the states of conformal weight one in the two full twisted sectors. These are properties of boundary conditions. The currents become local in the respective orbifolds.

Each recovered abelian current contributes one unit of central charge. The squared overlap between the full stress tensor and the one built from the currents is $k_A/c$ or $k_B/c$. Thus demanding a small reconstruction error in both experiments amounts to making the smaller of those fractions large.

| Prediction | What would challenge it? |
|---|---|
| The smaller fraction cannot exceed one. Above $31/32$ the proposed argument forces Moonshine and both fractions equal one. | A fully specified theory satisfying the hypotheses with a pair exceeding the threshold and a different outcome. The most sensitive proof step is [rank 32](Notes/InversionSigns.md#why-the-signs-commute). |
| For arbitrary such theories the smaller raw count is at most 32. | Two noncommuting involutions with both counts at least 33. In fact one count above 32 forces the other down to at most one. |
| For the [specific incompatible lattice momentum signs](Notes/TwoTwistedSpectra.md), if one count exceeds 24 the other is at most eight. | One allowed pair giving counts at least 25 and nine, in either order. This sharper claim outside that family is open. |
| The specific Moonshine pair constructed from two Leech frames gives $24,24$ and the alternating product is the original sign. | A discrepancy in an independently constructed model after confirming the symmetry labels, energy normalization and state multiplicities. |

The first row is a consequence of exact integer counts. The threshold is a sufficient condition from the proof. It is not an experimental confidence level.

**Two useful failures.** In the rank-48 inversion orbifold made from two Leech lattices, [two labels in the first lattice](Notes/TwoTwistedSpectra.md#attainment-and-scope) give a noncommuting pair with counts $24,24$. Each recovers only half of the stress tensor by squared overlap. This consistent theory shows that having such a pair need not imply complete recovery. In a separate control, tensor Moonshine with an independent theory and let the operations act on Moonshine only. The extra partition function cancels out of every thermal ratio $Z_g/Z_1$. Both examples show why one needs an independent measurement of total central charge.

## Test 1. Try to break the bound on a computer

The [finite calculation](Notes/twisted_counts.py) checks the two 24-direction Leech frames, their lattice congruences and all 576 cross pairings. It also enumerates the allowed rows in the proposed impossible 25-by-9 overlap matrix. Their row sums imply a squared length of at least 625. Orthogonality gives at most 576. This is an exact test of the arithmetic of the [geometric argument](Notes/TwoTwistedSpectra.md#the-geometry-in-isolation).

**Next computation.** Search for counterexamples with *both* counts between 25 and 32, starting at central charges 32 and 40. For each candidate keep the ordinary character, both temporal traces, their modular transforms and the representation on weight two. Check positive integral multiplicities in the spatial sectors, the order-two parity projections and the action of the generated group on each common energy level. Use simultaneous twists only for commuting pairs. A solution of truncated trace equations is a candidate. To refute a theorem about theories one must also construct consistent products and the symmetries acting on them. A failed search to a cutoff proves no general exclusion.

An independent calculation should first reproduce the rank-48 false positive above. A method that identifies it as Moonshine cannot answer the question.

## Test 2. A small laboratory experiment with a checkable answer

**Question.** Can the same apparatus tell whether order matters and whether changing a boundary condition changes the low-energy spectrum? These are independent measurements. This experiment uses two ordinary critical Ising rings as a calibration system. The rings fall outside the chiral hypotheses.

Use two identical rings of $N$ spins. Label their sites $0,\ldots,N-1$ and $N,\ldots,2N-1$. Each ring has Hamiltonian

$$
H=-J\sum_i Z_i Z_{i+1}-h\sum_i X_i,\qquad J>0 .
$$

Set $h=J$ for the critical run. Let $A$ flip the first ring by applying $X$ to every spin there. Let $B$ exchange corresponding sites of the rings. Both preserve the original Hamiltonian. Applying the alternating sequence $A,B,A,B$ flips both rings. Applying $A,B,B,A$ undoes the operations exactly. This distinction is essential.

![A flip reverses one closing bond. An exchange reconnects two six-spin rings into a twelve-spin loop.](Notes/ring_seams.svg)

The highlighted bonds close the rings. A dashed bond has the opposite sign. There is no spin at the crossing.

### Equipment and procedure

1. **Build the control.** Use 8, 10 or 12 data qubits with programmable signed $ZZ$ links, a transverse field, pairwise exchanges, and one additional control qubit for interference. Prepare the ground state of the two unmodified rings. Verify identical couplings and a positive eigenvalue of the simultaneous spin flip. A digital implementation may route the closing links using gates.
2. **Compare orders.** Coherently apply $AB$ on one control branch and $BA$ on the other. Measure the control in the $X$ basis. Its expected signal is the expectation of the simultaneous flip. It is $+1$ on the ground state and $-1$ after a single local $Z$ pulse. Repeating the same order on both branches gives $+1$ on either state. Measuring the output populations alone can miss a relative phase.
3. **Program each boundary separately.** For $A$, reverse the sign of the first ring's closing bond. For $B$, replace both closing bonds with links $(N-1,N)$ and $(2N-1,0)$ to make one ring of length $2N$. For the simultaneous flip reverse both closing bonds. Leave all other terms unchanged.
4. **Measure each energy shift.** Start in the original ground state $|0\rangle$. Interfere reference evolution under $H_0$ with evolution under the modified $H_g$. Read both quadratures of the control to estimate the complex return amplitude below. Use the same time and phase reference for each boundary. Check that an identical Hamiltonian on both branches gives a constant signal.
5. **Repeat away from criticality** at $h=1.5J$. The order test should persist while the ratio of the two energy costs changes. Repeat for multiple sizes and with a deliberate error in one closing link to quantify sensitivity.

With $\hbar=1$ the measured amplitude is

$$
\langle0|e^{iH_0t} e^{-iH_gt}|0\rangle
=\sum_j|\langle j_g|0\rangle|^2 e^{-i(E_j^g-E_0)t}.
$$

The lowest spectral line gives the ground-energy shift. The ground states have positive overlap at finite size because the transverse field connects the computational basis with negative off-diagonal entries. The calculation below also checks how visible that line is. Its intensity is an overlap, so it cannot establish a level's degeneracy.

### Predictions and controls

At criticality, in units of $J$, the periodic and antiperiodic ring energies are $P_N=-2\csc(\pi/2N)$ and $D_N=-2\cot(\pi/2N)$ in our Hamiltonian normalization. See [Grimm, equations (25)–(26)](https://arxiv.org/pdf/hep-th/0111157#page=5), with an overall factor of two. Thus

$$
\Delta_A=D_N-P_N,\qquad \Delta_B=P_{2N}-2P_N,\qquad
\frac{\Delta_A}{\Delta_B}=1+\cos\!\left(\frac{\pi}{4N}\right).
$$

We independently applied the full spin Hamiltonians to positive vectors until the componentwise energy bounds agreed to within $2\times10^{-10}$ in floating point. The critical shifts agreed with the formulas to within $2\times10^{-9}J$. Results are simulations.

| Spins | $h/J$ | $\Delta_A/J$ | $\Delta_B/J$ | Ratio | Lowest line weights for A and B |
|---:|---:|---:|---:|---:|---:|
| 8 | 1.0 | 0.397825 | 0.200842 | 1.9808 | 0.721, 0.726 |
| 10 | 1.0 | 0.316769 | 0.159366 | 1.9877 | 0.682, 0.707 |
| 12 | 1.0 | 0.263305 | 0.132218 | 1.9914 | 0.652, 0.691 |
| 12 | 1.5 | 0.052296 | 0.049268 | 1.0615 | 0.865, 0.873 |

For a first 12-spin run aim to distinguish ratios near two and one. The fourth decimal place is a simulation check. Resolving a shift of $0.13J$ by a simple Fourier scan takes a time span of order $2\pi/(0.13J)$ or longer. The off-critical shifts are smaller. Report time span, finite readout visibility, drift, link calibration and fit uncertainties. Check the simultaneous-flip shift equals $2\Delta_A$. A reproducible discrepancy after calibration challenges the Hamiltonian model or protocol. It would say nothing decisive about the Monster.

The ingredients have separate precedents. [Procopio and collaborators](https://arxiv.org/abs/1412.4006) tested order interference. [Dorner and collaborators](https://arxiv.org/abs/1301.7021) proposed extracting quantum work statistics with one control qubit. [Sun and collaborators](https://arxiv.org/abs/2601.16275) measured critical Ising and tricritical Ising spectra in a programmable Rydberg chain. The combined two-ring protocol here is a proposal.

## Test 3. What a direct test of Moonshine would require

We found no published direct laboratory implementation of this experiment in a Monster conformal field theory. A purely chiral theory cannot be obtained as the low-energy limit of an ordinary isolated one-dimensional finite-range lattice Hamiltonian under the assumptions of [Kapustin and Spodyneiko](https://arxiv.org/abs/1904.05491). One would need another setting, for example a suitable chiral edge of a two-dimensional system or a doubled theory with experimentally separable left and right sectors. Neither supplies a working Monster device today.

### What needs to be built

* **An independent microscopic model.** Specify the degrees of freedom, Hamiltonian, symmetries and a route to a controlled continuum limit. First test central charge, absence of untwisted weight-one currents, and stability with system size. A table of the desired eigenvalues programmed into qubits would test the readout alone.
* **Two controllable symmetries.** Verify each squares to the identity and preserves the untwisted dynamics. Identify their actions independently of the predicted counts. For the particular Leech pair test that $ABAB=z$ on states from both parity sectors. At conformal weight two, the signed trace of $z$ should be $98{,}580-98{,}304=276$ out of $196{,}884$ states.
* **Absolute spectroscopy.** Implement each twist separately. Determine the propagation velocity $v$, circumference $L$, ground-energy convention and total chiral central charge independently. In the ideal chiral limit the universal energy levels, after subtracting nonuniversal backgrounds, are $2\pi v(h-c/24)/L$. Calibrate any boundary energy offsets. Use multiple sizes and separate opposite chirality if present.
* **A way to count states.** A single spectral peak cannot establish 24 independent states. Use a calibrated thermal trace or count independent states with a complete set of probes. Dark states and unknown probe matrix elements invalidate a count based only on peak intensities.
* **Current correlations.** To test actual recovery, one must make the twisted currents into local operators by implementing the orbifold projection and extension, or reconstruct their equivalent correlation functions. Measure the rank and normalization of the current two-point matrix and check the absence of simple poles in current products. Then test the residual stress below.

### A numerical target and a measurement problem

Let $q=\exp(-2\pi\beta v/L)$ in units with $\hbar=k_B=1$. For the particular pair obtained from the Leech frames, each spatial twist and the twist by $z$ have the same character. The corresponding temporal insertion also has a specific expansion. [Paquette, Persson and Volpato, equations (6.8)–(6.14)](https://arxiv.org/pdf/1601.05412#page=44) use these functions in a string-theory state count.

$$
Z_{\mathrm{space}}=24+4096q^{1/2}+98304q+\cdots,\qquad
Z_{\mathrm{time}}=q^{-1}+276q-2048q^2+\cdots .
$$

The spatial formula is $24+4096\sqrt q\prod_{j\ge1}(1+q^{j/2})^{24}$. At $\beta v/L=2$ the trace is approximately 32. At 3 it is about 24.3312. The excited-state contribution falls below half a state only above approximately 2.8692. At 3 the trace relative to the leading untwisted vacuum term is only $1.58\times10^{-7}$. Low temperature helps isolate the count while making a ratio measurement difficult. These are ideal predictions before finite size, background subtraction or calibration errors. [Reproduce the calculation](Notes/twisted_counts.py).

Compare several temperatures and exchange space and Euclidean time by modular inversion. The two descriptions should agree after the aspect ratio is inverted. A consistent discrepancy at several sizes would challenge the proposed realization. Agreement with a few terms would establish only that portion of the spectrum.

### The decisive extra observable

In each of the two projected theories build $T_g=\tfrac12\sum_i:J_iJ_i:$ from orthonormal recovered currents. Test the coefficient of the inverse fourth power of distance in the two-point function of $T-T_g$. The prediction is $(c-k_g)/2$. It vanishes in both tests for Moonshine. It is 12 in each for the rank-48 control even though both twist counts are 24. Use independent stress and current probes and calibrate each separately. This is the most discriminating test in the proposal.

A positive residual after continuum extrapolation would reject complete recovery for that operation. A value consistent with zero in two noncommuting cases would support the criterion. Neither outcome proves that a fundamental physical law selects the optimum. For that question, one needs a physical constraint or a dynamical selection mechanism stated before the spectrum is computed.

## What to do first

1. Have a VOA specialist check the [two-presentation comparison at rank 32](Notes/InversionSigns.md#why-the-signs-commute) and the [thermal bound](Notes/TwoCurrentTests.md#3-a-ceiling-without-a-lattice). These are the critical mathematical steps.
2. Use the 12-spin calculation to plan an order-interference and boundary-spectroscopy pilot. Decide whether the required coherent evolution and boundary control are available before committing to hardware.
3. In parallel look for a microscopic model that realizes the required symmetries and permits the two separate current measurements. Require it to distinguish the doubled control from the target. The existence of such a model is a research problem.

## Reproduce the tests

From the repository root, with standard Python 3.8 or later and assertions enabled, run

~~~sh
python3 -B Classical/Notes/twisted_counts.py
python3 -B Classical/Notes/twisted_ring.py
~~~

Both scripts are deterministic. They install nothing. The first checks finite geometry and reference series. The second uses up to 4,096 spin configurations per Hamiltonian. Neither simulates the full Monster theory.

[Classical index](README.md) · [Earlier physics questions](PhysicsTests.md) · [Licenses and reuse](../LICENSING.md)
