#!/usr/bin/env bash
# Run from any directory. The upstream checkout supplies the compiler and dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
voa=$(cd "${1:?Supply the path to Lean_VOA v1.1}" && pwd)
mode=${2:-endpoint}
case "$mode" in core|endpoint|mirror|cfsg) ;; *) echo "Expected core, endpoint, mirror or cfsg" >&2; exit 2;; esac
cd "$voa"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
targets=(VOA.Core.SimpleImage VOA.Core.DeformationLiftedModes VOA.Core.ScreeningKernel
  VOA.Core.GriessAutomorphism VOA.Modularity.Twisted VOA.Foundations.CartanLattices
  VOA.Foundations.LatticeCocycle VOA.Examples.LatticeGenInstance VOA.Moonshine.LatticeMorphRigid
  VOA.AffineGeneral.LatticeV1Simple VOA.Moonshine.PlusWeightOne VOA.Moonshine.TrialityTheta VOA.Moonshine.SigmaExistGeneric)
if [[ $mode != core ]]; then
  targets+=(VOA.Modularity.ZhuAssembly VOA.Moonshine.SkewIntertwiner VOA.Huang.ATransformMain VOA.Core.InvariantFormFHL VOA.Huang.FusionTop VOA.Modules.LogTensorSkewEquiv VOA.Modules.LogTensorSkewNatural VOA.Modules.LogTensorOrdinary
    VOA.Modules.LogTensorPrecompose VOA.Modules.LogTensorPostcompose VOA.Modules.LogTensorIntertwining VOA.Modules.SelfDualContragredient
    VOA.Core.LocalSystemBare VOA.Core.SuperNthProduct VOA.Core.ReconstructionExistence VOA.Core.QuotientVOA
    VOA.Core.FieldCombinatorics VOA.LatticesAndCodes.Codes.GolayEnumerator VOA.Classification.COne.LatticeSimple VOA.Moonshine.AutFaithfulVnat VOA.Moonshine.MoonshineLRFiniteAut
    VOA.Modules.RationalityLattice VOA.Classification.COne.LatticeRational2
    VOA.Modules.StronglyRational VOA.Modules.Rationality VOA.Classification.COne.LatticeC2
    VOA.Classification.COne.DongMasonCOne VOA.Examples.AffineSl2QuasiLisse
    VOA.Modules.ZhuVermaAnArchVhatJac3 VOA.Modules.PoissonDescent
    VOA.Modularity.ZhuModularityCanonical VOA.Modularity.TraceNonvanish VOA.Modularity.BuhlSpanningC2 VOA.Modularity.GNProp8Closure
    VOA.Moonshine.JAnalyticQExpansion VOA.Moonshine.Character VOA.Modularity.QEvalHolomorphic VOA.Core.InvariantFormPStep VOA.Core.InvariantFormQPMatchGen VOA.Core.QuasiPrimaryDecomp
    VOA.Modularity.BlockGrowth VOA.Modularity.SqGradedBlock VOA.Modularity.ZhuRecursionClose
    Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula Mathlib.Algebra.Lie.LieTheorem
    Mathlib.Algebra.Lie.CartanCriterion Mathlib.Algebra.Lie.Weights.Linear VOA.Classification.COne.LatticeReconstruction VOA.Moonshine.AutLeechSpan
    VOA.Moonshine.HeisenbergTwistedModuleReduction Mathlib.Algebra.Polynomial.Roots Mathlib.LinearAlgebra.Dual.Lemmas
    VOA.Moonshine.LatticeGradedDim VOA.Moonshine.HeisenbergTwistedModuleDefect
    VOA.Moonshine.ZhuGenerated VOA.Moonshine.AutSigma VOA.Moonshine.Generation
    VOA.Moonshine.MoonshineLRLiftExtraAut VOA.Moonshine.MoonshineLRLiftXi
    VOA.Modules.ZhuVermaAnArchZeroModeLaw VOA.Modules.ZhuVermaAnArchVModQuot
    VOA.Modules.FiniteGenerationProof VOA.Modularity.C2GradedVanishing VOA.Modules.PoissonDescent
    VOA.Core.DeformationGraded VOA.Moonshine.SigmaExistZhu VOA.Huang.BuhlSpanningMain
    Mathlib.Algebra.DirectSum.Module
    Mathlib.Analysis.Complex.Basic
    Mathlib.Data.Finsupp.Order
    Mathlib.LinearAlgebra.Finsupp.LSum
    Mathlib.Tactic.Abel
    Mathlib.Tactic.LinearCombination
    Mathlib.RingTheory.TensorProduct.Finite Mathlib.LinearAlgebra.Eigenspace.Minpoly
    Mathlib.RingTheory.MvPolynomial.Homogeneous Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
    Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
    VOA.Core.SkewSymmetry VOA.Core.Skew VOA.Core.FieldOps
    Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
    Mathlib.RingTheory.MvPolynomial.EulerIdentity
    VOA.Classification.COne.PlusUnitaryReduce VOA.Moonshine.MoonshineCNGriessUntwistedBasis
    VOA.Modularity.ZhuAlgebraFinite VOA.Modularity.OmegaCentral VOA.Modules.ZhuVermaAnArchDLM3Zero
    Mathlib.LinearAlgebra.Eigenspace.Charpoly Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs Mathlib.Tactic.NormNum.Irrational
    VOA.Moonshine.AutFaithfulAssembly VOA.Moonshine.FrameCount VOA.Moonshine.ZhuGenLattice
    VOA.Classification.COne.PlusTwistCharacters
    VOA.Moonshine.MoonshineLRCommutantFinal
    VOA.Moonshine.MoonshineCNTraceBounds VOA.Modularity.SqModeLinear
    Mathlib.Data.Nat.Factorization.Basic Mathlib.Algebra.GroupWithZero.Units.Fintype
    Mathlib.NumberTheory.ModularForms.NormTrace
    Mathlib.RingTheory.PowerSeries.Derivative Mathlib.RingTheory.PowerSeries.Expand Mathlib.RingTheory.Int.Basic Mathlib.Algebra.BigOperators.Ring.Finset
    VOA.Moonshine.MoonshineCNGammaZeroCosets VOA.Moonshine.MoonshineLRConwayNortonFinal
    VOA.Moonshine.MoonshineCNRationalTraces Mathlib.NumberTheory.ModularForms.QExpansion
    Mathlib.NumberTheory.BernoulliPolynomials Mathlib.NumberTheory.ZetaValues
    Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion Mathlib.RingTheory.RootsOfUnity.Complex
    Mathlib.Analysis.Complex.LocallyUniformLimit Mathlib.Analysis.Analytic.IsolatedZeros
    Mathlib.Algebra.MvPolynomial.Funext Mathlib.Tactic.Algebra.Basic
    Mathlib.Algebra.Category.Grp.Injective Mathlib.Algebra.Lie.Weights.Killing Mathlib.Algebra.Lie.CartanExists Mathlib.Analysis.Normed.Module.Connected Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv Mathlib.Analysis.SpecialFunctions.Exponential
    Mathlib.NumberTheory.LSeries.HurwitzZetaValues Mathlib.Analysis.SpecialFunctions.ExpDeriv
    Mathlib.Analysis.Normed.Group.Tannery Mathlib.RingTheory.PowerSeries.Basic
    Mathlib.Analysis.Normed.Ring.InfiniteSum Mathlib.Analysis.Normed.Module.FiniteDimension
    Mathlib.LinearAlgebra.Matrix.DotProduct Mathlib.RingTheory.PowerSeries.Order Mathlib.RingTheory.PowerSeries.Inverse
    Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Determinant
    Mathlib.LinearAlgebra.Matrix.Nondegenerate VOA.Modularity.ZhuNormalization
    VOA.Modularity.ExpLogBinomial VOA.Modules.Translation
    VOA.Modularity.SqWeightSpanning VOA.Modularity.SqModeWeight VOA.Modularity.CuspDegeneration
    VOA.Modularity.CuspLimit VOA.Modularity.ZhuModularityCanonical Mathlib.RingTheory.SimpleRing.Matrix
    VOA.Classification.COne.McRaeO5bLaurent
    VOA.Huang.Convergence
    VOA.Huang.FusionC2
    VOA.Huang.VerlindeVacuumFusion
    VOA.Huang.SchurWeylDLMProofDensity
    VOA.Huang.FusionProductFiniteness VOA.Huang.FusionProductOrdinary VOA.Huang.PzTensorDecompPBW
    VOA.Huang.HKLLocRational
    VOA.Huang.HexagonCloseChart3
    VOA.Huang.HuangODEContra
    VOA.Huang.HuangODEIterate
    VOA.Huang.Intertwining
    VOA.Moonshine.HeisenbergTwistedModuleFieldComm
    VOA.Moonshine.LatticeTwistedScalar
    VOA.Modules.ContragredientClose
    VOA.Modules.LogTensorTargets VOA.Modules.LogModuleCategory
    VOA.Modules.OrdSubmodule VOA.Modules.AdmissibleSemisimpleDecomp
    Mathlib.CategoryTheory.Idempotents.Basic Mathlib.CategoryTheory.Monoidal.Braided.Basic
    Mathlib.CategoryTheory.Monoidal.CoherenceLemmas Mathlib.Analysis.Analytic.Binomial
    Mathlib.Analysis.Complex.HasPrimitives Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
    VOA.Moonshine.VnatAxiomsVir
    VOA.Huang.HKLRationalAssocSeries
    VOA.Modules.ZhuVermaAnArchVhatSkew
    VOA.Modularity.BuhlSpanningData
    Mathlib.CategoryTheory.Monoidal.Linear Mathlib.CategoryTheory.Preadditive.Schur Mathlib.Analysis.Complex.Polynomial.Basic
    VOA.Core.WeakAssoc VOA.Modules.Character VOA.Moonshine.TFormLattice VOA.Moonshine.SigmaExistGeneric)
fi
lake build "${targets[@]}"
out=$(mktemp -d "${TMPDIR:-/tmp}/monster-check.XXXXXXXX")
if [[ $mode == mirror || $mode == cfsg ]]; then
  python3 MoonshineCFSG/check_mirror.py
  cd MoonshineCFSG
  python3 "$here/Bridge/stage.py" "$PWD/MoonshineCFSG" "$out/src"
  if [[ $mode == cfsg ]]; then
    lake build MoonshineCFSG.MoonshineLRCFSGBridge
  else
    lake build MoonshineCFSG.MoonshineLRMonsterHeadline
  fi
fi
lake env bash "$here/check-modules.sh" "$out" "$mode"
