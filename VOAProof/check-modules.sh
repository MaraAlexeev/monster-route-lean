#!/usr/bin/env bash
# Internal driver. Run under lake env from the upstream workspace.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?}; mode=${2:?}
mkdir -p "$out"
out=$(cd "$out" && pwd)
compiler="$(lean --print-prefix)/bin/lean"
"$compiler" --version | tee "$out/report.txt"
grep -q 'version 4.35.0-rc3,' "$out/report.txt" || { echo 'Expected LeanVOA v1.1 toolchain' >&2; exit 1; }
export LEAN_PATH="$out:$LEAN_PATH"
check() {
  local name=$1
  echo "Checking $name" | tee -a "$out/report.txt"
  "$compiler" -j1 -o "$out/$name.olean" "$name.lean" 2>&1 | tee -a "$out/report.txt"
}
root="$here/.."
local_src="$here"
if [[ $mode == mirror || $mode == cfsg ]]; then
  root="$out/src"
  local_src="$root"
fi
cd "$root"
check Route
check Lattice
cd "$local_src"
for m in Powers Start Extension Currents Fixed LatticeAut Distinguish Reduction Alcove ShiftAut \
  Regular Cycles Neighbour ShiftLattice Dual SelfDual Factor ShiftStep Certificate Gram Identify \
  Isometry Sectors Characters Normal Frontier Transport Reverse Separation InvolutionMaps CyclicSectors SimpleRoots StartSemisimple; do check "$m"; done
if [[ $mode != core ]]; then
  for m in MoonshineStep TwistedLowering TwistedSimple TwistedWeights Inversion Boundary Endpoint Recognition Distance \
    Classes Orbifolds InversionEdge Membership CurrentSpectrum FiniteQuiet ThermalBound CharacterBound \
    ShiftWeights ShiftModels LowCharge Character24 Rigidity24 PrimaryTrace QuadraticCurrent Killing24 \
    SolvableTrace SecondTrace CurrentTrichotomy Heisenberg24 GroundStates Charges24 Sugawara24 ChargeNorm ChargeProducts OppositeCharges Shell24 ChargeLattice ShellIsometry \
    Quintic Divergence ShellMoments ShortGeneration KissingFace KissingAxes AxisCoordinates ShellPerfect \
    IntegralCoordinates BinaryShadow CodeBridge WeightTable Dodecad Pentagons Biplane Design Labels GolayUnique LeechUnique \
    LeadingAlgebra CocycleSplit NormalizeLines ChargeRecursion OscillatorSpan MatchedCurrents ParallelStates PairingMatch Reconstruction \
    VacuumCopies ModuleVacuum JointSpectrum ModuleOscillators IntegralSpectrum HighestCharge LatticeCopies ConcreteLattice \
    FactorialSequences OddFunctional ParityQuotient OddTorsion OddBound PairSequences FiniteRows RowSupport FixedCofinite MoonSummand LeechCofinite \
    RouteMembers QuietInversion ShiftLift ShiftSelection FockCriterion CanonicalRoute \
    BottomModes LiftBottom ZhuCopies FiniteZhu ZhuDimension MoonZhu \
    ZhuFrames TrialityCover FrameCover WeightTwoTest \
    ShiftGrading ShiftFields ShiftDelta ShiftFormula ShiftSupport ShiftEnergy ShiftRealization \
    MomentumTranslation SectorCharts SectorProjection SectorMap SectorExponentials \
    ExponentialGeneration SectorClosure SectorGluing \
    ShiftCreation ShiftIterate IntegralShift ShiftInterpolationNodes ShiftPolynomial ShiftBounds \
    ShiftIdentity ShiftEigenspaces FractionalJacobi ShiftJacobi ConstructedMoves ExplicitRoute \
    PositiveTrace GradedZhu LeechLines TraceFrame TraceCriterion SixthRelation RationalEnergy FrameEnergy \
    VirasoroSix FixedSix MoonPrimary PrimaryDescent OrbitSix NeutralSix LineTrace TraceRoute \
    InvariantPairs OrbitPairs ShellAverage ShellRelation \
    PolynomialMoments ShortExpansion MixedMoments ShellPolynomial \
    NormalPair QuadraticPolynomial RaisePolynomial CompareShell MoonAttainment \
    HomogeneousJordan FixedTorus StableCartan LieFlow CartanRegular CartanOrbit CartanConjugacy CurrentCartan LatticeCartan \
    RootLines RootIsometry RegularCartan Chamber RootBlocks RootReturn CurrentRoots UnrestrictedOrder OptimalRoute \
    DoubleCover OddPair OddProduct DoubleRigidity PullTwist MoonDouble InversionRecognition \
    TwistDegree TwistWeights TwistRelation GroundWords GroundCosets GroundRead GroundTransfer TwistIterate JointSpan JointSimple GroundLift InversionUnique \
    LeechAction LeechPeriod LeechLifts MoveCoordinates FiniteSources \
    JointProducts ProductSpaces PhaseSpan PhasePairs ReturnLine CyclicGraph PairedRigidity \
    PrimitiveMatch CyclicRigidity OneIntertwiner FirstSector GeneratorTest \
    FractionalDegree FractionalIterate TwistTuple TwistSeparation BottomReadings TwistDescent TwistBound FiniteTargets \
    SectorGap EigenFrame TwistEnergy TwistRaise EnergyBounds OppositePhase \
    TurnTest ExactSpectrum LeechEnergy CurrentTrace PrimePhases PrimeEnergy PrimeLevels \
    SharedReading ReadingRigidity ZeroReading TwistReading CoefficientRoute \
    ReverseIterate RelativeEnergy RelativeLevel CurrentShift GroundPropagation ChargePair \
    InvariantCharges CurrentDescent InvariantWords SeparateFamilies ChargeCharacters \
    RotationFamily TwistOrbit ChooseTwist OrbitRoute \
    TableJacobi TableWords TableClosure TableGraph FiniteTable TableCriterion TableRoute \
    SignReading EvenReading OddReading SignEnergy MoonPairing SpinTrace TraceAverage \
    SignOperator TraceShell SignExclusion SignRoute \
    GeneratorPower ChangeGenerator RationalTurns LatticeTurns ClassRoute \
    QuadraticDiff QuadraticContract QuadraticPowers QuarticTrace QuarticShell QuarticBound ShellCoordinates AngleObstruction \
    AngleMultiplicity TotientLimit PrimitiveBlocks BlockDecomposition WholeSpectrum \
    RootSums IntegerAngles EnergyCheck EnergyHints PoolCheck \
    SpectrumTree Spectra01 Spectra02 Spectra03 Spectra04 \
    Spectra05 Spectra06 Spectra07 Spectra08 Spectra09 \
    Spectra10 Spectra11 Spectra12 Spectra13 Spectra14 \
    Spectra15 Spectra16 Spectra17 Spectra18 Spectra19 \
    Spectra20 AllSpectra StrictEnergy PositiveTurns FrameShape \
    FrameEnergySum FrameCondition UnitGrid GridRoute \
    SeparateBlocks GroundAction GroundTrace TraceSeparation TraceTests GroundTransport MoonTraceTests FiniteTraces \
    CurrentReflection ChargeReflection ReflectedSector TwoCircles ReflectionRoute OppositeCurrents IsotropicLabels \
    OppositePartner NeutralPlane ChargeSymmetry ChargedCopies ChargedEnergy FrickeExtension \
    GridPrimitive GridAssociator GridBraiding PeriodCorrection CocycleDescent GluePeriods ProjectiveFields GluedLocality GluedGrading GluedVOA CircleSummands GlueTrace GluedReflection GluingRoute \
    HeatProfile ShiftedMoments LambertScale LambertLimit ThermalCoefficients SeriesReading FormalRows LimitRows RepeatSeries ThermalSeries FractionalBracket \
    LevelCycle TraceDelay ShiftSides ModeTrace SideSeries CircleTrace Ward \
    SquareHeads HeadProduct ScaleHead FilteredCircle CuspProduct CircleWindow FullWindow WindowRows SpanProduct LimitProduct TraceRank UniqueTwist HolomorphicZhu OneTurn \
    CyclicKernel CentralizerLift CommutingInversion CoprimeLift CyclicSupport OddCommon MixedEnergy MixedReflection MixedRoute \
    RowIsolation UniversalRatio DiskSeries InitialRatio WindowEquations FiniteReading EnergyReading EnergyCases \
    ColdLimit ColdRatio ColdReading Propagate UniversalWard CommonDenominator ScalarSolution NumericalExistence \
    LevelRecurrence CharacterLevels CharacterTest CurrentReading PowerReadings ReturnPeriod PrimeReturns \
    InsertedWard TwiningRows TwiningTrace SimpleWard HotTrace TurnTemperature \
    ScaleRows PeriodIdentity LambertRotation PeriodSum AxisExchange ReadSlope ExactSpacing \
    RadialFive SignedLines PeriodSearch \
    Period01 Period02 Period03 Period04 Period05 Period06 Period07 Period08 Period09 Period10 \
    Period11 Period12 Period13 Period14 Period15 Period16 Period17 Period18 Period19 Period20 \
    AllPeriods NoQuarter FifthAngles FullPeriod SearchCoverage LatticeEigenvalue EveryReturn ReturnCriterion \
    ReadCharacter PoleWeight CuspGeometry MoonCusp \
    CommonGrid LevelMoon PoleRates SignGap \
    CuspRates ReplicationBound SimplePoles \
    HalfPhase EvenPoles \
    OddFunction NoHalf \
    FirstTerm PrimeMarks DeltaOrder UnitOrder PoleGroup NoZero \
    FrickeLaw \
    BranchDetection Nonextension \
    GeneratorSectors PowerSectors \
    StripTransport StripSeed StripProduct TwistDenominator \
    StripComparison SourceTower PowerSector CoprimeCrossing ChargedSectors \
    PartialExtension MixedCurrents MixedSelf MixedExchange MixedHalf \
    AxisLocality \
    OddOrders \
    ReverseHalf ReverseRoute MixedAdmissible PlusRelations PlusModules PlusTest OddOrbifold PlusRoute \
    LeadingReturn PrimeFrameMove \
    HalfJacobi HalfFields HalfQuotient HalfCyclic HalfGrading HalfSeed HalfColumn \
    ThreePoint \
    MixedJacobi MixedLevel ColumnFactor LineTurn \
    OrderChange \
    ColumnAssembly ThinMove MixedConstruction RawRegularity HalfInterpolation HalfReturns ProbeResponses \
    ProbeJacobi HalfForecast ProbePassage MixedRawTest RawOdd LineIndependence \
    DescendantChange \
    DescendantSeries \
    InsertionModes \
    ShiftSummation \
    MovingTranslation \
    ExtremeDiagonal \
    DescendantTranslation \
    AssembleModes \
    HalfPascal \
    HalfSkew \
    HalfAssoc \
    HalfWeak \
    ProbeObserved \
    ProbeOrder \
    ProbeCriterion \
    InvolutionDescent \
    InvolutionAscent \
    SparseCofinite \
    MixedZhuOnly \
    VerticalSeries \
    ReadDegree \
    VerticalModes \
    SectorReturns \
    FixedPowerModule \
    ColumnHom \
    HorizontalOperator \
    RestrictedForm \
    DerivativeResidue \
    NoHiddenCurrent \
    ActivePhases \
    NeutralRegularity \
    ReturnCircles \
    MixedNeutral \
    OldReturns \
    GradedReturns \
    WeightReturns \
    NeutralWindow \
    MixedWindow \
    SilentPairs \
    SkewPair \
    ShortPhases \
    FirstSwap \
    RemoveDual \
    SeedClosure \
    SeedFields \
    SeedVOA \
    SeedCycle \
    SeedLine \
    OneCurrent \
    CurrentField \
    SeedSimple \
    SeedOperator \
    SeedBridge \
    SeedCompare \
    OperatorRoute \
    SeedDual \
    MirrorField \
    ReadAll \
    SwapExpansion \
    FirstExpansion \
    TestedCoefficient \
    CancelTurns \
    ReturnWeights \
    ByColumn \
    ReturnSpan \
    OrdinarySkew \
    FirstAxis \
    MiddleReading \
    GenuineReturns \
    MirrorCycle \
    MirrorSquare \
    VacuumArrow \
    TwoArrows \
    StaticCircles \
    CommonForm \
    LastExpansion \
    FiniteReturnTest \
    IdentifyReturns \
    AllReturns \
    AxisPair \
    AxisProduct \
    Outgoing \
    OutgoingProducts \
    ReadPair \
    StaticExact \
    StaticCompare \
    StaticPlus \
    OldEmbedding \
    SeedStatic \
    SixRoute \
    NormalizedReturns \
    ReturnConsequences \
    FiniteWindow \
    BothDirections \
    BoundedPair \
    DecodeReturn \
    InteriorBlock \
    ZeroTwist \
    InteriorModes \
    AxisGrid \
    ProjectedReturns \
    FirstColumn \
    CrossBinomial \
    InteriorResidue \
    ChargedInterior \
    ProbePhase \
    CrossIterate \
    ReverseFixed \
    NeutralExpand \
    FixedTest \
    InteriorFixed \
    OriginalRow \
    AllRows \
    StaticWindow \
    QuietWindow \
    OpenSquare \
    ExponentialTail \
    TailBinomial \
    TailOrders \
    TailIterate \
    TailSkew \
    TailPhases \
    TailControl \
    TailFinite \
    TailGeneration \
    MovingBound \
    CyclicRows \
    PrimeDescent \
    FixedRestriction \
    CyclicDescent \
    SquareWindow \
    ColumnArrows \
    ColumnField \
    ColumnGrading \
    ColumnFixedJacobi \
    ChargeForced \
    ColumnUnique \
    ResolveColumn \
    FirstJacobi \
    FaithfulVector \
    VacuumReturn \
    VacuumPhase \
    ForwardExpand \
    LiftReturn \
    ReturnReading \
    ExactReturns \
    IsolateRow \
    SimpleColumn \
    ColumnRotation \
    SelectColumn \
    ColumnSpectrum \
    BackProjection \
    ReverseColumns \
    TerminalModes \
    TerminalJacobi \
    MixedTerminal \
    MiddleColumn \
    TaylorJets \
    FocusColumn \
    MoveJets \
    FuseJets \
    NativeJacobi \
    NativePascal \
    NativeSkew \
    NativeAssoc \
    NativeWeak \
    FinishJets \
    ObserveJacobi \
    OrderedColumn \
    OrderedTerminal \
    OrderedMiddle \
    FlipJets \
    SlideResidue \
    ResidueBounds \
    ResidueWords \
    FirstResidue \
    UnwrapResidue \
    ResidueBalance \
    SecondResidue \
    InnerResidue \
    DeepResidue \
    PropagateResidue \
    MovingColumn \
    MovingMiddle \
    QuasiWard \
    QuasiRead \
    QuasiLast \
    QuarterSum \
    ExchangeFour \
    PrimaryPair \
    ContractPair \
    ExchangeFixed \
    HorizontalOrder \
    FoldFour \
    PhaseInduction \
    JetDerivative \
    JetAffine \
    MovingFour \
    PairReadings \
    ReadAdd \
    PairTranslation \
    PairFits \
    PrimaryFits \
    WardJets \
    InsertedPair \
    LeechWindow \
    FusionRows \
    FusionLive \
    FusionSquare \
    FusionRoute \
    OppositeTensor \
    TensorScalar \
    CoprimeBraiding \
    PhaseProduct \
    PhaseJoin \
    PhaseAxes \
    SlitDiscs \
    FractionalLaurent \
    ChannelResidue \
    ChannelShift \
    ChannelTerms \
    ChannelJacobi \
    RadialCover \
    FuchsianSlit \
    OrdinaryEquation \
    ChannelSkew \
    BinomialTurn \
    ChannelOrdinary \
    SkewValue \
    ForwardChannels \
    OrdinaryPaths \
    IntertwinerSkew \
    BraidedSupport \
    ProductPaths \
    PhaseResidue \
    PhaseJacobi \
    TensorChannels \
    WeightCoset \
    CurrentSquare \
    RowAction \
    RowGround \
    MixedFields \
    TensorInduce \
    TurnEigen \
    TensorRows \
    TensorRoute \
    InducedFields \
    RowSum \
    OrbitModes \
    ChannelPieces \
    OrbitJacobi \
    OrbitPhase \
    OrbitTransport \
    TensorReturns \
    SimpleReturns \
    ReturnSupport \
    AxisUnit \
    OrbitModule \
    PrescribedModule \
    RestrictArrow \
    FullReturns \
    ColumnTensor \
    PairVector \
    RecoverDiagonal \
    PairStress \
    OrderedGrid \
    OrderedStress \
    FusedStress \
    TotalTranslation \
    TestTranslation \
    SourcePair \
    DescendantPair \
    DecodePair \
    ActualPair \
    BaseRead \
    OutCell \
    OriginalOrder \
    LateOrder \
    LateLinear \
    OriginalArrow \
    BaseOrder \
    LateBase \
    InteriorPairs \
    DistinctPairs \
    DistinctCriterion \
    SignReturn \
    DistinctRoute \
    SignClass \
    RecognizeSign \
    SimpleModels \
    SimpleBottom \
    HalfRetain \
    HalfRead \
    PlusRead \
    PointedOrbit \
    CyclicInduction \
    LiftVacuum \
    BottomAtom \
    TrivialTops \
    OrdinaryRegular \
    PlusInduction \
    ColumnLabels \
    ColumnCells \
    ColumnComplete \
    CellModels \
    SourceAxis \
    ColumnAxes \
    TensorMiddle \
    InvertedCollision \
    InvertedSimplex \
    InvertedIterate \
    OppositeIterate \
    OppositeProducts \
    OppositeJacobi \
    DualShift \
    OppositeField \
    DualSeparation \
    VacuumRegular \
    SingleProducts \
    FiniteClifford \
    GradedRestriction \
    RestrictSimple \
    IntegralOrbit \
    LineClifford \
    SimpleLoops \
    ComplementaryAxes \
    SeedOrbit \
    CentralFields \
    CentralVacuum \
    OrdinaryComparison \
    PullAxis \
    Exhaustion \
    TransverseRoute \
    CyclicQuotient \
    OppositeGrading \
    DualTwist \
    DualSimple \
    InverseRows \
    OppositePole \
    FrickePoles \
    ShortOpposite \
    OppositeLive \
    OrbitGeneration \
    OrbitSpectrum \
    AxisWeights \
    MarkedAxis \
    EnlargeTwist \
    PullPair \
    CellScalar \
    OrdinarySum \
    OrdinaryGrades \
    OrdinaryPlacement \
    OrdinaryReading \
    GroundFromUnit \
    PairedAxes \
    KnownPower \
    Calibrate \
    AlignColumn \
    ExtendOpposite \
    RotatePair \
    ExchangeLift \
    ProductPhase \
    MatchReturns \
    GridOpposites \
    GridPoles \
    ChargedSupport \
    ChargedLead \
    CalibratedAxes \
    SelectAxes \
    LeechInput \
    ReadAxes \
    JoinReads \
    JoinedPlacement \
    PlusOrdinary \
    OrdinaryRoute \
    TwoOscillators \
    OscillatorSpace \
    OscillatorModes \
    CurrentPeaks \
    ExactMomenta \
    OrdinaryRecognition \
    GridSpace \
    GridPlacement \
    NeutralPlacement \
    RowPlacement \
    RoomConditions \
    OscillatorDegree \
    AlgebraPieces \
    OrdinaryObjects \
    OrdinaryEigen \
    OrdinaryProduct \
    OrdinaryAxis \
    UngradedInput \
    OrdinaryChange \
    AmbientSeries \
    UngradedRecognition \
    RoomAxes \
    GiveSummands \
    RoomPair \
    RoomRoute \
    OrdinaryDictionary \
    AmbientAssociation \
    OrdinaryTensor \
    TensorRecognition \
    RoomGrades \
    RightOscillators \
    RoomLaws \
    ColumnCorrespondence \
    ChargedPairs \
    NormalOscillators \
    PrimeRays \
    PrimePhasesSum \
    UpperPrimitive \
    SplitFourier \
    WeightTwoPeriod \
    TorsionPairing \
    HorizontalMeans \
    PrimeResidueIdentity \
    PrimeCharacterDepth \
    TorsionLattice \
    DiskTail \
    TorsionSections \
    LambertLines \
    HorizontalLattice \
    LambertCut \
    StripLift \
    LambertModel \
    LatticeModel \
    ScalarCharacters \
    ModuleGrades \
    QuietPrime \
    HolomorphicInversion \
    ReflectingWeight \
    ModuleCharacters \
    ThreeForms \
    ThreeLabels \
    ThreeSpan \
    PrimeCurrent \
    RecoverSplit \
    ThreeNormalize \
    ThreeRelations \
    AxisHeat \
    ThreeSupports \
    ThreeProbes \
    CommonLabel \
    ThreeTests \
    ForceInversion \
    PointTests \
    DistinctTests \
    FourierProbes \
    ReadGrades \
    TracePieces \
    ActualTests \
    ThreeExtensions \
    CubeKernel \
    CubePermutation \
    CurrentFromExtensions \
    CubeLabel \
    CubeInversion \
    LayerDecomposition \
    SourceTrace \
    CubeGrades \
    FusionShift \
    GradedCube \
    FusionEntry \
    TensorCube \
    CubeSelection \
    PinnedGrid \
    FusionLines \
    AxisModular \
    NaturalGrade \
    GradeTensor \
    FusionDetect \
    GradeProject \
    GradeAction \
    GradeSection \
    FusionApplication \
    GradeReduction \
    WeightTransfer \
    PositiveRestriction \
    PositivePower \
    GradeContract \
    GradeVacuum \
    GradeHorizontal \
    PositiveInduction \
    LogImages \
    LogRestriction \
    LogPoints \
    GaloisProjection \
    GaloisPieces \
    GaloisAction \
    RowCommutant \
    RowRatio \
    RegularUnit \
    RowAxis \
    RowTranslate \
    RowPrimitive \
    RowTrace \
    RowLabels \
    RowPinned \
    RowHorizontal \
    RowNormal \
    RowActual \
    RowComplete \
    SourcePhases \
    SourceDecomposition \
    SourceDistinct \
    SimpleShift \
    SimpleOrbit \
    SimpleInduction \
    OrdinaryInduction \
    VacuumRows \
    LogExact; do check "$m"; done
fi
if [[ $mode == mirror || $mode == cfsg ]]; then check WithGeneration; fi
if [[ $mode == cfsg ]]; then check WithCFSG; fi
python3 "$here/audit.py" "$out/report.txt" "$mode"
echo "Finished $mode. Report and compiled modules are in $out"
