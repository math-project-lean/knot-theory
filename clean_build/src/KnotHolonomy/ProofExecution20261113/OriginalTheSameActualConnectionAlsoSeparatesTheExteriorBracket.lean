import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualConnectionAlsoSeparatesTheExteriorBracket

universe u

theorem the_same_actual_connection_also_separates_the_exterior_bracket :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let ad := ASDAdjoint.AdjointModel
  let φ := S.weight
  (∀ q : P, 0 < φ q) →
  ∀ (a b : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
  let v : Tensor 1 := fun q => φ q • b q
  ∀ (hv : CovariantSobolev.SmoothTensor ad v) (T c : Tensor 2),
    (∀ q w, T q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w) →
    (∀ (q : P) (x y : TangentSpace (𝓡 4) q),
      c q ![x,y] = originalAdjointCommutator (E.Fiber q) (a q ![x]) (b q ![y])) →
    let DA1 := AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv
    let val (p : ℕ) (U : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (U q)
    let sd := fun (U : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g
        (fun z => antisymmetricPart (U z)) q).toContinuousMultilinearMap
    let Tr := originalScalarMetricTrace E g
    (∀ q : P, DA1 q = T q + φ q • c q) ∧
    (∀ q : P, (φ q)⁻¹ • val 0 (-Tr T) q + val 0 (-Tr c) q =
      -CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun z => (φ z)⁻¹ • Tr DA1 z) 0 q) ∧
    (∀ q : P, (φ q)⁻¹ • val 2 (sd T) q + val 2 (sd c) q =
      (φ q)⁻¹ • val 2 (sd DA1) q) := by
  intro K d ν omega S G P E J g A D
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Aref Dref Tensor ad φ hφ a b DA v hv T c hT hc DA1 val sd Tr
  obtain ⟨hfull, hscalar⟩ :=
    the_actual_gauge_trace_is_the_negative_sum_of_the_two_normalized_rows S hφ a b DA hv T c hT hc
  refine ⟨hfull, hscalar, ?_⟩
  intro q
  let L := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 2) ad g q ASDDomains.coefficientBasis
  have hv2 : val 2 DA1 q = val 2 T q + φ q • val 2 c q := by
    change L (DA1 q) = L (T q) + φ q • L (c q)
    have hq : DA1 q = T q + φ q • c q := hfull q
    calc
      L (DA1 q) = L (T q + φ q • c q) := congrArg L hq
      _ = L (T q) + L (φ q • c q) := L.map_add _ _
      _ = L (T q) + φ q • L (c q) :=
        congrArg (fun z => L (T q) + z) (L.map_smul (φ q) (c q))
  let rows := nativeFirstRows (preferredOrientationSign G q)
  let exterior := fun z : NativePointRows => (WithLp.ofLp z).2
  have hrow (U : Tensor 2) : exterior (rows (val 2 U q)) = val 2 (sd U) q := by
    exact congrArg exterior
      (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S U q)
  have hnormalized :
      (φ q)⁻¹ • rows (val 2 T q) + rows (val 2 c q) =
        (φ q)⁻¹ • rows (val 2 DA1 q) := by
    rw [hv2, map_add, map_smul, smul_add, inv_smul_smul₀ (hφ q).ne']
  rw [← hrow T, ← hrow c, ← hrow DA1]
  exact congrArg exterior hnormalized

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let ad := ASDAdjoint.AdjointModel
  let φ := S.weight
  (∀ q : P, 0 < φ q) →
  ∀ (a b : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
  let v : Tensor 1 := fun q => φ q • b q
  ∀ (hv : CovariantSobolev.SmoothTensor ad v) (T c : Tensor 2),
    (∀ q w, T q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w) →
    (∀ (q : P) (x y : TangentSpace (𝓡 4) q),
      c q ![x,y] = originalAdjointCommutator (E.Fiber q) (a q ![x]) (b q ![y])) →
    let DA1 := AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv
    let val (p : ℕ) (U : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (U q)
    let sd := fun (U : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g
        (fun z => antisymmetricPart (U z)) q).toContinuousMultilinearMap
    let Tr := originalScalarMetricTrace E g
    (∀ q : P, DA1 q = T q + φ q • c q) ∧
    (∀ q : P, (φ q)⁻¹ • val 0 (-Tr T) q + val 0 (-Tr c) q =
      -CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun z => (φ z)⁻¹ • Tr DA1 z) 0 q) ∧
    (∀ q : P, (φ q)⁻¹ • val 2 (sd T) q + val 2 (sd c) q =
      (φ q)⁻¹ • val 2 (sd DA1) q) := the_same_actual_connection_also_separates_the_exterior_bracket.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualConnectionAlsoSeparatesTheExteriorBracket
