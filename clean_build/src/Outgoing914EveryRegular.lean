import Outgoing914OriginalGermsV2
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001



open SourceCapCoverChartReadback SourceActualCapCyclicCover
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts
open SourceCapBranchedTopology
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4



/-- Every true off-divisor point of the original outgoing chart selects its
actual regular-sheet centre; there is no free regular chart or sheet lift
as a SOURCE premise. Frame normalization is displayed on the physical map. -/
theorem outgoing914_every_original_regular (hn:0<n) (r:capInteriorOpen x d n hn)
  (e:GC03.Coord 4≃L[ℝ]E4) (z:GC03.Coord 4):
  letI:=capInteriorEuclideanChartedSpace x d n hn
  let R:=outgoing870ChartPartial x d n hn r
  let j:=outgoing877CoordinateChart x d n hn r e
  let W:=fun v:E4=>(capBranchedProjection x d n (j (e.symm v))).val
  z∈j.source → j z∉range (capBranchInclusion x d n) →
  ∃(s:capInteriorOpen x d n hn)(a:CapCyclicComplementCover x d n),
    s=R.symm (e z) ∧ s.val=j z ∧ s.val=Sum.inl a ∧
    let C:=outgoing870ChartPartial x d n hn s
    let T:=C ∘ R.symm
    let B:=(actualBallAmbientChart (capCoverBallProjection x d n a)).ambient
    W (e z)∈B.source ∧ T =ᶠ[𝓝 (e z)] B ∘ W ∧ W =ᶠ[𝓝 (e z)] B.symm ∘ T ∧
    DifferentiableAt ℝ T (e z) ∧ DifferentiableAt ℝ W (e z) ∧
    (fderiv ℝ T (e z)).det=(fderiv ℝ B (W (e z))).det * (fderiv ℝ W (e z)).det :=by
 letI:=capInteriorEuclideanChartedSpace x d n hn
 intro R j W hz off
 let s:=R.symm (e z)
 have eq:s.val=j z:=rfl
 have reg:∃a:CapCyclicComplementCover x d n,s.val=Sum.inl a:=by
   cases v:s.val with
   | inl a => exact ⟨a,rfl⟩
   | inr b => exact False.elim (off ⟨b,by rw [←eq,v];rfl⟩)
 obtain ⟨a,ha⟩:=reg
 have yr:e z∈R.target:=by
   have h:e z∈(outgoing870InverseChartPartial x d n hn r).source:=hz.2
   rwa [outgoing870_inverse_chart_source] at h
 have ys:R.symm (e z)∈(outgoing870ChartPartial x d n hn s).source:=mem_extChartAt_source s
 refine ⟨s,a,rfl,eq,ha,?_⟩
 exact outgoing914_double_chart_germs x d n hn r s a ha e (e z) yr ys
#print axioms outgoing914_every_original_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
