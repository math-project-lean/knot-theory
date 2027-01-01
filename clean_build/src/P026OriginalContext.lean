import P026OriginalSameTuple
import P026ActualBundle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OriginalContext
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open GG08Reentry1038

open GG08Reentry1033 GG08Reentry1038

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualOriginalNormalFiniteMeasure001

open Geometry.GG01


variable (hn : 0 < n) (anchor : Circle)

/-- Small generic storage for the unchanged simultaneous original witnesses. -/
structure C0Shape (TG TN TM T7 : Type*)
    (T8 : TG → T7 → Type*) (T5 : TG → T7 → Prop)
    (T11 : (g : TG) → TN → ℝ → TM → (D7 : T7) → T8 g D7 → Type*)
    (betaFn : T7 → ℝ)
    (P : (g : TG) → TN → ℝ → TM → (D7 : T7) → T8 g D7 → Prop) where
  g : TG
  nu : TN
  beta : ℝ
  mu : TM
  D7 : T7
  D8 : T8 g D7
  betaEq : betaFn D7 = beta
  D5 : T5 g D7
  D11 : T11 g nu beta mu D7 D8
  physical : P g nu beta mu D7 D8

def physicalCondition
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (nu : Measure ClosedBall4) (beta : ℝ)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn g D7) : Prop :=
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let := capFilledChartedSpace x d n hn
    let := capFilledIsManifold x d n hn
    ∃ (sigma : Measure (CapFilledCarrier x d n))
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n))
      (V : TopologicalSpace.Opens ClosedBall4)
      (gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn anchor g sigma nu W V ∧
      0 < beta ∧ beta < capAttachmentWidth x d ∧ beta ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g beta gX ∧
      ActualSameCapMetricRestrictions x d n S hn g D7.charts.beta gX ∧
      GG08Data.actual1049RegularLaw x d n S hn g D7 D8 gX ∧
      mu = actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧ mu (actualTwoCapDivisor x d S.completion) = 0 ∧
      Measure.IsOpenPosMeasure mu

/-- One physical R013 tuple and ONE GG07 selection, made before hReduction. -/
abbrev C0 := C0Shape
    (∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (Measure ClosedBall4) (Measure (ActualTwoCapAttachment x d S.completion))
    (GG07Data x d n S hn)
    (fun g D7 => GG08Data x d n S hn g D7)
    (fun g D7 => GG05Data x d n S hn g D7.charts.beta)
    (fun g nu beta mu D7 D8 => GG11Data x d n S hn g nu beta mu D7 D8)
    (fun D7 => D7.charts.beta)
    (physicalCondition x d n S hn anchor)

theorem C0_nonempty (hS : S.GeometryConditions)
    (hInput : SourceEndpointContracts.Task0306.Input)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S) :
    Nonempty (C0 x d n S hn anchor) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨_integ,g,sigma,nu,W,V,beta,gX,mu,phys,hb,hw,hi,res,meas,fin,nul,pm,
    _D2,_D3,_D5,_D4,D7,D8,betaEq,D5,resD,slots,⟨D11⟩⟩ :=
    P026OriginalSameTuple.exists_original_C0 x d n S hS hn hInput hAb pos anchor
  refine ⟨⟨g,nu,beta,mu,D7,D8,betaEq,D5,D11,?_⟩⟩
  exact ⟨sigma,W,V,gX,phys,hb,hw,hi,res,resD,slots,meas,fin,nul,pm⟩

/-- This original selection is made once, with no hReduction/Ttop/solution
input. All later outputs will be functions of the same selected context. -/
def originalC0 (hS : S.GeometryConditions)
    (hInput : SourceEndpointContracts.Task0306.Input)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S) :
    C0 x d n S hn anchor :=
  Classical.choice (C0_nonempty x d n S hn anchor hS hInput hAb pos)

/-- Original completed end-data supplier, independent of the late reduction. -/
def originalD20 : GG20Data x d S anchor :=
  GG20Data.ofOriginal x d S anchor (fun side => GG19Data.ofOriginalBoundary S side anchor)

#print axioms C0_nonempty
#print axioms originalC0
#print axioms originalD20
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OriginalContext
