import Both938NativeGate
import Incoming920SmallBoxV3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk

structure GG05Data (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (gamma:ℝ) : Prop where
  incoming : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
      b.2.val<gamma → Incoming933SignedNativeWindow x d n S hn gamma p a
  outgoing : letI:=S.completion.ambientCharts
             letI:=S.completion.ambientManifold
             ∀(p:Completion.Surface d.disk) (a:axisPlane),a.val∈(S.atlas.charts p).chart.chart.source →
    ∀b:UnitS3 × capAttachmentTimeOpen x d,(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b →
      b.2.val<gamma → Outgoing933SignedNativeWindow x d n S hn g gamma p a

theorem GG05Data.ofRegistered (hS:S.GeometryConditions) (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (β:ℝ) (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (D3:GG03Data x d n S hn g β):GG05Data x d n S hn g β:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 have D:=Registered921SourceDeckFour.ofRegistered x d n S hS hn k g sigma nu W V β phys D3
 constructor
 · intro p a ha b hb below
   exact incoming933_at_source_neighborhood x d n S hn β p a
     (incoming920_smaller_source_box x d n S p a ha)
     (incoming920_same_registered_window x d n S hn β p a (D.incoming p a ha b hb below))
 · intro p a ha b hb below
   exact outgoing933_from_registered_window x d n S hn g β p a (D.outgoing p a ha b hb below)
theorem GG05Data.original04BView (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (β:ℝ) (N:GG05Data x d n S hn g β):GG04BData x d n S hn g β:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  constructor
  · intro p a ha y hy below
    obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,_dd,_ρ,_hpos,_hρ,_sc,packet⟩:=N.incoming p a ha y hy below
    refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,?_⟩
    intro q
    obtain ⟨A,hA⟩:=packet q
    exact ⟨A,hA.1⟩
  · letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    intro p a ha y hy below
    obtain ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,_dd,_src,packet⟩:=N.outgoing p a ha y hy below
    refine ⟨r,hr,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,?_⟩
    intro q
    obtain ⟨A,hA⟩:=packet q
    exact ⟨A,hA.1⟩
theorem exists_GG05Data_original_C0 (hS:S.GeometryConditions) (hn:0<n) (_hInput:SourceEndpointContracts.Task0306.Input)
    (_hAb:KnotHolonomy.FullContracts20261013.EndpointIndexContracts.AbelianBoundary S) (pos:PositiveNormalConvention S) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀p:Completion.Surface d.disk,
      0<n ∧ (n:ℝ)*(x.omega:ℝ)=((S.atlas.charts p).ell:ℝ)) ∧
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧ mu (actualTwoCapDivisor x d S.completion)=0 ∧ Measure.IsOpenPosMeasure mu ∧
      GG02Data x d n hn S g gamma ∧
      GG03Data x d n S hn g gamma ∧ GG05Data x d n S hn g gamma ∧ GG04BData x d n S hn g gamma :=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3⟩:=
    exists_GG03Data_actual_same_witness x d n S hS hn pos k
  have N:=GG05Data.ofRegistered x d n S hS hn k g σ ν W V β phys D3
  exact ⟨fun p=>⟨(S.atlas.charts p).positive_order,(S.atlas.charts p).original_cover_integrality⟩,
    g,σ,ν,W,V,β,gX,μ,phys,hβ,hw,hb,res,meas,fin,nul,pm,D2,D3,N,
    GG05Data.original04BView x d n S hn g β N⟩

#print axioms GG05Data.ofRegistered
#print axioms GG05Data.original04BView
#print axioms exists_GG05Data_original_C0
end KnotHolonomy.ContractRevision20261117.SourceForward0306
