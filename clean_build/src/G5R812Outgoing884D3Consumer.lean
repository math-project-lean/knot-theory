import G5R812Outgoing884Punctured
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff



open GC03 GC06

theorem outgoing884_D3_registered_pairs (hn : 0<n)
    (g : ∀_z : CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β : ℝ)
    (D3 : GG03Data x d n S hn g β) (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (k0 : UnitS3 × capAttachmentTimeOpen x d)
    (at0 : (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0)
    (inside : k0.2.val<β) :
    ∃r : ℝ,0<r ∧ ∃U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃δ : ℝ,0<δ ∧ ∃hd : δ≤r,∃W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧
    (∀q,(F q).val.val.1.2.val<β) ∧
    ∃L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    ∃emb : IsOpenEmbedding (fun q => (L q).val.2),
      (∀q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
      Original829InverseData hd U W E F L (fun z : ActualOutgoingFilledSeam x d n => z.val.2)
        (range (capBranchInclusion x d n)) ∧
      ∀(q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4),
        es.symm (originalBoxPos q₀)∈(outgoing884Pair x d n hn a δ L emb q₀ es et).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,_H,_paths,_invpath,_d0,δ,hd,le,W,ow,wu,F,ag,act,L,_ol,op,
    agree,_post,_sc,_ax,_im,_deck,_rep,_src,_dist,inv,_att,_comp,_uniq⟩ :=
    D3.outgoing p a ha k0 at0 inside
  refine ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,inv,?_⟩
  intro q₀ es et
  exact (outgoing884_center x d n hn a δ L op q₀ es et).1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
