import Posted869SquaredGermV2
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
open SourceOpenCollarGluing SourceActualIncomingAttachment001
open SourceCapFilledHausdorff SourceCapFilledCompact
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
open SourceCapFilledDeckPeriod SourceCapFilledDeckSmooth
def Outgoing869PhysicalSquaredCoordinates (hn:0<n) (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane):Prop:=
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧ ∃E:punctBox (a:=a) (R:=r) ≃ₜ U,
  ∃ _H : Outgoing794Posting x d n S p a r U E,
  ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
  ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W, (∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧
    (∀q,(F q).val.val.1.2.val<β) ∧
  ∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),IsOpenEmbedding (fun q=>(L q).val.2) ∧
    (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    Original829InverseData hd U W E F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    (∀(e:GC03.Coord 4 ≃L[ℝ] Model 4) (K:Set (GC03.Coord 4)),IsCompact K →
      K⊆e ⁻¹' (range (originalBoxPos (a:=a) (R:=δ))) →
      ∃r₀>0,∀q:axisBox a δ,e.symm (originalBoxPos q)∈K →
        ∀w∈ e ⁻¹' (range (originalBoxPos (a:=a) (R:=δ))),dist w (e.symm (originalBoxPos q))<r₀ →
          let D := fun u v:axisBox a δ =>
            ambientIntrinsic (𝓡∂ 4) g (range (fun t=>(L t).val.2)) (L u).val.2 (L v).val.2
          let f := posted869Squared e originalBoxPos D q
          ContDiffAt ℝ ∞ f w ∧ ∀v:GC03.Coord 4,v≠0 → 0 < fderiv ℝ (fderiv ℝ f) w v v)
theorem gg04b_869_registered_actual_squared (hS:S.GeometryConditions) (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β:ℝ)
    (D3:GG03Data x d n S hn g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0) (inside:k0.2.val<β):
    Outgoing869PhysicalSquaredCoordinates x d n S hn g β p a:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,H,_paths,_invpath,_d0,δ,hd,le,W,ow,wu,F,ag,act,L,_ol,op,agree,_post,_sc,_ax,_im,deck,_rep,_src,dist,inv,att,_comp,_uniq⟩:=D3.outgoing p a ha k0 at0 inside
  refine ⟨r,hr,U,ou,E,H,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,inv,?_⟩
  intro e K hK insideK
  exact posted869_squared_germ x d S p e originalBoxPos
    (original786_fullBox_openEmbedding a δ).isOpen_range _ dist.2 hS K hK insideK
#print axioms gg04b_869_registered_actual_squared
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
