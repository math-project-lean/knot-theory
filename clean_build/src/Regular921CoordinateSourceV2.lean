import Regular921OriginalSourceV2
noncomputable section
set_option autoImplicit false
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
open Geometry.GG02 GC03 GC06

namespace Geometry.GG02
open GC03 GG01 GG25Canonical
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint

theorem registered921_coordinate_regular_source
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a:axisPlane} {r δ:ℝ} (hd:δ≤r) {U W:Set M}
    {E:punctBox (a:=a) (R:=r) ≃ₜ U} {F:punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L:axisBox a δ→M} {K:M→N} {div:Set N}
    (inv:Original829InverseData hd U W E F L K div) (emb:IsOpenEmbedding (K ∘ L))
    (p:Completion.Surface d.disk)
    (source:∀v:punctBox (a:=a) (R:=r),origPunctPos v∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (q₀:axisBox a δ) (es:Coord 4 ≃L[ℝ] Model 4)
    (j:OpenPartialHomeomorph (Coord 4) N) :
    let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
    let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
    let P:=coordinate880Partial q₀ s hs (K ∘ L) emb j
    ∀y∈P.source,j (P y)∉div→∃q:axisBox a δ,
      originalBoxPos q=es y ∧ K (L q)∈j.target ∧ j (P y)=K (L q) ∧
      q.2.val≠0 ∧ es y∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart :=by
  intro s hs P y hy reg
  obtain ⟨q,eq,mem⟩:=(coordinate880_source_iff q₀ s hs (K ∘ L) emb j y).1 hy
  have val:j (P y)=K (L q):=by
    rw [←eq,(coordinate880_forward_readback q₀ s hs (K ∘ L) emb j q mem).2.1,j.right_inv mem]
    rfl
  have off:=registered921_regular_original_source x d n S hd inv p source q (val ▸ reg)
  have posq:originalBoxPos q=es y:=
    (es.apply_symm_apply (originalBoxPos q)).symm.trans (congrArg es eq)
  exact ⟨q,posq,mem,val,off.1,posq ▸ off.2⟩
#print axioms registered921_coordinate_regular_source
end Geometry.GG02
end KnotHolonomy.ContractRevision20261117.SourceForward0306
