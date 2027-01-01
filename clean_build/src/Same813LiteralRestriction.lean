import ActualSignedActiveWindow
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapFilledChartEmbedding
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem original813_shrink_open {a:axisPlane} {δ r:ℝ} (h:δ≤r):
    IsOpenEmbedding (signed770_shrink (a:=a) h):=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (original795_shrink_continuous h) (original795_shrink_injective h)
  intro B ob
  have eq:signed770_shrink (a:=a) h '' B= origPunctPos ⁻¹' ((origPunctPos (a:=a) (R:=δ)) '' B):=by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,eq⟩
      exact ⟨z,hz,(punctBoxPos_open a r).injective eq⟩
  rw [eq]
  exact ((punctBoxPos_open a δ).isOpenMap _ ob).preimage (punctBoxPos_open a r).continuous

theorem original813_literal_signed_restriction {M:Type*} [TopologicalSpace M]
    {a:axisPlane} {δ r:ℝ} (h:δ≤r) (U:Set M) (hU:IsOpen U) (E:punctBox (a:=a) (R:=r) ≃ₜ U):
    ∃W:Set M,IsOpen W ∧ W⊆U ∧ ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀q,(F q).val=(E (signed770_shrink h q)).val) ∧
    (∀w:W,∃v:U,v.val=w.val ∧ E.symm v=signed770_shrink h (F.symm w)):=by
  let k := fun q:punctBox (a:=a) (R:=δ)=>(E (signed770_shrink h q)).val
  have ok:IsOpenEmbedding k:=hU.isOpenEmbedding_subtypeVal.comp (E.isOpenEmbedding.comp (original813_shrink_open h))
  let F:=ok.isEmbedding.toHomeomorph
  refine ⟨range k,ok.isOpen_range,?_,F,fun _=>rfl,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact (E (signed770_shrink h q)).property
  · intro w
    exact ⟨E (signed770_shrink h (F.symm w)),congrArg Subtype.val (F.apply_symm_apply w),E.symm_apply_apply _⟩

theorem original813_full_shrink_open {a:axisPlane} {δ r:ℝ} (h:δ≤r):
    IsOpenEmbedding (full778_shrink (a:=a) h):=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (full778_shrink_continuous h) ?_ ?_
  · intro u v eq
    apply (original786_fullBox_openEmbedding a δ).injective
    exact congrArg (originalBoxPos (a:=a) (R:=r)) eq
  · intro B ob
    have eq:full778_shrink (a:=a) h '' B=originalBoxPos ⁻¹' ((originalBoxPos (a:=a) (R:=δ)) '' B):=by
      ext q
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,hz,rfl⟩
      · rintro ⟨z,hz,eq⟩
        exact ⟨z,hz,(original786_fullBox_openEmbedding a r).injective eq⟩
    rw [eq]
    exact ((original786_fullBox_openEmbedding a δ).isOpenMap _ ob).preimage (original786_fullBox_openEmbedding a r).continuous
#print axioms original813_literal_signed_restriction
#print axioms original813_full_shrink_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
