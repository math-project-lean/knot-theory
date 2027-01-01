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

/-- On one positive radius from the original full extension, the two genuine target
images differ by precisely the physical divisor, not by an unspecified dense set. -/
theorem original813_exact_filled_minus_divisor {M:Type*} {a:axisPlane} {r ρ δ:ℝ}
    (hρ:ρ≤r) (hδ:δ≤ρ) (K:punctBox (a:=a) (R:=r)→M) (Z:axisBox a ρ→M)
    (div:Set M)
    (agree:∀ (q:axisBox a ρ) (h:q.2.val≠0),Z q=K (punct778_fromFull hρ q h))
    (axis:∀q,Z q∈div ↔ q.2.val=0):
    range (fun q:punctBox (a:=a) (R:=δ)=>K (signed770_shrink (hδ.trans hρ) q)) =
      range (fun q:axisBox a δ=>Z (full778_shrink hδ q)) \ div := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    let w:=full778_shrink hδ (incDiskBox q)
    have h:w.2.val≠0:=q.2.property.1
    have e:=agree w h
    change Z w=K (signed770_shrink (hδ.trans hρ) q) at e
    refine ⟨⟨incDiskBox q,e⟩,?_⟩
    change K (signed770_shrink (hδ.trans hρ) q)∉div
    rw [←e,axis w]
    exact h
  · rintro ⟨⟨q,rfl⟩,ne⟩
    have h:(full778_shrink hδ q).2.val≠0:=fun bad=>ne ((axis _).mpr bad)
    let u:punctBox (a:=a) (R:=δ):=(q.1,⟨q.2.val,h,q.2.property⟩)
    exact ⟨u,(agree _ h).symm⟩
#print axioms original813_exact_filled_minus_divisor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
