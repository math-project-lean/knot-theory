import Exact813FullPuncturedImagesV2
import Same813LiteralRestriction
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

def Matched813Window {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] (a:axisPlane) (r:ℝ)
    (U:Set M) (E:punctBox (a:=a) (R:=r) ≃ₜ U)
    (clock:M→ℝ) (β:ℝ) (K:M→N) (div:Set N):Prop:=
  ∃δ:ℝ,0<δ ∧ ∃hδ:δ≤r,∃W:Set M,IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
      (∀q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
      (∀q,clock (F q).val<β) ∧
      ∃B:C(axisBox a δ,N),IsOpenEmbedding B ∧
        (∀q:punctBox (a:=a) (R:=δ),B (incDiskBox q)=K (F q).val) ∧
        (∀q,B q∈div ↔ q.2.val=0) ∧
        range (fun q=>K (F q).val)=range B \ div

theorem original813_common_window {M N:Type*} [TopologicalSpace M] [TopologicalSpace N] {a:axisPlane}
    {r ρ s β:ℝ} (hρ:ρ≤r) (hr:0<ρ) (hs:s≤r) (hps:0<s) (U:Set M) (hU:IsOpen U)
    (E:punctBox (a:=a) (R:=r) ≃ₜ U) (clock:M→ℝ)
    (inside:∀q:punctBox (a:=a) (R:=s),clock (E (signed770_shrink hs q)).val<β)
    (K:M→N) (div:Set N) (Z:axisBox a ρ→N) (oZ:IsOpenEmbedding Z)
    (agree:∀q (h:q.2.val≠0),Z q=K (E (punct778_fromFull hρ q h)).val)
    (axis:∀q,Z q∈div ↔ q.2.val=0):
    Matched813Window a r U E clock β K div:=by
  let δ:=min ρ s
  have hδρ:δ≤ρ:=min_le_left _ _
  have hδs:δ≤s:=min_le_right _ _
  have hδr:δ≤r:=hδρ.trans hρ
  obtain ⟨W,oW,wU,F,ag,_⟩:=original813_literal_signed_restriction hδr U hU E
  let B:C(axisBox a δ,N):=⟨fun q=>Z (full778_shrink hδρ q),oZ.continuous.comp (full778_shrink_continuous hδρ)⟩
  refine ⟨δ,lt_min hr hps,hδr,W,oW,wU,F,ag,?_,B,oZ.comp (original813_full_shrink_open hδρ),?_,?_,?_⟩
  · intro q
    rw [ag q]
    exact inside (signed770_shrink hδs q)
  · intro q
    rw [ag q]
    exact agree (full778_shrink hδρ (incDiskBox q)) q.2.property.1
  · intro q
    exact axis (full778_shrink hδρ q)
  · have eq:(fun q=>K (F q).val)=fun q=>K (E (signed770_shrink hδr q)).val:=funext (fun q=>congrArg K (ag q))
    rw [eq]
    exact original813_exact_filled_minus_divisor hρ hδρ (fun q=>K (E q).val) Z div agree axis
#print axioms original813_common_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
