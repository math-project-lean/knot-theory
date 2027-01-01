import TailEntry
import ReverseCore
import ChartGradient
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 8192

open Set Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P043OriginalWeight
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037SameWitness P043RotationPhysicalCutoff

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True))

namespace Incoming
open P043OriginalIncomingCylinderRegular P043OriginalIncomingCylinderTensor
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "π" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "δ" => effectiveRate (reducible := fun _ => True) (delta := S.delta) false
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

private theorem regular_posting (i : (IncomingChartIndex × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
    (z : E4) (hz : z ∈ P043GlobalIncomingRegularEnergy.domain i z0 hp0) :
    ∃ p : IncomingBoundary × Completion.PositiveTime,
      (p.1, p.2.val) = (C i).symm z ∧
      GG39bOriginalEnds.incomingPosting x d n p = (physicalPoint x d n S (C i) z0 hp0 z).val := by
  let q := chart (C i) z0 hp0 z
  let p : IncomingBoundary × Completion.PositiveTime := (q.val.1, ⟨q.val.2, q.property.2⟩)
  exact ⟨p, chart_read (C i) z0 hp0 z hz.1, rfl⟩


theorem regular_weight (i : (IncomingChartIndex × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
    (z : E4) (hz : z ∈ P043GlobalIncomingRegularEnergy.domain i z0 hp0)
    (hg : gIncoming x d n S hn anchor w.B ((C i).symm z) ≠ 0) :
    (ZU).weight.val (π ((C i).symm z)) =
      (originalBaseWeight S hphi).val (physicalPoint x d n S (C i) z0 hp0 z).val := by
  have hPosting := regular_posting x d n S i z0 hp0 z hz
  let p := hPosting.choose
  have hSpec := hPosting.choose_spec
  have hp := hSpec.1
  have hPhysical := hSpec.2
  have hHeight : 2 + w.B.gamma / 3 < ((C i).symm z).2 :=
    lt_of_not_ge (fun h => hg (incoming_lower x d n S hn anchor w.B ((C i).symm z) h).2)
  have hTime : 2 + w.B.gamma / 3 ≤ p.2.val :=
    hHeight.le.trans_eq (congrArg (fun q : IncomingCylinder => q.2) hp).symm
  have hMatch := P043N01PhysicalWeightMatching.Incoming.original_cylinder_active
    x d n hn S hS hAb anchor w.B D26 hphi (-δ) p hTime
  have hn := congrArg (fun q : IncomingCylinder => (ZU).weight.val (π q)) hp
  have ha := congrArg (originalBaseWeight S hphi).val hPhysical
  k036_done hn.symm.trans (hMatch.trans ha)

theorem regular_f_match (i : (IncomingChartIndex × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
    (z : E4) (hz : z ∈ P043GlobalIncomingRegularEnergy.domain i z0 hp0) :
    fIncoming x d n S hn anchor w.B ((C i).symm z) =
      fA x d n S hn anchor w.B (physicalPoint x d n S (C i) z0 hp0 z).val := by
  have hPosting := regular_posting x d n S i z0 hp0 z hz
  let p := hPosting.choose
  have hSpec := hPosting.choose_spec
  have hp := hSpec.1
  have hPhysical := hSpec.2
  exact (congrArg (fIncoming x d n S hn anchor w.B) hp).symm.trans
    ((incoming_f_read x d n S hn anchor w.B p).trans
      (congrArg (fA x d n S hn anchor w.B) hPhysical))

#print axioms regular_weight
#print axioms regular_f_match
end Incoming

namespace Outgoing
open P043OriginalOutgoingCylinderRegular P043OriginalOutgoingCylinderTensor
local instance : T2Space (OutgoingBoundary x d n) := by
  let inst := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "π" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "δ" => effectiveRate (reducible := fun _ => True) (delta := S.delta) true
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

private theorem regular_posting (i : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043OutgoingCylinderAtlas.oldCharts x d n hn i).symm z0 ∈
      P043OriginalOutgoingCylinderTensor.active x d n)
    (z : E4) (hz : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0) :
    ∃ p : OutgoingBoundary x d n × Completion.PositiveTime,
      (p.1, p.2.val) = (C i).symm z ∧
      GG39bOriginalEnds.outgoingPosting x d n p = (physicalPoint x d n S (C i) z0 hp0 z).val := by
  let q := chart x d n (C i) z0 hp0 z
  let p : OutgoingBoundary x d n × Completion.PositiveTime := (q.val.1, ⟨q.val.2, q.property.2⟩)
  have hRead := P043OriginalOutgoingEndPosting.nativePosting_read x d n S (parameter x d n q)
  exact ⟨p, chart_read x d n (C i) z0 hp0 z hz.1, hRead.symm⟩


theorem regular_weight (i : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043OutgoingCylinderAtlas.oldCharts x d n hn i).symm z0 ∈
      P043OriginalOutgoingCylinderTensor.active x d n)
    (z : E4) (hz : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0)
    (hg : gOutgoing x d n S hn anchor w.B ((C i).symm z) ≠ 0) :
    (ZU).weight.val (π ((C i).symm z)) =
      (originalBaseWeight S hphi).val (physicalPoint x d n S (C i) z0 hp0 z).val := by
  have hPosting := regular_posting x d n hn S i z0 hp0 z hz
  let p := hPosting.choose
  have hSpec := hPosting.choose_spec
  have hp := hSpec.1
  have hPhysical := hSpec.2
  have hHeight : 2 + w.B.gamma / 3 < ((C i).symm z).2 :=
    lt_of_not_ge (fun h => hg (outgoing_lower x d n S hn anchor w.B ((C i).symm z) h).2)
  have hTime : 2 + w.B.gamma / 3 ≤ p.2.val :=
    hHeight.le.trans_eq (congrArg (fun q : OutgoingCylinder x d n => q.2) hp).symm
  have hMatch := P043N01PhysicalWeightMatching.Outgoing.original_cylinder_active
    x d n hn S hS hAb anchor w.B D26 hphi (-δ) p hTime
  have hNative := congrArg (fun q : OutgoingCylinder x d n => (ZU).weight.val (π q)) hp
  have hActual := congrArg (originalBaseWeight S hphi).val hPhysical
  k036_done hNative.symm.trans (hMatch.trans hActual)

theorem regular_f_match (i : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : E4)
    (hp0 : (P043OutgoingCylinderAtlas.oldCharts x d n hn i).symm z0 ∈
      P043OriginalOutgoingCylinderTensor.active x d n)
    (z : E4) (hz : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0) :
    fOutgoing x d n S hn anchor w.B ((C i).symm z) =
      fA x d n S hn anchor w.B (physicalPoint x d n S (C i) z0 hp0 z).val := by
  have hPosting := regular_posting x d n hn S i z0 hp0 z hz
  let p := hPosting.choose
  have hSpec := hPosting.choose_spec
  have hp := hSpec.1
  have hPhysical := hSpec.2
  exact (congrArg (fOutgoing x d n S hn anchor w.B) hp).symm.trans
    ((outgoing_f_read x d n S hn anchor w.B p).trans
      (congrArg (fA x d n S hn anchor w.B) hPhysical))

#print axioms regular_weight
#print axioms regular_f_match
end Outgoing
end Knot036.Back

