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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037SameWitness

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  [NeZero n] (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (w : Paired x d n S hn anchor)

namespace Incoming
open P043OriginalIncomingCylinderRegular P043OriginalIncomingCylinderTensor
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "U" => P043GlobalIncomingRegularEnergy.domain


include hS in
include hS anchor w in
theorem regular_zone (q : IncomingCylinder) (hq : q ∈ P043OriginalIncomingCylinderTensor.active)
    (ht : 1 < q.2) :
    ∃ (j : P043IncomingCylinderAtlas.ChartIndex) (z : E4)
      (hp₀ : (oldC j.1).symm z ∈ P043OriginalIncomingCylinderTensor.active),
      z ∈ (newC j).target ∧ (oldC j.1).symm z = q ∧ z ∈ U j.1 z hp₀ ∧
        (physicalPoint x d n S (oldC j.1) z hp₀ z).val =
          P043GlobalIncomingOriginalEnergy.clampedPoint x d n S q := by
  obtain ⟨j, hj⟩ :=
    (P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le).chart_cover q
  let z : E4 := newC j q
  have hz : z ∈ (newC j).target := (newC j).map_source hj
  have he : (oldC j.1).symm z = q :=
    (P043IncomingCylinderAtlas.inverse_original n j z).symm.trans ((newC j).left_inv hj)
  have hp : (oldC j.1).symm z ∈ P043OriginalIncomingCylinderTensor.active :=
    (congrArg (fun p : IncomingCylinder => p ∈ P043OriginalIncomingCylinderTensor.active) he).mpr hq
  have hzOld : z ∈ (oldC j.1).target := hz.1
  have hChart := chart_mem (oldC j.1) z hzOld hp
  have hRead := (chart_read (oldC j.1) z hp z hChart).trans he
  have hDom : z ∈ U j.1 z hp := by
    refine ⟨hChart, ?_⟩
    change 1 < (chart (oldC j.1) z hp z).val.2
    exact ht.trans_eq (congrArg (fun p : IncomingCylinder => p.2) hRead).symm
  refine ⟨j, z, hp, hz, he, hDom, ?_⟩
  simp only [physicalPoint, point, P037OriginalProduct.incomingSourcePoint, parameter,
    P043GlobalIncomingOriginalEnergy.clampedPoint, P043OriginalPhysicalEndEnergy.physicalEndPoint,
    hRead, max_eq_right ht.le] <;> rfl

#print axioms regular_zone
end Incoming

namespace Outgoing
open P043OriginalOutgoingCylinderRegular P043OriginalOutgoingCylinderTensor
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn


include hS anchor w in
theorem regular_zone (q : OutgoingCylinder x d n)
    (hq : q ∈ P043OriginalOutgoingCylinderTensor.active x d n) (ht : 1 < q.2) :
    ∃ (j : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : E4)
      (hp₀ : (oldC j.1).symm z ∈ P043OriginalOutgoingCylinderTensor.active x d n),
      z ∈ (newC j).target ∧ (oldC j.1).symm z = q ∧ z ∈ U j.1 z hp₀ ∧
        (physicalPoint x d n S (oldC j.1) z hp₀ z).val =
          P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S q := by
  obtain ⟨j, hj⟩ := (P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B).chart_cover q
  let z : E4 := newC j q
  have hz : z ∈ (newC j).target := (newC j).map_source hj
  have he : (oldC j.1).symm z = q :=
    (P043OutgoingCylinderAtlas.inverse_original x d n hn j z).symm.trans ((newC j).left_inv hj)
  have hp : (oldC j.1).symm z ∈ P043OriginalOutgoingCylinderTensor.active x d n :=
    (congrArg (fun p : OutgoingCylinder x d n => p ∈ P043OriginalOutgoingCylinderTensor.active x d n) he).mpr hq
  have hzOld : z ∈ (oldC j.1).target := hz.1
  have hChart := chart_mem x d n (oldC j.1) z hzOld hp
  have hRead := (chart_read x d n (oldC j.1) z hp z hChart).trans he
  have hDom : z ∈ U j.1 z hp := by
    refine ⟨hChart, ?_⟩
    change 1 < (chart x d n (oldC j.1) z hp z).val.2
    exact ht.trans_eq (congrArg (fun p : OutgoingCylinder x d n => p.2) hRead).symm
  refine ⟨j, z, hp, hz, he, hDom, ?_⟩
  change (P043OriginalOutgoingEndPosting.nativePosting x d n S
    (parameter x d n (chart x d n (oldC j.1) z hp z))).val.2.val.val = _
  rw [P043OriginalOutgoingEndPosting.nativePosting_read]
  simp only [parameter, P043GlobalOutgoingOriginalEnergy.clampedPoint,
    P043OriginalPhysicalEndEnergy.physicalEndPoint, hRead, max_eq_right ht.le] <;> rfl

#print axioms regular_zone
end Outgoing
end Knot036.Back

