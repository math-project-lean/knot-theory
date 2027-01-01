import P043OutgoingColumnEnergy

set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOutgoingOriginalEnergy. -/
section P043GlobalOriginalForwardEnergyAssemblyPart7

/-! The outgoing original g-column energy bound holds on the complete
native cylinder, including its axis. The regular calculation is extended
by the original dense known set and continuity of both physical energies. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalEnergy
open Geometry.GG41Original (OutgoingCylinder)
open P039FlatSignedSource
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (delta mu : ℝ)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "O" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor w.B delta mu
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B

p043_incoming_column_observe "cp620_forward_009_clampedPoint"
def clampedPoint (p : OutgoingCylinder x d n) : Completion.Ambient d.disk :=
  P043OriginalPhysicalEndEnergy.physicalEndPoint S true
    (GG39bBoundaryDescent.outgoingProjection x d n p.1,⟨max 1 p.2,lt_of_lt_of_le (show (0 : ℝ)<1 by norm_num) (le_max_left (1 : ℝ) p.2)⟩)

p043_incoming_column_observe "cp620_forward_010_clampedPoint_continuous"
theorem clampedPoint_continuous : Continuous (clampedPoint x d n S) := by
  apply (P043OriginalPhysicalEndEnergy.physicalEndPoint_continuous S true).comp
  exact ((GG39bBoundaryDescent.outgoingProjection_continuous x d n).comp continuous_fst).prodMk
    ((continuous_const.max continuous_snd).subtype_mk _)

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "c" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R s
local notation "E" => (fun m : ℕ => P043GlobalOrderedChannelEnergy.energy O r m c)

p043_incoming_column_observe "cp620_forward_011_energy_zero_low"
theorem energy_zero_low (m : ℕ) (p : OutgoingCylinder x d n) (hp : p.2<2) : E m p=0 := by
  have hcover := (A).covers p
  let i := Classical.choose hcover
  let z := Classical.choose (Classical.choose_spec hcover)
  have hz := (Classical.choose_spec (Classical.choose_spec hcover)).1
  have he := (Classical.choose_spec (Classical.choose_spec hcover)).2
  have hread := P043GlobalOrderedChannelEnergy.energy_read O r m c i z hz
  have hpoint := congrArg (E m) he
  have hheight : ((C i).symm z).2 = p.2 :=
    congrArg (fun q : OutgoingCylinder x d n => q.2) he
  have hlowHeight : ((C i).symm z).2 < 2 := lt_of_eq_of_lt hheight hp
  have hlow := P043GlobalOutgoingOriginalColumnEnergy.low_energy x d n S hS hAb pos anchor hn w R s m i z hz
    hlowHeight
  exact hpoint.symm.trans (hread.trans hlow)

p043_incoming_column_observe "cp620_forward_012_point_bound"
theorem point_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : OutgoingCylinder x d n) :
    E m p≤(multiplierBudget 4 r m B)^2*
      P043OriginalEnergyReadback.energy S hS R m s (clampedPoint x d n S p) := by
  have hleft := P043GlobalOrderedChannelEnergy.energy_continuous O r m c
  have hright : Continuous (fun q : OutgoingCylinder x d n =>
      (multiplierBudget 4 r m B)^2 *
        P043OriginalEnergyReadback.energy S hS R m s (clampedPoint x d n S q)) :=
    continuous_const.mul
      ((P043OriginalEnergyReadback.energy_spec S hS R m s).1.comp
        (clampedPoint_continuous x d n S))
  apply ContinuousWithinAt.closure_le
    (P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w p)
    hleft.continuousAt.continuousWithinAt hright.continuousAt.continuousWithinAt
  intro q hq
  by_cases hlo : q.2<2
  · have hzero := energy_zero_low x d n S hS hAb pos anchor hn w delta mu R s m q hlo
    have hnonneg := mul_nonneg (sq_nonneg (multiplierBudget 4 r m B))
      (P043OriginalEnergyReadback.energy_nonneg S hS R m s (clampedPoint x d n S q))
    exact le_of_eq_of_le hzero hnonneg
  have hreg : q.1.val.2∉range d.representative := hq.resolve_left hlo
  have hqa : q∈active x d n := ⟨hreg,by
    change 0 < q.2
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_of_not_gt hlo)⟩
  have hcover := (A).covers q
  let i := Classical.choose hcover
  let z := Classical.choose (Classical.choose_spec hcover)
  have hz := (Classical.choose_spec (Classical.choose_spec hcover)).1
  have he := (Classical.choose_spec (Classical.choose_spec hcover)).2
  have h0 : (C i).symm z∈active x d n :=
    Eq.mpr (congrArg (fun q : OutgoingCylinder x d n => q∈active x d n) he) hqa
  have hz0 := chart_mem x d n (C i) z hz h0
  have hzU : z∈P043GlobalOutgoingRegularEnergy.domain x d n hn i z h0 := by
    refine ⟨hz0,?_⟩
    change 1 < (chart x d n (C i) z h0 z).val.2
    have hchartPoint := (chart_read x d n (C i) z h0 z hz0).trans he
    have hheight := congrArg (fun q : OutgoingCylinder x d n => q.2) hchartPoint
    exact lt_of_lt_of_eq
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_not_gt hlo)) hheight.symm
  have h := P043GlobalOutgoingOriginalColumnEnergy.regular_bound
    x d n S hS hAb pos anchor hn w R s i z h0 m B hB hb z hzU
  have hP : (physicalPoint x d n S (C i) z h0 z).val=clampedPoint x d n S q := by
    have hchartPoint := (chart_read x d n (C i) z h0 z hz0).trans he
    have htime : 1≤q.2 := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hlo)
    change (P043OriginalOutgoingEndPosting.nativePosting x d n S
      (parameter x d n (chart x d n (C i) z h0 z))).val.2.val.val=_
    rw [P043OriginalOutgoingEndPosting.nativePosting_read]
    simp only [parameter,clampedPoint,P043OriginalPhysicalEndEnergy.physicalEndPoint,
      hchartPoint,max_eq_right htime]
    rfl
  have houtput := congrArg (fun p : Completion.Ambient d.disk =>
    (multiplierBudget 4 r m B)^2 * P043OriginalEnergyReadback.energy S hS R m s p) hP
  have hbound := le_of_le_of_eq h houtput
  have hread := P043GlobalOrderedChannelEnergy.energy_read O r m c i z hz
  have hpoint := congrArg (E m) he
  have hinput := hpoint.symm.trans hread
  exact le_of_eq_of_le hinput hbound

#print axioms point_bound
#print axioms energy_zero_low
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalEnergy

end
end P043GlobalOriginalForwardEnergyAssemblyPart7

