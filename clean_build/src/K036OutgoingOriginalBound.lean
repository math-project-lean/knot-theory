import K036BackLift
import K036OutgoingOriginalEnergy
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

set_option synthInstance.maxHeartbeats 300000
section P043GlobalOriginalInverseEnergyAssemblyPart6

/-! A genuine global bound for the actual outgoing cylinder-to-original
source column.  The same physical end measure and the exact unweighted
active N01 source insertion are retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
set_option maxRecDepth 16384
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalBound
open Geometry.GG41Original (OutgoingCylinder)
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore (physicalJetMapLinear physicalJetMapLinear_norm_sq)
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
open P043ChannelMeasureTransport P043OriginalPhysicalEndEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "deckZero" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "deckAdd" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "orbitType" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "O" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor w.B delta mu
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B
local notation "pi" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "Pclamp" => P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S
local notation "backward" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "lift" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
variable (s : (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore)
local notation "e" => (fun m : ℕ => P043OriginalEnergyReadback.energy S hS R1 m (backward s))
local notation "E" => (fun m : ℕ => P043GlobalOrderedChannelEnergy.energy O 1 m (lift s))

theorem lift_eq_oldCore : lift s=
    P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 (q:=1) s := by
  k036_bind (K036BackLift.read_back x d S hS hAb anchor D26 J C cv F deckZero deckAdd orbitType D) from_slots [s]


theorem source_energy_read (m : ℕ) (p : OutgoingCylinder x d n) : sourceEnergy Q m s (pi p)=E m p := by
  have he := P043GlobalCylinderEnergy.Outgoing.source_energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m s p
  have hf := congrArg (fun u => P043GlobalOrderedChannelEnergy.energy O 1 m u p)
    (lift_eq_oldCore x d n S hS hAb anchor hn w D26 delta mu s)
  k036_done he.trans hf.symm


theorem point_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : OutgoingCylinder x d n) : e m (Pclamp p)≤(multiplierBudget 4 1 m B)^2*E m p := by
  have hleft := (P043OriginalEnergyReadback.energy_spec S hS R1 m (backward s)).1.comp
    (P043GlobalOutgoingOriginalEnergy.clampedPoint_continuous x d n S)
  have hright := (continuous_const (y := (multiplierBudget 4 1 m B)^2)).mul (P043GlobalOrderedChannelEnergy.energy_continuous O 1 m (lift s))
  apply ContinuousWithinAt.closure_le
    (P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w p)
    hleft.continuousAt.continuousWithinAt hright.continuousAt.continuousWithinAt
  intro q hq
  by_cases hlo : q.2<2
  · have hc : max 1 q.2<2 := max_lt (by norm_num) hlo
    have hzero := P043GlobalOutgoingInverseOriginalSupport.energy_low x d n S hS hAb pos anchor hn w D26 R1 delta mu s m
      (q.1.val.2,⟨max 1 q.2,lt_of_lt_of_le (show (0:ℝ)<1 by norm_num) (le_max_left 1 q.2)⟩) hc
    have hge := mul_nonneg (sq_nonneg (multiplierBudget 4 1 m B))
      (P043GlobalOrderedChannelEnergy.energy_nonneg O 1 m (lift s) q)
    k036_done (le_of_eq_of_le hzero hge)
  have hreg : q.1.val.2∉range d.representative :=
    hq.resolve_left hlo
  have hqa : q∈active x d n := ⟨hreg,by
    have ht := le_of_not_gt hlo
    exact lt_of_lt_of_le (show (0:ℝ)<2 by norm_num) ht⟩
  have cs₀ := (A).covers q
  let i := cs₀.choose
  have cs₁ := cs₀.choose_spec
  let z := cs₁.choose
  have hz := cs₁.choose_spec.1
  have he : (C i).symm z = q := by k036_done cs₁.choose_spec.2
  have h0 : (C i).symm z∈active x d n := by rw [he]; exact hqa
  have hz0 := chart_mem x d n (C i) z hz h0
  have hzU : z∈P043GlobalOutgoingRegularEnergy.domain x d n hn i z h0 := by
    refine ⟨hz0,?_⟩
    change 1<(P043OriginalOutgoingCylinderRegular.chart x d n (C i) z h0 z).val.2
    rw [chart_read x d n (C i) z h0 z hz0,he]
    have ht := le_of_not_gt hlo
    linarith only [ht]
  have h := P043GlobalOutgoingInverseOriginalColumnEnergy.regular_bound
    x d n S hS hAb pos anchor hn w D26 delta mu R1 s i z h0 m B hB hb z hzU
  have hP : (physicalPoint x d n S (C i) z h0 z).val=Pclamp q := by
    have hchart := chart_read x d n (C i) z h0 z hz0
    have ht : 1≤q.2 := by have ht := le_of_not_gt hlo;linarith only [ht]
    change (point x d n S (chart x d n (C i) z h0 z)).val=Pclamp q
    rw [point_eq_source x d n S]
    simp only [P037OriginalProduct.outgoingSourcePoint,parameter,P043GlobalOutgoingOriginalEnergy.clampedPoint,
      physicalEndPoint,hchart,he,max_eq_right ht] <;> rfl
  have hpre := congrArg (P043OriginalEnergyReadback.energy S hS R1 m (backward s)) hP
  have hread := P043GlobalOrderedChannelEnergy.energy_read O 1 m (lift s) i z hz
  have hp' := congrArg (P043GlobalOrderedChannelEnergy.energy O 1 m (lift s)) he
  have hz' := congrArg (fun t : ℝ => (multiplierBudget 4 1 m B)^2*t) (hread.symm.trans hp')
  k036_done (le_of_eq_of_le hpre.symm (le_of_le_of_eq h hz'))

theorem tail_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : UnitS3×Completion.PositiveTime) :
    e m (physicalEndPoint S true p)≤
      (multiplierBudget 4 1 m B)^2*sourceEnergy Q m s (P043GlobalPhysicalEndIntegral.inclusion p) := by
  by_cases hp : p.2.val<2
  · have ht0 := P043GlobalOutgoingInverseOriginalSupport.energy_low x d n S hS hAb pos anchor hn w D26 R1 delta mu s m p hp
    have hn0 := mul_nonneg (sq_nonneg (multiplierBudget 4 1 m B)) (P043GlobalOrderedChannelEnergy.energy_nonneg Q 1 m s (P043GlobalPhysicalEndIntegral.inclusion p))
    k036_done (le_of_eq_of_le ht0 hn0)
  have surjP := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  let y := surjP.choose
  have hy := surjP.choose_spec
  let q : OutgoingCylinder x d n := (y,p.2.val)
  have hq : pi q=P043GlobalPhysicalEndIntegral.inclusion p := by exact Prod.ext hy rfl
  have h := point_bound x d n S hS hAb pos anchor hn w D26 delta mu R1 s m B hB hb q
  have hP : Pclamp q=physicalEndPoint S true p := by
    have htime : 1≤p.2.val := by have ht := le_of_not_gt hp;linarith only [ht]
    simp only [P043GlobalOutgoingOriginalEnergy.clampedPoint,q,max_eq_right htime]
    exact congrArg (physicalEndPoint S true) (Prod.ext hy (Subtype.ext rfl))
  have hh := source_energy_read x d n S hS hAb anchor hn w D26 delta mu s m q
  have hloc := congrArg (sourceEnergy Q m s) hq
  have htq := congrArg (fun t : ℝ => (multiplierBudget 4 1 m B)^2 * t)
    (hh.symm.trans hloc)
  have htp := congrArg (P043OriginalEnergyReadback.energy S hS R1 m (backward s)) hP
  k036_done (le_of_eq_of_le htp.symm (le_of_le_of_eq h htq))

theorem finite_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore,
      ‖physicalJetMapLinear S hS R1 m (backward s)‖≤C0*‖(Q).sourceInsertion m s‖ := by
  have hEst := P043CylinderCutoffCovariantBounds.Outgoing.bounds x d n hn S hS anchor w.B m
  let B := hEst.choose
  have hB := hEst.choose_spec.1
  have hb := hEst.choose_spec.2
  refine ⟨multiplierBudget 4 1 m B,multiplierBudget_nonneg 4 1 m hB,?_⟩
  intro s
  have he := P043OriginalEnergyReadback.energy_spec S hS R1 m (backward s)
  have H := P043GlobalPhysicalEndInverseIntegral.integral_bound S hS anchor true (Q).measure
    (P043GlobalPhysicalEndIntegral.outgoing_measure x d n S hS hn anchor w.B)
    (sourceEnergy Q m s) (P043OriginalEnergyReadback.energy S hS R1 m (backward s))
    (sourceEnergy_continuous Q m s) he.1 (sourceEnergy_integrable Q m s) he.2.2.1
    (P043GlobalOrderedChannelEnergy.energy_nonneg Q 1 m s)
    (P043GlobalOutgoingInverseOriginalSupport.energy_outside_end x d n S hS hAb pos anchor hn w D26 R1 delta mu s m)
    (multiplierBudget 4 1 m B)
    (tail_bound x d n S hS hAb pos anchor hn w D26 delta mu R1 s m B hB
      (fun k hk i z hz=>(hb k hk i z hz).2))
  have hPhysical := physicalJetMapLinear_norm_sq S hS R1 m (backward s)
  have hIntegral := P043OriginalEnergyReadback.energy_integral S hS R1 m (backward s)
  have hPhysicalEnergy := hPhysical.trans hIntegral.symm
  have hChannel := P043ChannelMeasureTransport.source_norm_sq_integral Q m s
  have hOutput := congrArg (fun t : ℝ => (multiplierBudget 4 1 m B)^2*t) hChannel
  have hIntegralBound := le_of_le_of_eq H hOutput.symm
  have hNormSquared := le_of_eq_of_le hPhysicalEnergy hIntegralBound
  have hProduct := mul_pow (multiplierBudget 4 1 m B) ‖(Q).sourceInsertion m s‖ (2 : ℕ)
  have hSquareBound := le_of_le_of_eq hNormSquared hProduct.symm
  have hPhysicalNonneg := norm_nonneg (physicalJetMapLinear S hS R1 m (backward s))
  have hChannelNonneg := mul_nonneg (multiplierBudget_nonneg 4 1 m hB)
    (norm_nonneg ((Q).sourceInsertion m s))
  k036_done (sq_le_sq₀ hPhysicalNonneg hChannelNonneg).mp hSquareBound

#print axioms point_bound
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalBound

end
end P043GlobalOriginalInverseEnergyAssemblyPart6

