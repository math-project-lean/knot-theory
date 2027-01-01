import P043OutgoingColumnEnergyRead

set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOutgoingOriginalBound. -/
section P043GlobalOriginalForwardEnergyAssemblyPart9

/-! A finite global norm bound for the literal original A-to-outgoing
cylinder source column. Every point, measure, norm and core is the actual
P043 receiver object; the budget is produced from the true f/g cutoff. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalBound
open Geometry.GG41Original (OutgoingCylinder)
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore (physicalJetMapLinear)
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open P043NativeTensorAlgebra NativeFiniteJets
open P043ChannelMeasureTransport P043OriginalPhysicalEndEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor w.B
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "deckZero" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "orbitType" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "O" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor w.B delta mu
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B
local notation "pi" => P043PhysicalCylinderProjection.Outgoing.projection x d n
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "forward" => P043OriginalOutgoingPhysicalForward.sourceLinear
  x d n S hS hAb pos anchor hn w D26 R1 delta mu

p043_incoming_column_observe "cp620_forward_017_energy_read"
theorem energy_read (m : ℕ) (s : OriginalCore S 1 R1) (p : OutgoingCylinder x d n) :
    sourceEnergy Q m (forward s) (pi p)=
      P043GlobalOrderedChannelEnergy.energy O 1 m
        (P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R1 s) p := by
  have hSource := P043GlobalCylinderEnergy.Outgoing.source_energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m (forward s) p
  have hCore := oldCore_read x d n S hS hAb pos anchor hn w D26 delta mu R1 s
  have hCoreEnergy := congrArg (fun c : (O).SourceCore => sourceEnergy O m c p) hCore
  have hOrdered := congrFun (P043GlobalOrderedChannelEnergy.source_read O m
    (P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R1 s)) p
  exact (hSource.trans hCoreEnergy).trans hOrdered.symm

p043_incoming_column_observe "cp620_forward_018_energy_zero"
theorem energy_zero (m : ℕ) (s : OriginalCore S 1 R1) (p : UnitS3×ℝ) (hp : p.2<2) :
    sourceEnergy Q m (forward s) p=0 := by
  have hcover := P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n p
  let q := Classical.choose hcover
  have hproj := Classical.choose_spec hcover
  have hpoint := congrArg (sourceEnergy Q m (forward s)) hproj
  have hread := energy_read x d n S hS hAb pos anchor hn w D26 delta mu R1 m s q
  have hheightRaw := congrArg (fun q : UnitS3×ℝ => q.2) hproj
  have hheight : q.2 = p.2 := hheightRaw
  have hlowHeight : q.2 < 2 := lt_of_eq_of_lt hheight hp
  have hzero := P043GlobalOutgoingOriginalEnergy.energy_zero_low
    x d n S hS hAb pos anchor hn w delta mu R1 s m q hlowHeight
  exact hpoint.symm.trans (hread.trans hzero)

p043_incoming_column_observe "cp620_forward_019_tail_bound"
theorem tail_bound (m : ℕ) (s : OriginalCore S 1 R1) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : UnitS3×Completion.PositiveTime) :
    sourceEnergy Q m (forward s) (P043GlobalPhysicalEndIntegral.inclusion p)≤
      (multiplierBudget 4 1 m B)^2*
        P043OriginalEnergyReadback.energy S hS R1 m s (physicalEndPoint S true p) := by
  by_cases hp : p.2.val<2
  · have hzero := energy_zero x d n S hS hAb pos anchor hn w D26 delta mu R1 m s
      (P043GlobalPhysicalEndIntegral.inclusion p) hp
    have hnonneg := mul_nonneg (sq_nonneg (multiplierBudget 4 1 m B))
      (P043OriginalEnergyReadback.energy_nonneg S hS R1 m s (physicalEndPoint S true p))
    exact le_of_eq_of_le hzero hnonneg
  have hsurj := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  let y := Classical.choose hsurj
  have hy := Classical.choose_spec hsurj
  let q : OutgoingCylinder x d n := (y,p.2.val)
  have hqRaw := congrArg (fun v : UnitS3 => (v,p.2.val)) hy
  have hq : pi q=P043GlobalPhysicalEndIntegral.inclusion p := hqRaw
  have hpoint := congrArg (sourceEnergy Q m (forward s)) hq
  have hread := energy_read x d n S hS hAb pos anchor hn w D26 delta mu R1 m s q
  have hinput := hpoint.symm.trans hread
  have h := P043GlobalOutgoingOriginalEnergy.point_bound x d n S hS hAb pos anchor hn w
    delta mu R1 s m B hB hb q
  have hP : P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S q=physicalEndPoint S true p := by
    have htime : 1≤p.2.val := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hp)
    simp only [P043GlobalOutgoingOriginalEnergy.clampedPoint,q,y,max_eq_right htime,hy]
  have houtput := congrArg (fun v : Completion.Ambient d.disk =>
    (multiplierBudget 4 1 m B)^2 * P043OriginalEnergyReadback.energy S hS R1 m s v) hP
  exact le_of_eq_of_le hinput (le_of_le_of_eq h houtput)

p043_incoming_column_observe "cp620_forward_020_finite_bound"
theorem finite_bound (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : OriginalCore S 1 R1,
      ‖(Q).sourceInsertion m (forward s)‖≤C0*‖physicalJetMapLinear S hS R1 m s‖ := by
  have hbounds := P043CylinderCutoffCovariantBounds.Outgoing.bounds x d n hn S hS anchor w.B m
  let B := Classical.choose hbounds
  have hB := (Classical.choose_spec hbounds).1
  have hb := (Classical.choose_spec hbounds).2
  refine ⟨multiplierBudget 4 1 m B,multiplierBudget_nonneg 4 1 m hB,?_⟩
  intro s
  have he := P043OriginalEnergyReadback.energy_spec S hS R1 m s
  have H := P043GlobalPhysicalEndIntegral.integral_bound S hS anchor true (Q).measure
    (P043GlobalPhysicalEndIntegral.outgoing_measure x d n S hS hn anchor w.B)
    (P043OriginalEnergyReadback.energy S hS R1 m s) (sourceEnergy Q m (forward s))
    he.1 (sourceEnergy_continuous Q m (forward s)) he.2.2.1 (sourceEnergy_integrable Q m (forward s))
    (P043OriginalEnergyReadback.energy_nonneg S hS R1 m s)
    (fun p hp=>energy_zero x d n S hS hAb pos anchor hn w D26 delta mu R1 m s p (lt_of_le_of_lt hp (by norm_num : (1 : ℝ) < 2)))
    (multiplierBudget 4 1 m B)
    (tail_bound x d n S hS hAb pos anchor hn w D26 delta mu R1 m s B hB
      (fun k hk i z hz=>(hb k hk i z hz).2))
  have hSource := P043ChannelMeasureTransport.source_norm_sq_integral Q m (forward s)
  have hPhysical := KnotHolonomy.P036OriginalPhysicalFiniteCore.physicalJetMapLinear_norm_sq S hS R1 m s
  have hIntegral := P043OriginalEnergyReadback.energy_integral S hS R1 m s
  have hPhysicalEnergy := hPhysical.trans hIntegral.symm
  have hOutput := congrArg (fun t : ℝ => (multiplierBudget 4 1 m B)^2*t) hPhysicalEnergy
  have hIntegralBound := le_of_le_of_eq H hOutput.symm
  have hSourceSquare := le_of_eq_of_le hSource hIntegralBound
  have hProduct := mul_pow (multiplierBudget 4 1 m B) ‖physicalJetMapLinear S hS R1 m s‖ (2 : ℕ)
  have hSquareBound := le_of_le_of_eq hSourceSquare hProduct.symm
  have hSourceNonneg := norm_nonneg ((Q).sourceInsertion m (forward s))
  have hTargetNonneg := mul_nonneg (multiplierBudget_nonneg 4 1 m hB)
    (norm_nonneg (physicalJetMapLinear S hS R1 m s))
  exact (sq_le_sq₀ hSourceNonneg hTargetNonneg).mp hSquareBound

#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalBound

end
end P043GlobalOriginalForwardEnergyAssemblyPart9

