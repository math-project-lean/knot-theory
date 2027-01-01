import P043GlobalRegularEnergyAssembly
import P043CylinderCutoffCovariantBounds
import P043GlobalLocalEnergyTools
import P043OriginalIncomingPhysicalTarget
import P043NativeEnergyIntegration
import P043OriginalOutgoingPhysicalSource
import P043OriginalOutgoingPhysicalForward
import P043GlobalOrderedChannelEnergy
import P043GlobalEndIntegrationAssembly
import P043GlobalCylinderEnergy
import P043GlobalChannelEnergyFinalAssembly
import P043GlobalIncomingOriginalColumnEnergyPrefixAssembly
import P043OriginalIncomingPhysicalTargetValue
import P043GlobalIncomingCylinderReadbackPrefix
import P043GlobalOriginalCylinderIncomingReadbacks
import P043GlobalCapCylinderPhysicalReadback
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043OriginalOutgoingPhysicalTargetValueLiteralAudit
import P043OriginalOutgoingPhysicalDownTargetValue
import P043GlobalOriginalCylinderOutgoingTargetReadbacks
import P043IncomingOriginalBound
import P043OutgoingOriginalBound
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalIncomingOriginalTargetBound. -/
section P043GlobalOriginalForwardEnergyAssemblyPart10

/-! A finite global norm bound for the literal original A-to-incoming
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalTargetBound
open Geometry.GG41Original (IncomingCylinder)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open P043NativeTensorAlgebra NativeFiniteJets
open P043ChannelMeasureTransport P043OriginalPhysicalEndEnergy
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "deckZero" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "orbitType" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "O" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor w.B delta mu
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "rho" => P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B
local notation "pi" => P043PhysicalCylinderProjection.Incoming.projection n
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local notation "forward" => P043OriginalIncomingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu
local notation "old0" s => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R0 s
local notation "old2" s => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R2 s
local notation "ordered" s => NativeTargetJets.alternatingCoreToOrdered Ra R2 s
local notation "e0" m s => P043OriginalEnergyReadback.energy S hS R0 m s
local notation "e2" m s => P043OriginalEnergyReadback.energy S hS R2 m s

p043_incoming_column_observe "cp652_target_001_incoming_energy_read"
theorem energy_read (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra) (p : IncomingCylinder) :
    targetEnergy Q m (forward s) (pi p)=
      P043GlobalOrderedChannelEnergy.energy O 0 m (old0 s.1) p+
      (1/2:ℝ)*P043GlobalOrderedChannelEnergy.energy O 2 m (old2 (ordered s.2.val)) p := by
  have hTarget := P043GlobalOrderedChannelEnergy.target_read Q m (forward s) (pi p)
  have hScalar := P043GlobalCylinderOrderedEnergy.Incoming.energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m (forward s).1 p
  have hTwo := P043GlobalCylinderOrderedEnergy.Incoming.energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m
      (P043NativeEnergyIntegration.targetTwo Q (forward s).2) p
  have hOldScalar := P043GlobalIncomingTargetReadback.old_scalar
    x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 delta mu s
  have hOldTwo := P043GlobalIncomingTargetReadback.old_two
    x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 delta mu s
  have hScalarEnergy := congrArg (fun c : P043GlobalOrderedChannelEnergy.Core O 0 =>
    P043GlobalOrderedChannelEnergy.energy O 0 m c p) hOldScalar
  have hTwoEnergy := congrArg (fun c : P043GlobalOrderedChannelEnergy.Core O 2 =>
    P043GlobalOrderedChannelEnergy.energy O 2 m c p) hOldTwo
  exact hTarget.trans (congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b)
    (hScalar.trans hScalarEnergy) (hTwo.trans hTwoEnergy))

p043_incoming_column_observe "cp652_target_002_incoming_energy_zero"
theorem energy_zero (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (p : UnitS3×ℝ) (hp : p.2<2) : targetEnergy Q m (forward s) p=0 := by
  have hcover := P043PhysicalCylinderProjection.Incoming.projection_surjective n p
  let q := Classical.choose hcover
  have hproj := Classical.choose_spec hcover
  have hpoint := congrArg (targetEnergy Q m (forward s)) hproj
  have hread := energy_read x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s q
  have hheightRaw := congrArg (fun q : UnitS3×ℝ => q.2) hproj
  have hheight : q.2 = p.2 := hheightRaw
  have hlowHeight : q.2 < 2 := lt_of_eq_of_lt hheight hp
  have hzeroScalar := P043GlobalIncomingOriginalEnergy.energy_zero_low
    x d n S hS hAb anchor hR tau hn w delta mu R0 s.1 m q hlowHeight
  have hzeroTwo := P043GlobalIncomingOriginalEnergy.energy_zero_low
    x d n S hS hAb anchor hR tau hn w delta mu R2 (ordered s.2.val) m q hlowHeight
  have hsumZero := congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b) hzeroScalar hzeroTwo
  have hzeroValue : (0:ℝ) + (1/2:ℝ)*0 = 0 := by ring
  exact hpoint.symm.trans (hread.trans (hsumZero.trans hzeroValue))

p043_incoming_column_observe "cp652_target_003_incoming_point_bound"
theorem point_bound (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : IncomingCylinder) :
    targetEnergy Q m (forward s) (pi p)≤
      (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2*
        P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s
          (P043GlobalIncomingOriginalEnergy.clampedPoint x d n S p) := by
  let a := P043GlobalIncomingOriginalEnergy.clampedPoint x d n S p
  let c0 := multiplierBudget 4 0 m B
  let c2 := multiplierBudget 4 2 m B
  have hc0 : 0≤c0 := multiplierBudget_nonneg 4 0 m hB
  have hc2 : 0≤c2 := multiplierBudget_nonneg 4 2 m hB
  have h0 := P043GlobalIncomingOriginalEnergy.point_bound x d n S hS hAb anchor hR tau hn w
    delta mu R0 s.1 m B hB hb p
  have h2 := P043GlobalIncomingOriginalEnergy.point_bound x d n S hS hAb anchor hR tau hn w
    delta mu R2 (ordered s.2.val) m B hB hb p
  have hp0 := P043OriginalEnergyReadback.energy_nonneg S hS R0 m s.1 a
  have hp2 := P043OriginalEnergyReadback.energy_nonneg S hS R2 m (ordered s.2.val) a
  have hC0 : c0^2≤(c0+c2)^2 := pow_le_pow_left₀ hc0 (le_add_of_nonneg_right hc2) 2
  have hC2 : c2^2≤(c0+c2)^2 := pow_le_pow_left₀ hc2 (le_add_of_nonneg_left hc0) 2
  have hUpperScalar := le_trans h0 (mul_le_mul_of_nonneg_right hC0 hp0)
  have hUpperTwo := le_trans h2 (mul_le_mul_of_nonneg_right hC2 hp2)
  have hHalfNonneg : (0:ℝ) ≤ 1/2 := by norm_num
  have hCombined := add_le_add hUpperScalar (mul_le_mul_of_nonneg_left hUpperTwo hHalfNonneg)
  have hFactorReal (budgetScalar energyScalar energyTwo : ℝ) :
      budgetScalar*energyScalar + (1/2:ℝ)*(budgetScalar*energyTwo) =
        budgetScalar*(energyScalar + (1/2:ℝ)*energyTwo) := by
    have hMove := mul_left_comm (1/2:ℝ) budgetScalar energyTwo
    have hAdd := congrArg (fun t : ℝ => budgetScalar*energyScalar + t) hMove
    exact hAdd.trans (mul_add budgetScalar energyScalar ((1/2:ℝ)*energyTwo)).symm
  have hFactored := le_of_le_of_eq hCombined (hFactorReal ((c0+c2)^2) _ _)
  have hRead := energy_read x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s p
  exact le_of_eq_of_le hRead hFactored

p043_incoming_column_observe "cp652_target_004_incoming_tail_bound"
theorem tail_bound (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : UnitS3×Completion.PositiveTime) :
    targetEnergy Q m (forward s) (P043GlobalPhysicalEndIntegral.inclusion p)≤
      (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2*
        P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s (physicalEndPoint S false p) := by
  by_cases hp : p.2.val<2
  · have hzero := energy_zero x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s
      (P043GlobalPhysicalEndIntegral.inclusion p) hp
    have hnonneg := mul_nonneg
      (sq_nonneg (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B))
      (P043OriginalTargetEndEnergy.targetEnergy_nonneg S hS m R0 Ra R2 s (physicalEndPoint S false p))
    exact le_of_eq_of_le hzero hnonneg
  have hsurj := incomingNativeSphereMap_surjective n (NeZero.pos n) p.1
  let y := Classical.choose hsurj
  have hy := Classical.choose_spec hsurj
  let q : IncomingCylinder := (y,p.2.val)
  have hqRaw := congrArg (fun v : UnitS3 => (v,p.2.val)) hy
  have hq : pi q=P043GlobalPhysicalEndIntegral.inclusion p := hqRaw
  have hinput := congrArg (targetEnergy Q m (forward s)) hq
  have h := point_bound x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s B hB hb q
  have hP : P043GlobalIncomingOriginalEnergy.clampedPoint x d n S q=physicalEndPoint S false p := by
    have htime : 1≤p.2.val := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hp)
    simp only [P043GlobalIncomingOriginalEnergy.clampedPoint,q,y,max_eq_right htime,hy]
  have houtput := congrArg (fun v : Completion.Ambient d.disk =>
    (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2 *
      P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s v) hP
  exact le_of_eq_of_le hinput.symm (le_of_le_of_eq h houtput)

p043_incoming_column_observe "cp652_target_005_incoming_finite_bound_at"
theorem finite_bound_at (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : Analytic.A07.targetCore S hS R0 Ra,
      ‖(Q).targetInsertion m (forward s)‖≤C0*‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
        (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s‖ := by
  have hUniformBounds := P043CylinderCutoffCovariantBounds.Incoming.bounds x d n hn S hS anchor w.B m
  let B := Classical.choose hUniformBounds
  have hUniformBoundSpec := Classical.choose_spec hUniformBounds
  have hB := hUniformBoundSpec.1
  have hb := hUniformBoundSpec.2
  let C0 := multiplierBudget 4 0 m B+multiplierBudget 4 2 m B
  have hC0 : 0≤C0 := add_nonneg (multiplierBudget_nonneg 4 0 m hB) (multiplierBudget_nonneg 4 2 m hB)
  refine ⟨C0,hC0,?_⟩
  intro s
  have H := P043GlobalPhysicalEndIntegral.integral_bound S hS anchor false (Q).measure
    (P043GlobalPhysicalEndIntegral.incoming_measure x d n S hS hn anchor w.B)
    (P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s) (targetEnergy Q m (forward s))
    (P043OriginalTargetEndEnergy.targetEnergy_continuous S hS m R0 Ra R2 s)
    (targetEnergy_continuous Q m (forward s))
    (P043OriginalEnergyReadback.targetEnergy_integrable S hS m R0 Ra R2 s)
    (targetEnergy_integrable Q m (forward s))
    (P043OriginalTargetEndEnergy.targetEnergy_nonneg S hS m R0 Ra R2 s)
    (fun p hp=>energy_zero x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s p (lt_of_le_of_lt hp (by norm_num : (1 : ℝ) < 2)))
    C0 (tail_bound x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 m s B hB
      (fun k hk i z hz=>(hb k hk i z hz).2))
  have hChannel := P043ChannelMeasureTransport.target_norm_sq_integral Q m (forward s)
  have hPhysical := P043OriginalEnergyReadback.target_completion_norm_sq_integral S hS m R0 Ra R2 s
  have hOutput := congrArg (fun t : ℝ => C0^2*t) hPhysical
  have hIntegralBound := le_of_le_of_eq H hOutput.symm
  have hChannelSquare := le_of_eq_of_le hChannel hIntegralBound
  have hProduct := mul_pow C0
    ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
      (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s‖ (2 : ℕ)
  have hSquareBound := le_of_le_of_eq hChannelSquare hProduct.symm
  have hChannelNonneg := norm_nonneg ((Q).targetInsertion m (forward s))
  have hPhysicalNonneg := mul_nonneg hC0
    (norm_nonneg (KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
      (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s))
  exact (sq_le_sq₀ hChannelNonneg hPhysicalNonneg).mp hSquareBound


p043_incoming_column_observe "cp652_target_006_incoming_finite_bound"
theorem finite_bound :
    ∃budget : ℝ,0≤budget ∧ ∀s : Analytic.A07.targetCore S hS R0 Ra,
      ‖(Q).targetInsertion (S.order-1) (forward s)‖≤budget*‖Analytic.A07.coreMap S hS R0 Ra R2 s‖ := by
  have hFinalUniformBounds := finite_bound_at x d n S hS hAb pos anchor hR tau hn w D26 delta mu R0 Ra R2 (S.order-1)
  let budget := Classical.choose hFinalUniformBounds
  have hFinalUniformBoundSpec := Classical.choose_spec hFinalUniformBounds
  have hC := hFinalUniformBoundSpec.1
  have h := hFinalUniformBoundSpec.2
  refine ⟨budget,hC,?_⟩
  intro s
  have hNorm := P043OriginalEnergyReadback.target_completion_norm S hS R0 Ra R2 s
  have hBudgetNorm := congrArg (fun normValue : ℝ => budget*normValue) hNorm
  exact le_of_le_of_eq (h s) hBudgetNorm

#print axioms finite_bound_at
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalTargetBound

end
end P043GlobalOriginalForwardEnergyAssemblyPart10

/-! Preserved helper: P043GlobalOutgoingOriginalTargetBound. -/
section P043GlobalOriginalForwardEnergyAssemblyPart11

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalTargetBound
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace OutgoingCylinder)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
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
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local notation "forward" => P043OriginalOutgoingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hn w D26 Ra R2 R0 delta mu
local notation "old0" s => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R0 s
local notation "old2" s => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R2 s
local notation "ordered" s => NativeTargetJets.alternatingCoreToOrdered Ra R2 s
local notation "e0" m s => P043OriginalEnergyReadback.energy S hS R0 m s
local notation "e2" m s => P043OriginalEnergyReadback.energy S hS R2 m s

p043_incoming_column_observe "cp652_target_007_outgoing_energy_read"
theorem energy_read (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra) (p : OutgoingCylinder x d n) :
    targetEnergy Q m (forward s) (pi p)=
      P043GlobalOrderedChannelEnergy.energy O 0 m (old0 s.1) p+
      (1/2:ℝ)*P043GlobalOrderedChannelEnergy.energy O 2 m (old2 (ordered s.2.val)) p := by
  have hTarget := P043GlobalOrderedChannelEnergy.target_read Q m (forward s) (pi p)
  have hScalar := P043GlobalCylinderOrderedEnergy.Outgoing.energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m (forward s).1 p
  have hTwo := P043GlobalCylinderOrderedEnergy.Outgoing.energy_read
    x d n hn S hS hAb anchor w.B D26 delta mu m
      (P043NativeEnergyIntegration.targetTwo Q (forward s).2) p
  have hOldScalar := P043GlobalOutgoingTargetReadback.old_scalar
    x d n S hS hAb pos anchor hn w Ra R2 R0 D26 delta mu s
  have hOldTwo := P043GlobalOutgoingTargetReadback.old_two
    x d n S hS hAb pos anchor hn w Ra R2 R0 D26 delta mu s
  have hScalarEnergy := congrArg (fun c : P043GlobalOrderedChannelEnergy.Core O 0 =>
    P043GlobalOrderedChannelEnergy.energy O 0 m c p) hOldScalar
  have hTwoEnergy := congrArg (fun c : P043GlobalOrderedChannelEnergy.Core O 2 =>
    P043GlobalOrderedChannelEnergy.energy O 2 m c p) hOldTwo
  exact hTarget.trans (congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b)
    (hScalar.trans hScalarEnergy) (hTwo.trans hTwoEnergy))

p043_incoming_column_observe "cp652_target_008_outgoing_energy_zero"
theorem energy_zero (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (p : UnitS3×ℝ) (hp : p.2<2) : targetEnergy Q m (forward s) p=0 := by
  have hcover := P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n p
  let q := Classical.choose hcover
  have hproj := Classical.choose_spec hcover
  have hpoint := congrArg (targetEnergy Q m (forward s)) hproj
  have hread := energy_read x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s q
  have hheightRaw := congrArg (fun q : UnitS3×ℝ => q.2) hproj
  have hheight : q.2 = p.2 := hheightRaw
  have hlowHeight : q.2 < 2 := lt_of_eq_of_lt hheight hp
  have hzeroScalar := P043GlobalOutgoingOriginalEnergy.energy_zero_low
    x d n S hS hAb pos anchor hn w delta mu R0 s.1 m q hlowHeight
  have hzeroTwo := P043GlobalOutgoingOriginalEnergy.energy_zero_low
    x d n S hS hAb pos anchor hn w delta mu R2 (ordered s.2.val) m q hlowHeight
  have hsumZero := congrArg₂ (fun a b : ℝ => a + (1/2:ℝ)*b) hzeroScalar hzeroTwo
  have hzeroValue : (0:ℝ) + (1/2:ℝ)*0 = 0 := by ring
  exact hpoint.symm.trans (hread.trans (hsumZero.trans hzeroValue))

p043_incoming_column_observe "cp652_target_009_outgoing_point_bound"
theorem point_bound (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : OutgoingCylinder x d n) :
    targetEnergy Q m (forward s) (pi p)≤
      (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2*
        P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s
          (P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S p) := by
  let a := P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S p
  let c0 := multiplierBudget 4 0 m B
  let c2 := multiplierBudget 4 2 m B
  have hc0 : 0≤c0 := multiplierBudget_nonneg 4 0 m hB
  have hc2 : 0≤c2 := multiplierBudget_nonneg 4 2 m hB
  have h0 := P043GlobalOutgoingOriginalEnergy.point_bound x d n S hS hAb pos anchor hn w
    delta mu R0 s.1 m B hB hb p
  have h2 := P043GlobalOutgoingOriginalEnergy.point_bound x d n S hS hAb pos anchor hn w
    delta mu R2 (ordered s.2.val) m B hB hb p
  have hp0 := P043OriginalEnergyReadback.energy_nonneg S hS R0 m s.1 a
  have hp2 := P043OriginalEnergyReadback.energy_nonneg S hS R2 m (ordered s.2.val) a
  have hC0 : c0^2≤(c0+c2)^2 := pow_le_pow_left₀ hc0 (le_add_of_nonneg_right hc2) 2
  have hC2 : c2^2≤(c0+c2)^2 := pow_le_pow_left₀ hc2 (le_add_of_nonneg_left hc0) 2
  have hUpperScalar := le_trans h0 (mul_le_mul_of_nonneg_right hC0 hp0)
  have hUpperTwo := le_trans h2 (mul_le_mul_of_nonneg_right hC2 hp2)
  have hHalfNonneg : (0:ℝ) ≤ 1/2 := by norm_num
  have hCombined := add_le_add hUpperScalar (mul_le_mul_of_nonneg_left hUpperTwo hHalfNonneg)
  have hFactorReal (budgetScalar energyScalar energyTwo : ℝ) :
      budgetScalar*energyScalar + (1/2:ℝ)*(budgetScalar*energyTwo) =
        budgetScalar*(energyScalar + (1/2:ℝ)*energyTwo) := by
    have hMove := mul_left_comm (1/2:ℝ) budgetScalar energyTwo
    have hAdd := congrArg (fun t : ℝ => budgetScalar*energyScalar + t) hMove
    exact hAdd.trans (mul_add budgetScalar energyScalar ((1/2:ℝ)*energyTwo)).symm
  have hFactored := le_of_le_of_eq hCombined (hFactorReal ((c0+c2)^2) _ _)
  have hRead := energy_read x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s p
  exact le_of_eq_of_le hRead hFactored

p043_incoming_column_observe "cp652_target_010_outgoing_tail_bound"
theorem tail_bound (m : ℕ) (s : Analytic.A07.targetCore S hS R0 Ra)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (p : UnitS3×Completion.PositiveTime) :
    targetEnergy Q m (forward s) (P043GlobalPhysicalEndIntegral.inclusion p)≤
      (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2*
        P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s (physicalEndPoint S true p) := by
  by_cases hp : p.2.val<2
  · have hzero := energy_zero x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s
      (P043GlobalPhysicalEndIntegral.inclusion p) hp
    have hnonneg := mul_nonneg
      (sq_nonneg (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B))
      (P043OriginalTargetEndEnergy.targetEnergy_nonneg S hS m R0 Ra R2 s (physicalEndPoint S true p))
    exact le_of_eq_of_le hzero hnonneg
  have hsurj := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  let y := Classical.choose hsurj
  have hy := Classical.choose_spec hsurj
  let q : OutgoingCylinder x d n := (y,p.2.val)
  have hqRaw := congrArg (fun v : UnitS3 => (v,p.2.val)) hy
  have hq : pi q=P043GlobalPhysicalEndIntegral.inclusion p := hqRaw
  have hinput := congrArg (targetEnergy Q m (forward s)) hq
  have h := point_bound x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s B hB hb q
  have hP : P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S q=physicalEndPoint S true p := by
    have htime : 1≤p.2.val := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt hp)
    simp only [P043GlobalOutgoingOriginalEnergy.clampedPoint,q,y,max_eq_right htime,hy]
  have houtput := congrArg (fun v : Completion.Ambient d.disk =>
    (multiplierBudget 4 0 m B+multiplierBudget 4 2 m B)^2 *
      P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s v) hP
  exact le_of_eq_of_le hinput.symm (le_of_le_of_eq h houtput)

p043_incoming_column_observe "cp652_target_011_outgoing_finite_bound_at"
theorem finite_bound_at (m : ℕ) :
    ∃C0 : ℝ,0≤C0 ∧ ∀s : Analytic.A07.targetCore S hS R0 Ra,
      ‖(Q).targetInsertion m (forward s)‖≤C0*‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
        (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s‖ := by
  have hUniformBounds := P043CylinderCutoffCovariantBounds.Outgoing.bounds x d n hn S hS anchor w.B m
  let B := Classical.choose hUniformBounds
  have hUniformBoundSpec := Classical.choose_spec hUniformBounds
  have hB := hUniformBoundSpec.1
  have hb := hUniformBoundSpec.2
  let C0 := multiplierBudget 4 0 m B+multiplierBudget 4 2 m B
  have hC0 : 0≤C0 := add_nonneg (multiplierBudget_nonneg 4 0 m hB) (multiplierBudget_nonneg 4 2 m hB)
  refine ⟨C0,hC0,?_⟩
  intro s
  have H := P043GlobalPhysicalEndIntegral.integral_bound S hS anchor true (Q).measure
    (P043GlobalPhysicalEndIntegral.outgoing_measure x d n S hS hn anchor w.B)
    (P043OriginalEnergyReadback.targetEnergy S hS m R0 Ra R2 s) (targetEnergy Q m (forward s))
    (P043OriginalTargetEndEnergy.targetEnergy_continuous S hS m R0 Ra R2 s)
    (targetEnergy_continuous Q m (forward s))
    (P043OriginalEnergyReadback.targetEnergy_integrable S hS m R0 Ra R2 s)
    (targetEnergy_integrable Q m (forward s))
    (P043OriginalTargetEndEnergy.targetEnergy_nonneg S hS m R0 Ra R2 s)
    (fun p hp=>energy_zero x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s p (lt_of_le_of_lt hp (by norm_num : (1 : ℝ) < 2)))
    C0 (tail_bound x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 m s B hB
      (fun k hk i z hz=>(hb k hk i z hz).2))
  have hChannel := P043ChannelMeasureTransport.target_norm_sq_integral Q m (forward s)
  have hPhysical := P043OriginalEnergyReadback.target_completion_norm_sq_integral S hS m R0 Ra R2 s
  have hOutput := congrArg (fun t : ℝ => C0^2*t) hPhysical
  have hIntegralBound := le_of_le_of_eq H hOutput.symm
  have hChannelSquare := le_of_eq_of_le hChannel hIntegralBound
  have hProduct := mul_pow C0
    ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
      (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s‖ (2 : ℕ)
  have hSquareBound := le_of_le_of_eq hChannelSquare hProduct.symm
  have hChannelNonneg := norm_nonneg ((Q).targetInsertion m (forward s))
  have hPhysicalNonneg := mul_nonneg hC0
    (norm_nonneg (KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS m R0 Ra R2
      (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) s))
  exact (sq_le_sq₀ hChannelNonneg hPhysicalNonneg).mp hSquareBound


p043_incoming_column_observe "cp652_target_012_outgoing_finite_bound"
theorem finite_bound :
    ∃budget : ℝ,0≤budget ∧ ∀s : Analytic.A07.targetCore S hS R0 Ra,
      ‖(Q).targetInsertion (S.order-1) (forward s)‖≤budget*‖Analytic.A07.coreMap S hS R0 Ra R2 s‖ := by
  have hFinalUniformBounds := finite_bound_at x d n S hS hAb pos anchor hn w D26 delta mu R0 Ra R2 (S.order-1)
  let budget := Classical.choose hFinalUniformBounds
  have hFinalUniformBoundSpec := Classical.choose_spec hFinalUniformBounds
  have hC := hFinalUniformBoundSpec.1
  have h := hFinalUniformBoundSpec.2
  refine ⟨budget,hC,?_⟩
  intro s
  have hNorm := P043OriginalEnergyReadback.target_completion_norm S hS R0 Ra R2 s
  have hBudgetNorm := congrArg (fun normValue : ℝ => budget*normValue) hNorm
  exact le_of_le_of_eq (h s) hBudgetNorm

#print axioms finite_bound_at
#print axioms finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalTargetBound

end
end P043GlobalOriginalForwardEnergyAssemblyPart11
