import P043TargetOrderedTwoLinearity
import P043GlobalTargetReadbacksAssembly
set_option linter.unusedSectionVars false



/-! Preserved helper: P043RotationCompactOriginalTargetReadbacks. -/
section P043GlobalTargetReadbacksAssemblyPart3

/-! Literal all-slot normalized readbacks for the genuine original
scalar plus self-dual two-form forward compact column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget
open Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P037OriginalSourceSections P037PairedNative P026FullFamilyGroupoid NativeTargetJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (s0 : OriginalCore S 0 R0) (s2 : SelfDualCore S hS Ra)
local notation "src" => source x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2
local notation "fullSrc" => full x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2
local notation "full0" => P043RotationFullOrderedSection.scalar fullSrc
  (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
local notation "full2" => P043RotationFullOrderedSection.two fullSrc
  (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)

p043_channel_observe "global_target_009_full_scalar_noncap" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_scalar_noncap (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain) :
    (full0).value (.inr (.inr j)) z=
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R0 s0 j z := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hScalarRead := P043RotationFullOrderedSection.scalar_read fullSrc
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (.inr (.inr j)) z v
  refine hScalarRead.trans ?_
  change P043RotationCanonicalSection.multipliedScalar w.Q.D7.charts f src (.inr (.inr j)) z=_
  have hSourceRead := P043RotationCanonicalSection.multipliedScalar_on_source
    w.Q.D7.charts src f w.Q.g w.Q.D5 ⟨.inr (.inr j),⟨j,rfl⟩⟩ z hz
  refine hSourceRead.trans ?_
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
      P043RotationNoncap.ordered x d n S R0 s0
        (P043RotationOriginalSource.noncapIndex x d n S ⟨.inr (.inr j),⟨j,rfl⟩⟩) z 0=_
  have hIndexRead := congrArg
    (fun k : P026NoncapBundle.Index x d n S =>
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R0 s0 k z 0)
    (P043RotationOriginalSource.noncapIndex_mk x d n S j)
  refine hIndexRead.trans ?_
  have hv : v=(0 : Fin 0→E4) := Subsingleton.elim _ _
  have hEval := ContinuousMultilinearMap.smul_apply
    (P043RotationNoncap.ordered x d n S R0 s0 j z)
    (f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z))
    (0 : Fin 0→E4)
  have hOutputAtZero := congrArg
    (fun w0 : Fin 0→E4 =>
      (f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R0 s0 j z) w0)
    hv
  exact hEval.symm.trans hOutputAtZero.symm

p043_channel_observe "global_target_010_full_two_noncap" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_two_noncap (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain) :
    (full2).value (.inr (.inr j)) z=
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R2 (alternatingCoreToOrdered Ra R2 s2.val) j z := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hTwoRead := P043RotationFullOrderedSection.two_read fullSrc
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    (.inr (.inr j)) z v
  refine hTwoRead.trans ?_
  change (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts f src (.inr (.inr j)) z) v=_
  have hSourceRead := P043RotationCanonicalSection.multipliedTwo_on_source
    w.Q.D7.charts src f w.Q.g w.Q.D5 ⟨.inr (.inr j),⟨j,rfl⟩⟩ z hz
  have hSourcePointwise := congrArg
    (fun t : E4 [⋀^Fin 2]→L[ℝ]AdjointModel => t v) hSourceRead
  refine hSourcePointwise.trans ?_
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
      P043RotationOriginalTargetSource.two x d n S Ra R2 s2.val
        ⟨.inr (.inr j),⟨j,rfl⟩⟩ z v=_
  have hTargetSlots := P043RotationOriginalTargetSource.two_all_slots
    x d n S Ra R2 s2.val ⟨.inr (.inr j),⟨j,rfl⟩⟩ z v
  have hScaledSlots := congrArg
    (fun value : AdjointModel =>
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) • value)
    hTargetSlots
  refine hScaledSlots.trans ?_
  have hIndexRead := congrArg
    (fun k : P026NoncapBundle.Index x d n S =>
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R2
          (alternatingCoreToOrdered Ra R2 s2.val) k z v)
    (P043RotationOriginalSource.noncapIndex_mk x d n S j)
  refine hIndexRead.trans ?_
  rfl

p043_channel_observe "global_target_011_full_scalar_zero" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_scalar_zero (i : Normalized809Index x d n S) (z : E4)
    (hf : f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (full0).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hScalarRead := P043RotationFullOrderedSection.scalar_read fullSrc
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    i z v
  refine hScalarRead.trans ?_
  change P043RotationCanonicalSection.multipliedScalar w.Q.D7.charts f src i z=0
  change f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) •
    P037OriginalSourceSections.canonicalScalar src i z = 0
  exact (congrArg
    (fun c : ℝ => c • P037OriginalSourceSections.canonicalScalar src i z) hf).trans
    (zero_smul ℝ (P037OriginalSourceSections.canonicalScalar src i z))

p043_channel_observe "global_target_012_full_two_zero" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem full_two_zero (i : Normalized809Index x d n S) (z : E4)
    (hf : f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (full2).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hTwoRead := P043RotationFullOrderedSection.two_read fullSrc
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 s0 s2)
    i z v
  refine hTwoRead.trans ?_
  change (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts f src i z) v=0
  have hMapZero := (congrArg
    (fun c : ℝ => c • P037OriginalSourceSections.canonicalTwo src i z) hf).trans
    (zero_smul ℝ (P037OriginalSourceSections.canonicalTwo src i z))
  have hPointwiseZero := congrArg
    (fun t : E4 [⋀^Fin 2]→L[ℝ]AdjointModel => t v) hMapZero
  refine hPointwiseZero.trans ?_
  rfl

#print axioms full_scalar_noncap
#print axioms full_two_noncap
#print axioms full_two_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget

end
end P043GlobalTargetReadbacksAssemblyPart3

/-! Preserved helper: P043GlobalCapCylinderTargetReadback. -/
section P043GlobalTargetReadbacksAssemblyPart4
/-! The genuine forward cap-to-cylinder TARGET terms on the literal N01
physical channel types. The incoming lift uses the actual radial Jacobian
on the full cap; the remaining quotient steps keep every original chart
value. The original signed law is proved before quotient descent. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderTargetReadback
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g0" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cv0
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "zg0" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "zg1" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "CP" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (dc mc dz mz : ℝ)
local notation "lift" => P043CoreCapCylinderPhysicalTarget.Incoming.capLift x d n hn S hS hAb anchor B D26 dc mc
local notation "native" => P043CoreCapCylinderPhysicalTarget.Incoming.nativeForward x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "forward" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "capOld" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26

p043_channel_observe "global_target_013_cap_scalar" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem cap_scalar (s : (CP dc mc).TargetCore) : letI := CS;
    (lift s).1=capOld s.1 := rfl

p043_channel_observe "global_target_014_cap_two" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem cap_two (s : (CP dc mc).TargetCore) : letI := CS;
    P043NativeEnergyIntegration.targetTwo (CN dc) (lift s).2=
      capOld (P043NativeEnergyIntegration.targetTwo (CP dc mc) s.2) := by
  letI := CS
  change NativeTargetJets.alternatingCoreToOrdered (CN dc).alternating2 ((CN dc).ordered 2)
    (P043CoreCapCylinderGlobalTarget.two x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L Dc s.2.val)=_
  have hTwoInclusion := P043CoreCapCylinderGlobalTarget.two_inclusion
    x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L Dc s.2.val
  refine hTwoInclusion.trans ?_
  rfl

p043_channel_observe "global_target_015_forward_scalar" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem forward_scalar (s : (CP dc mc).TargetCore) : letI := CS;
    cylinderOld (forward s).1=
      P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 0 (capOld s.1) := by
  letI := CS
  have h := P043GlobalRefinementTargetReadback.old_downOrdered x d S hS hAb anchor D26
    SphereTimeModel Z zcv G h0 ha ht Dz (native s).1
    (P043CoreCapCylinderPhysicalTarget.Incoming.forward_scalar_signed x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  calc
    _=(native s).1 := h
    _=_ := by
      change (P043CoreCapCylinderNativeTarget.Incoming.toCylinder x d n hn S hS hAb anchor B dc dz mz (lift s)).1=_
      rw [P043CoreCapCylinderNativeTarget.Incoming.scalar_read,cap_scalar]

p043_channel_observe "global_target_016_forward_two" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem forward_two (s : (CP dc mc).TargetCore) : letI := CS;
    cylinderOld (P043NativeEnergyIntegration.targetTwo (ZP dz mz) (forward s).2)=
      P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 2
        (capOld (P043NativeEnergyIntegration.targetTwo (CP dc mc) s.2)) := by
  letI := CS
  have h := P043GlobalRefinementTargetReadback.old_downTwo x d S hS hAb anchor D26
    SphereTimeModel Z zcv G h0 ha ht Dz (native s).2.val
    (P043CoreCapCylinderPhysicalTarget.Incoming.forward_two_signed x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  calc
    _=P043NativeEnergyIntegration.targetTwo (ZN dz mz) (native s).2 := h
    _=_ := by
      change NativeTargetJets.alternatingCoreToOrdered (ZN dz mz).alternating2 ((ZN dz mz).ordered 2)
        (P043CoreCapCylinderNativeTarget.Incoming.toCylinder x d n hn S hS hAb anchor B dc dz mz (lift s)).2.val=_
      rw [P043CoreCapCylinderNativeTarget.Incoming.ordered_two_read]
      exact congrArg (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 2)
        (cap_two x d n hn S hS hAb anchor B D26 dc mc s)
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryPhysicalCap x d) := KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "h0c" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hac" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htc" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gq" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "zg0" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "zg1" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "CP" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZN" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (dc mc dz mz : ℝ)
local notation "lift" => P043CoreCapCylinderPhysicalTarget.Outgoing.capLift x d n hn S hS hAb anchor B D26 dc mc
local notation "native" => P043CoreCapCylinderPhysicalTarget.Outgoing.nativeForward x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "forward" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "capOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26

p043_channel_observe "global_target_017_cap_scalar" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem cap_scalar (s : (CP dc mc).TargetCore) : letI := CS;
    (lift s).1=capOld s.1 := rfl

p043_channel_observe "global_target_018_cap_two" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem cap_two (s : (CP dc mc).TargetCore) : letI := CS;
    P043NativeEnergyIntegration.targetTwo (CN dc) (lift s).2=
      capOld (P043NativeEnergyIntegration.targetTwo (CP dc mc) s.2) := by
  letI := CS
  letI : T2Space (KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
    KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
  change NativeTargetJets.alternatingCoreToOrdered (CN dc).alternating2 ((CN dc).ordered 2)
    (P043CoreCapCylinderRefinementTarget.upTwo x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s.2.val)=_
  have hTwoInclusion := P043CoreCapCylinderRefinementTarget.upTwo_inclusion
    x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s.2.val
  refine hTwoInclusion.trans ?_
  rfl

p043_channel_observe "global_target_019_forward_scalar" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem forward_scalar (s : (CP dc mc).TargetCore) : letI := CS;
    cylinderOld (forward s).1=
      P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 0 (capOld s.1) := by
  letI := CS
  have h := P043GlobalRefinementTargetReadback.old_downOrdered x d S hS hAb anchor D26
    OutgoingNativeProductModel Z zcv G h0 ha ht Dz (native s).1
    (P043CoreCapCylinderPhysicalTarget.Outgoing.forward_scalar_signed x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  calc
    _=(native s).1 := h
    _=_ := by
      change (P043CoreCapCylinderNativeTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B dc dz mz (lift s)).1=_
      rw [P043CoreCapCylinderNativeTarget.Outgoing.scalar_read,cap_scalar]

p043_channel_observe "global_target_020_forward_two" -- P043_CP496_COMMAND_OBSERVATION_ONLY
theorem forward_two (s : (CP dc mc).TargetCore) : letI := CS;
    cylinderOld (P043NativeEnergyIntegration.targetTwo (ZP dz mz) (forward s).2)=
      P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 2
        (capOld (P043NativeEnergyIntegration.targetTwo (CP dc mc) s.2)) := by
  letI := CS
  have h := P043GlobalRefinementTargetReadback.old_downTwo x d S hS hAb anchor D26
    OutgoingNativeProductModel Z zcv G h0 ha ht Dz (native s).2.val
    (P043CoreCapCylinderPhysicalTarget.Outgoing.forward_two_signed x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  calc
    _=P043NativeEnergyIntegration.targetTwo (ZN dz mz) (native s).2 := h
    _=_ := by
      change NativeTargetJets.alternatingCoreToOrdered (ZN dz mz).alternating2 ((ZN dz mz).ordered 2)
        (P043CoreCapCylinderNativeTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B dc dz mz (lift s)).2.val=_
      rw [P043CoreCapCylinderNativeTarget.Outgoing.ordered_two_read]
      exact congrArg (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 2)
        (cap_two x d n hn S hS hAb anchor B D26 dc mc s)
end Outgoing

#print axioms Incoming.forward_scalar
#print axioms Incoming.forward_two
#print axioms Outgoing.forward_scalar
#print axioms Outgoing.forward_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderTargetReadback

end
end P043GlobalTargetReadbacksAssemblyPart4

