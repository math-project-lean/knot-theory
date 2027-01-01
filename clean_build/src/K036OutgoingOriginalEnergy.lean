import FastBound
import P043GlobalOriginalEnergySupport
import P043SourceLocalInverseCompactReadbacksPrefixAssembly
import P043SourceLocalInverseIncomingLinearPrefixAssembly
import P043SourceLocalInverseOutgoingColumnFinalAssembly
import P043SourceLocalInverseCapsLinearPrefixAssembly
import P043OutgoingColumnLinearMap
import P043SourceLocalInverseOriginalColumnAssembly
import P043GlobalRegularEnergyAssembly
import P043CylinderCutoffCovariantBounds
import P043GlobalLocalEnergyTools
import P043OriginalIncomingPhysicalTarget
import P043OriginalIncomingPhysicalTargetValue
import P043OriginalOutgoingPhysicalSource
import P043OriginalOutgoingPhysicalForward
import P043GlobalOrderedChannelEnergy
import P043GlobalEndIntegrationAssembly
import P043GlobalCylinderEnergy
import P043GlobalIncomingCylinderReadbackPrefix
import P043GlobalOriginalCylinderIncomingReadbacks
import P043GlobalCapCylinderPhysicalReadback
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043OriginalOutgoingPhysicalTargetValueLiteralAudit
import P043OriginalOutgoingPhysicalDownTargetValue
import P043GlobalOriginalCylinderOutgoingTargetReadbacks
import P043IncomingOriginalBound
import P043OutgoingOriginalBound
import P043SourceIncomingPhysicalReadPrefix
import P043CanonicalOutgoingColumnRead
import P043InverseOutgoingPhysicalColumn
import P043SourceLocalInversePhysicalEndsAssembly
import P043SourceLocalInversePhysicalEndsTail
import P043SourceLocalInversePhysical024
import P043SourceLocalInversePhysical025_026
import P043SourceLocalInversePhysical027
import P043SourceLocalInversePhysical028
import P043SourceLocalInversePhysical029_032
import P043SourceLocalInversePhysical033_039
import P043SourceLocalInversePhysical040_045
import P043SourceLocalInversePhysical046_050
import P043SourceLocalInversePhysical051_053
import P043SourceLocalInversePhysical061_062
import P043SourceLocalInversePhysical054_060
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 300000
section P043GlobalOriginalInverseEnergyAssemblyPart3

/-! The literal cylinder-to-original inverse g column, read in the same
positive cylinder chart.  The inverse derivative and inverse colour
cancel before differentiating; finite jets are those of g times input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalColumnEnergy
open Geometry.GG41Product
open Geometry.GG41Original (OutgoingBoundary outgoingBoundaryChartedSpace)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
open P043RotationNativeCoordinates P043OriginalOutgoingInverseGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B
local notation "backward" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "lift" => P043OriginalOutgoingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
variable (s :
    (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore) (i : (Geometry.GG41Original.OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : Model 4)
  (hp0 :
    ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
      (Geometry.GG41Original.OutgoingBoundary x d n)×ℝ)∈active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn i z0 hp0 R1 (backward s)
private theorem inverse_slot_read
    {slotDomain slotCylinder slotPhysical : Type*}
    [NormedAddCommGroup slotDomain] [NormedSpace ℝ slotDomain]
    [NormedAddCommGroup slotCylinder] [NormedSpace ℝ slotCylinder]
    [NormedAddCommGroup slotPhysical] [NormedSpace ℝ slotPhysical]
    (e : slotCylinder ≃L[ℝ] slotPhysical)
    (D : slotDomain →L[ℝ] slotPhysical) (A₀ : slotCylinder →L[ℝ] slotPhysical)
    (K₀ C₀ : slotDomain →L[ℝ] slotCylinder)
    (hComp : D=A₀.comp K₀) (hChart : K₀=C₀) (hPost : ∀ u, e u=A₀ u) (t : slotDomain) :
    e.symm (D t)=C₀ t := by
  calc
    _ = e.symm (A₀ (K₀ t)) := congrArg (fun M : slotDomain →L[ℝ] slotPhysical => e.symm (M t)) hComp
    _ = e.symm (A₀ (C₀ t)) :=
      congrArg (fun M : slotDomain →L[ℝ] slotCylinder => e.symm (A₀ (M t))) hChart
    _ = e.symm (e (C₀ t)) := congrArg (fun u : slotPhysical => e.symm u) (hPost (C₀ t)).symm
    _ = _ := e.symm_apply_apply _

private theorem inverse_weighted_read {coeff model physical : Type*}
    [NormedAddCommGroup coeff] [NormedSpace ℝ coeff]
    [NormedAddCommGroup model] [NormedSpace ℝ model]
    [NormedAddCommGroup physical] [NormedSpace ℝ physical]
    (F : coeff ≃ₗᵢ[ℝ] physical) (G : model ≃ₗᵢ[ℝ] physical)
    (left : coeff) (right : physical) (weight : ℝ) (value : coeff)
    (hread : G.symm (F left)=G.symm right) (hback : right=weight • F value) :
    left=weight • value := by
  apply F.injective
  exact (G.symm.injective hread).trans (hback.trans (map_smul F weight value).symm)

private theorem rank_one_ext {coeff : Type*} [NormedAddCommGroup coeff] [NormedSpace ℝ coeff]
    (left right : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) coeff)
    (h : ∀ v : Fin 1→E4, left v=right v) : left=right :=
  ContinuousMultilinearMap.ext h

private theorem combine_reads {slotResult : Type*} (a b c d : slotResult)
    (h₁ : a=b) (h₂ : b=c) (h₃ : c=d) : a=d :=
  h₁.trans (h₂.trans h₃)

private theorem weighted_read_congr {coeff : Type*} [SMul ℝ coeff]
    (left mid right : coeff) (a b : ℝ)
    (hleft : left=a • mid) (hmid : mid=right) (hweight : a=b) :
    left=b • right :=
  hleft.trans ((congrArg (fun t : coeff => a • t) hmid).trans (congrArg (fun r : ℝ => r • right) hweight))

private theorem energy_bound_chain (original direct rawValue target finalEnergy : ℝ)
    (h₁ : original=direct) (h₂ : rawValue=direct) (h₃ : rawValue=target)
    (h₄ : target≤finalEnergy) (ret : ℝ) (h₅ : finalEnergy=ret) :
    original≤ret :=
  le_of_eq_of_le (h₁.trans (h₂.symm.trans h₃)) (le_of_le_of_eq h₄ h₅)

include s

theorem raw_read (z : E4) (hz : z∈U) : raw z=rho ((C i).symm z) • (lift s).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let a := κ z
  let p : deep x d n := ⟨a.val, a.property.1, hz.2⟩
  have hpv : p.val = (C i).symm z := chart_read x d n (C i) z0 hp0 z hz.1
  let e := derivative x d n hn S hS anchor w.B p
  let DP : E4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) P z
  let DA : BoundaryCoord × ℝ →L[ℝ] Model 4 :=
    mfderiv J (𝓡 4) (P043OriginalOutgoingCylinderTensor.point x d n S) a
  let DK : E4 →L[ℝ] (BoundaryCoord × ℝ) := mfderiv (𝓡 4) J κ z
  let DC : E4 →L[ℝ] (BoundaryCoord × ℝ) := mfderiv (𝓡 4) J (C i).symm z
  have hComp : DP = DA.comp DK :=
    mfderiv_comp z (((point_smooth x d n S) a).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hChart : DK = DC := chart_derivative x d n (C i) z0 hp0 z hz.1
  have hPost (t : BoundaryCoord × ℝ) : e t = DA t :=
    derivative_read x d n hn S hS anchor w.B p t
  have hSlot (t : E4) : e.symm (DP t) = DC t := by
    k036_bind (inverse_slot_read (slotDomain := E4) (slotCylinder := BoundaryCoord × ℝ)
      (slotPhysical := Model 4)) from_slots [e,DP,DA,DK,DC,hComp,hChart,hPost,t]
  have hEval (v : Fin 1 → E4) :
      raw z v = (rho ((C i).symm z) • (lift s).val i z) v := by
    let F := physicalFrame x d n S hS hAb anchor a
    let F₀ := P026Ordinary.actualOriginalFrame S.bundle (P z)
    let u : Fin 1 → Model 4 := fun k => DP (v k)
    let t := physicalTensor S R1 (backward s) (P z) u
    let readSlots : Fin 1 → BoundaryCoord × ℝ := fun k => e.symm (u k)
    let newSlots : Fin 1 → BoundaryCoord × ℝ := fun k => DC (v k)
    let value := tangent x d S hS hAb anchor J C cv (lift s) p.val readSlots
    have hFrame : F₀.symm (F (raw z v)) = F₀.symm t := by
      k036_done (P043GlobalOutgoingRegularEnergy.raw_read
        x d n S hS hAb anchor hn i z0 hp0 R1 (backward s) z v)
    have hPhysical : t=rho p.val • F value := by
      k036_done (P043OriginalOutgoingPhysicalInverse.sourceLinear_deep
        x d n S hS hAb pos anchor hn w D26 R1 delta mu s p u)
    have hRead : raw z v=rho p.val • value := by
      k036_bind (inverse_weighted_read (coeff := V0) (model := AdjointModel)
        (physical := Fiber S.bundle (P z))) from_slots [F,F₀,raw z v,t,rho p.val,value,hFrame,hPhysical]
    have hInput : readSlots = newSlots := funext (fun k => hSlot (v k))
    have hChangeSlots := congrArg
      (fun slots : Fin 1 → BoundaryCoord × ℝ =>
        tangent x d S hS hAb anchor J C cv (lift s) p.val slots) hInput
    have hChangeBase := congrArg
      (fun q : Y × ℝ => tangent x d S hS hAb anchor J C cv (lift s) q newSlots) hpv
    have hChartRead := tangent_chart x d S hS hAb anchor J C cv (lift s) i z hz.1.1 v
    have hNative : value = (lift s).val i z v := by
      k036_bind (combine_reads (slotResult := V0)) from_slots
        [value, tangent x d S hS hAb anchor J C cv (lift s) p.val newSlots,
          tangent x d S hS hAb anchor J C cv (lift s) ((C i).symm z) newSlots,
          (lift s).val i z v,hChangeSlots,hChangeBase,hChartRead]
    have hCutoff := congrArg (fun q : Y × ℝ => rho q) hpv
    k036_bind (weighted_read_congr (coeff := V0)) from_slots
      [raw z v,value,(lift s).val i z v,rho p.val,rho ((C i).symm z),hRead,hNative,hCutoff]
  k036_bind (rank_one_ext (coeff := V0)) from_slots
    [raw z,rho ((C i).symm z) • (lift s).val i z,hEval]

theorem regular_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (z : E4) (hz : z∈U) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) (P z).val≤
      (multiplierBudget 4 1 m B)^2*nativeJetEnergy Conn g (lift s) m i z := by
  let ρloc : E4→ℝ := fun y => rho ((C i).symm y)
  let native := lift s
  let pc := P z
  let frame := Geometry.GG37.nativeMetricFrame A g i z
  let LC := P026LC.nativeLC A g i
  let zeroConnection : E4 → E4 →L[ℝ] V0 →L[ℝ] V0 := 0
  let multiplied := fun y : E4 => ρloc y • native.val i y
  let original := P043OriginalEnergyReadback.energy S hS R1 m (backward s) pc.val
  let direct := nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS)
    (backward s) m (.inr pc) (regularCenter S pc)
  let rawJet := jetEnergy LC zeroConnection raw m frame z
  let productJet := jetEnergy LC zeroConnection multiplied m frame z
  let boundJet := (multiplierBudget 4 1 m B)^2 * jetEnergy LC zeroConnection (native.val i) m frame z
  let boundNative := (multiplierBudget 4 1 m B)^2 * nativeJetEnergy Conn g native m i z
  have hU := P043GlobalOutgoingRegularEnergy.domain_open x d n hn i z0 hp0
  have hrho : ContDiffOn ℝ ∞ ρloc U :=
    ((P043RotationPhysicalCutoff.outgoing_g_smooth x d n S hn anchor w.B hS).comp_contMDiffOn
      (C i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=>h.1.1)
  have hcore : ContDiffOn ℝ ∞ (native.val i) U :=
    (NativeCompactCore.core_smooth native i).mono (fun _ hy=>hy.1.1)
  have he := (P043OriginalEnergyReadback.energy_spec S hS R1 m (backward s)).2.2.2
    (.inr pc) (regularCenter S pc) (regularCenter_mem S pc)
  have hp : (originalNativeAtlas S).projection (.inr pc) (regularCenter S pc)=pc.val :=
    congrArg Subtype.val (regularCenter_point S pc)
  have hEnergy : original=direct := by
    k036_done ((congrArg (P043OriginalEnergyReadback.energy S hS R1 m (backward s)) hp).symm.trans he)
  have hRaw : rawJet=direct := by
    k036_done (P043GlobalOutgoingRegularEnergy.raw_energy
      x d n S hS hAb pos anchor hn w.B i z0 hp0 R1 (backward s) m z hz)
  have hOn : EqOn raw multiplied U := by
    intro y hy
    k036_done (raw_read x d n S hS hAb pos anchor hn w D26 delta mu R1 s i z0 hp0 y hy)
  have hCongruent : rawJet=productJet := by
    k036_done (P043GlobalLocalEnergyTools.energy_congrOn LC zeroConnection raw
      multiplied hU hOn m frame z hz)
  have hBound : productJet≤boundJet := by
    k036_done (scalar_mul_jet_energy_bound LC zeroConnection hU
      ((P026LC.nativeLC_smooth A g i).mono (fun _ h => h.1.1)) contDiffOn_const
      ρloc (native.val i) hrho hcore m z hz frame B hB (fun k hk => hb k hk i z hz.1.1))
  have hNative := nativeJetEnergy_eq_jetEnergy Conn g native m i z
  have hRight : boundJet=boundNative := by
    k036_done (congrArg (fun value : ℝ => (multiplierBudget 4 1 m B)^2 * value) hNative.symm)
  k036_bind energy_bound_chain from_slots
    [original,direct,rawJet,productJet,boundJet,hEnergy,hRaw,hCongruent,hBound,boundNative,hRight]

#print axioms raw_read
#print axioms regular_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalColumnEnergy

end
end P043GlobalOriginalInverseEnergyAssemblyPart3

/-! Preserved helper: P043GlobalOutgoingInverseOriginalSupport. -/
section P043GlobalOriginalInverseEnergyAssemblyPart4

/-! The actual outgoing inverse output has its true compact support in
the physical original end at time at least two.  All finite jet energies
vanish outside that support, with no regular-only support substitution. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalSupport
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalOutgoingInverseSupport P043OriginalOutgoingPhysicalInverse
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "backward" => sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "lift" => liftCore x d n S hS hAb anchor hn w D26 delta mu
variable (s :
    (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore)
include s
local notation "K" => supportSet x d n S hS hAb anchor hn (lift s)
local notation "T" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn w.B (lift s)
local notation "H" => P043OriginalOutgoingInverseCoverage.localData x d n S hS hAb pos anchor hn w D26
  (lift s) (liftCore_signed x d n S hS hAb anchor hn w D26 delta mu s)

theorem core_zero (j : OriginalNativeChart S) (z : Model 4)
    (hz : z∈(originalNativeAtlas S).domain j) (hp : originalNativeProjection S j z∉K) :
    (backward s).val j z=0 := by
  exact P043RotationOriginalLocalCore.family_support S T H K
    (supportSet_compact x d n S hS hAb anchor hn (lift s))
    (tensor_zero x d n S hS hAb anchor hn w.B (lift s)) j z hz hp

theorem support_end : K⊆P043GlobalPhysicalEndInverseIntegral.endRegion S true := by
  intro p hp
  obtain ⟨y, t, ht, he⟩ := supportSet_inside x d n S hS hAb anchor hn (lift s) p hp
  exact ⟨(y.val.2, t), lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht, he.symm⟩

theorem support_time (p : UnitS3×Completion.PositiveTime) (hp : p.2.val<2) :
    P043OriginalPhysicalEndEnergy.physicalEndPoint S true p∉K := by
  intro hk
  obtain ⟨y,t,ht,he⟩ := supportSet_inside x d n S hS hAb anchor hn (lift s) _ hk
  have hi : p = (y.val.2, t) := S.completion.outerOpenEnd_openEmbedding.injective he
  have htime := congrArg (fun q : UnitS3 × Completion.PositiveTime => q.2.val) hi
  exact (not_lt_of_ge (le_trans ht (le_of_eq htime.symm))) hp

theorem energy_zero (m : ℕ) (p : Completion.Ambient d.disk) (hp : p∉K) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) p=0 :=
  P043GlobalOriginalEnergySupport.energy_zero S hS R1 (backward s) K
    (supportSet_compact x d n S hS hAb anchor hn (lift s))
    (core_zero x d n S hS hAb pos anchor hn w D26 R1 delta mu s) m p hp

theorem energy_outside_end (m : ℕ) (p : Completion.Ambient d.disk)
    (hp : p∉P043GlobalPhysicalEndInverseIntegral.endRegion S true) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) p=0 :=
  energy_zero x d n S hS hAb pos anchor hn w D26 R1 delta mu s m p
    (fun h=>hp (support_end x d n S hS hAb anchor hn w D26 delta mu s h))

theorem energy_low (m : ℕ) (p : UnitS3×Completion.PositiveTime) (hp : p.2.val<2) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s)
      (P043OriginalPhysicalEndEnergy.physicalEndPoint S true p)=0 :=
  energy_zero x d n S hS hAb pos anchor hn w D26 R1 delta mu s m _
    (support_time x d n S hS hAb anchor hn w D26 delta mu s p hp)

#print axioms core_zero
#print axioms energy_outside_end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseOriginalSupport

end
end P043GlobalOriginalInverseEnergyAssemblyPart4

