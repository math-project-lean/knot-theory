import P043GlobalIncomingOriginalColumnEnergyPrefixAssembly
import P043GlobalOriginalCylinderOutgoingTargetReadbacks
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043GlobalIncomingCylinderReadbackPrefix

set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalOutgoingOriginalColumnEnergy. -/
section P043GlobalOriginalForwardEnergyAssemblyPart4

/-! The actual original-to-outgoing-cylinder g column: local finite
energy on the entire regular end, and exact vanishing in the lower open
region. The output is the constructed original full cylinder core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalColumnEnergy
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
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "c" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w R s

p043_incoming_column_observe "cp620_forward_001_active_known"
theorem active_known (p : active x d n) : p.val∈P043OriginalOutgoingCylinderLocal.known x d n :=
  Or.inr p.property.1

variable (i : (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingChartIndex x d n hn×ℝ)×Bool) (z0 : Model 4) (hp0 :
    ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
      (Geometry.GG41Original.OutgoingBoundary x d n)×ℝ)∈active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn i z0 hp0 R s
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0

p043_incoming_column_observe "cp620_forward_002_regular_read"
theorem regular_read (z : E4) (hz : z∈U) : (c).val i z=rho ((C i).symm z) • raw z := by
  have hp : (C i).symm z∈P043OriginalOutgoingCylinderLocal.known x d n :=
    chart_read x d n (C i) z0 hp0 z hz.1 ▸ active_known x d n ((κ) z)
  have hCore := P043OriginalOutgoingCylinderCore.core_read
    x d n S hS hAb pos anchor hn w R s i z hz.1.1 hp
  have hValue := P043OriginalOutgoingCylinderRegular.value_read
    x d n S hS hAb anchor hn w.B (C i) z0 hp0 R s z hz.1
  have hResult := hCore.trans hValue.symm
  exact hResult

p043_incoming_column_observe "cp620_forward_003_regular_bound"
theorem regular_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (z : E4) (hz : z∈U) :
    nativeJetEnergy Conn g c m i z≤(multiplierBudget 4 r m B)^2*
      P043OriginalEnergyReadback.energy S hS R m s (P z).val := by
  have hU := P043GlobalOutgoingRegularEnergy.domain_open x d n hn i z0 hp0
  have hrho : ContDiffOn ℝ ∞ (fun y=>rho ((C i).symm y)) U :=
    ((P043RotationPhysicalCutoff.outgoing_g_smooth x d n S hn anchor w.B hS).comp_contMDiffOn
      (C i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=>h.1.1)
  have hraw := P043GlobalOutgoingRegularEnergy.raw_smooth
    x d n S hS hAb pos anchor hn i z0 hp0 R s
  have hNativeEnergy := nativeJetEnergy_eq_jetEnergy Conn g c m i z
  have hCutoffEnergy := P043GlobalLocalEnergyTools.energy_congrOn
    (P026LC.nativeLC A g i) (0 : E4→E4→L[ℝ]V0→L[ℝ]V0) ((c).val i)
    (fun y=>rho ((C i).symm y) • raw y) hU
    (fun y hy=>regular_read x d n S hS hAb pos anchor hn w R s i z0 hp0 y hy)
    m (Geometry.GG37.nativeMetricFrame A g i z) z hz
  have hInput := hNativeEnergy.trans hCutoffEnergy
  have he := scalar_mul_jet_energy_bound (P026LC.nativeLC A g i)
    (0 : E4→E4→L[ℝ]V0→L[ℝ]V0) hU
    ((P026LC.nativeLC_smooth A g i).mono (fun _ h=>h.1.1)) contDiffOn_const
    (fun y=>rho ((C i).symm y)) raw hrho hraw m z hz
    (Geometry.GG37.nativeMetricFrame A g i z) B hB (fun k hk=>hb k hk i z hz.1.1)
  have hRawEnergy := P043GlobalOutgoingRegularEnergy.raw_energy x d n S hS hAb pos anchor hn w.B
    i z0 hp0 R s m z hz
  have heq := (P043OriginalEnergyReadback.energy_spec S hS R m s).2.2.2
    (.inr (P z)) (regularCenter S (P z)) (regularCenter_mem S (P z))
  have hproj : (originalNativeAtlas S).projection (.inr (P z))
      (regularCenter S (P z))=(P z).val := congrArg Subtype.val (regularCenter_point S (P z))
  have hPointEnergy := congrArg (P043OriginalEnergyReadback.energy S hS R m s) hproj
  have hOutput := hRawEnergy.trans (heq.symm.trans hPointEnergy)
  have hBound := he.trans_eq
    (congrArg (fun t : ℝ=>(multiplierBudget 4 r m B)^2*t) hOutput)
  have hResult := hInput.le.trans hBound
  exact hResult

p043_incoming_column_observe "cp620_forward_004_low_energy"
theorem low_energy (m : ℕ) (j : (A).Chart) (z : E4) (hz : z∈(A).domain j)
    (ht : ((C j).symm z).2<2) : nativeJetEnergy Conn g c m j z=0 := by
  let W := (C j).target∩(C j).symm⁻¹' {p : KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.OutgoingCylinder x d n | p.2<2}
  have hW : IsOpen W := (C j).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (C j).open_target (isOpen_lt continuous_snd continuous_const)
  have hval : ∀y∈W,(c).val j y=0 := by
    intro y hy
    rw [P043OriginalOutgoingCylinderCore.core_read x d n S hS hAb pos anchor hn w R s j y hy.1
      (Or.inl hy.2)]
    have ht' : ((C j).symm y).2≤2+w.B.gamma/3 := by
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      have hy2 : ((C j).symm y).2 < 2 := hy.2
      exact le_trans hy2.le
        (le_add_of_nonneg_right (div_nonneg hg.le (by norm_num)))
    rw [tensor_low x d n S hS hAb anchor R s hn w.B _ ht']
    ext v
    rfl
  rw [nativeJetEnergy_eq_jetEnergy]
  exact P043GlobalLocalEnergyTools.energy_zero_on_open _ _ ((c).val j) hW hval m _ z ⟨hz,ht⟩

#print axioms regular_bound
#print axioms low_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingOriginalColumnEnergy

end
end P043GlobalOriginalForwardEnergyAssemblyPart4

