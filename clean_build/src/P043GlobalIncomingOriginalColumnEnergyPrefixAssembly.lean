import P043GlobalRegularEnergyAssembly
import P043GlobalLocalEnergyTools
import P043NativeScalarJets

set_option maxErrors 1

namespace P043IncomingColumnDiagnosticObserver
open Lean Elab Command
syntax (name := p043IncomingColumnObserve) "p043_incoming_column_observe " str command : command
@[command_elab p043IncomingColumnObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    pure ()
end P043IncomingColumnDiagnosticObserver

/-! Preserved helper: P043GlobalIncomingOriginalColumnEnergy. -/
section P043GlobalOriginalForwardEnergyAssemblyPart1

/-! The actual original-to-incoming-cylinder g column: local finite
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalColumnEnergy
open P039FlatSignedSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Product
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)
local notation "c" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R s

p043_incoming_column_observe "active_known"
theorem active_known (p : active) : p.val∈P043OriginalIncomingCylinderLocal.known x d n := by
  apply Or.inr
  intro hp
  exact p.property.1 ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff n p.val.1).mp hp)

variable (i : (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.IncomingChartIndex×ℝ)×Bool) (z0 : Model 4) (hp0 : (C i).symm z0∈active)
local notation "κ" => chart (C i) z0 hp0
local notation "U" => P043GlobalIncomingRegularEnergy.domain i z0 hp0
local notation "raw" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau i z0 hp0 R s
local notation "P" => physicalPoint x d n S (C i) z0 hp0

p043_incoming_column_observe "regular_read"
theorem regular_read (z : E4) (hz : z∈U) : (c).val i z=rho ((C i).symm z) • raw z := by
  have hp : (C i).symm z∈P043OriginalIncomingCylinderLocal.known x d n :=
    chart_read (C i) z0 hp0 z hz.1 ▸ active_known x d n ((κ) z)
  exact (P043OriginalIncomingCylinderCore.core_read x d n S hS hAb anchor hR tau hn w R s i z hz.1.1 hp).trans
    (P043OriginalIncomingCylinderRegular.value_read x d n S hS hAb anchor hR tau hn w.B
      (C i) z0 hp0 R s z hz.1).symm

section

p043_incoming_column_observe "regular_bound"
theorem regular_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (z : E4) (hz : z∈U) :
    nativeJetEnergy Conn g c m i z≤(multiplierBudget 4 r m B)^2*
      P043OriginalEnergyReadback.energy S hS R m s (P z).val := by
  have hU := P043GlobalIncomingRegularEnergy.domain_open i z0 hp0
  have hrho : ContDiffOn ℝ ∞ (fun y=>rho ((C i).symm y)) U :=
    ((P043RotationPhysicalCutoff.incoming_g_smooth x d n S hn anchor w.B).comp_contMDiffOn
      (C i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=>h.1.1)
  have hraw := P043GlobalIncomingRegularEnergy.raw_smooth
    x d n S hS hAb anchor hR tau i z0 hp0 R s
  have hNativeEnergy := nativeJetEnergy_eq_jetEnergy Conn g c m i z
  have hCutoffEnergy := P043GlobalLocalEnergyTools.energy_congrOn
    (P026LC.nativeLC A g i) (0 : E4→E4→L[ℝ]V0→L[ℝ]V0) ((c).val i)
    (fun y=>rho ((C i).symm y) • raw y) hU
    (fun y hy=>regular_read x d n S hS hAb anchor hR tau hn w R s i z0 hp0 y hy)
    m (Geometry.GG37.nativeMetricFrame A g i z) z hz
  have hInput := hNativeEnergy.trans hCutoffEnergy
  have he := scalar_mul_jet_energy_bound (P026LC.nativeLC A g i)
    (0 : E4→E4→L[ℝ]V0→L[ℝ]V0) hU
    ((P026LC.nativeLC_smooth A g i).mono (fun _ h=>h.1.1)) contDiffOn_const
    (fun y=>rho ((C i).symm y)) raw hrho hraw m z hz
    (Geometry.GG37.nativeMetricFrame A g i z) B hB (fun k hk=>hb k hk i z hz.1.1)
  have hRawEnergy := P043GlobalIncomingRegularEnergy.raw_energy x d n S hS hAb anchor hR tau hn
    i z0 hp0 R s m z hz
  have heq := (P043OriginalEnergyReadback.energy_spec S hS R m s).2.2.2
    (.inr (P z)) (regularCenter S (P z)) (regularCenter_mem S (P z))
  have hproj : (originalNativeAtlas S).projection (.inr (P z))
      (regularCenter S (P z))=(P z).val := congrArg Subtype.val (regularCenter_point S (P z))
  have hPointEnergy := congrArg (P043OriginalEnergyReadback.energy S hS R m s) hproj
  have hOutput := hRawEnergy.trans (heq.symm.trans hPointEnergy)
  exact hInput.le.trans (he.trans_eq
    (congrArg (fun t : ℝ=>(multiplierBudget 4 r m B)^2*t) hOutput))

end

p043_incoming_column_observe "low_energy"
theorem low_energy (m : ℕ) (j : (A).Chart) (z : E4) (hz : z∈(A).domain j)
    (ht : ((C j).symm z).2<2) : nativeJetEnergy Conn g c m j z=0 := by
  let W := (C j).target∩(C j).symm⁻¹' {p : KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.IncomingCylinder | p.2<2}
  have hW : IsOpen W := (C j).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (C j).open_target (isOpen_lt continuous_snd continuous_const)
  have hval : ∀y∈W,(c).val j y=0 := by
    intro y hy
    rw [P043OriginalIncomingCylinderCore.core_read x d n S hS hAb anchor hR tau hn w R s j y hy.1
      (Or.inl hy.2)]
    have ht' : ((C j).symm y).2≤2+w.B.gamma/3 := by
      have hty : ((C j).symm y).2 < 2 := hy.2
      exact hty.le.trans (le_add_of_nonneg_right
        (div_nonneg w.B.gamma_pos.le (by norm_num)))
    rw [tensor_low x d n S hS hAb anchor hR tau R s hn w.B _ ht']
    ext v
    rfl
  rw [nativeJetEnergy_eq_jetEnergy]
  exact P043GlobalLocalEnergyTools.energy_zero_on_open _ _ ((c).val j) hW hval m _ z ⟨hz,ht⟩

#print axioms regular_bound
#print axioms low_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingOriginalColumnEnergy

end
end P043GlobalOriginalForwardEnergyAssemblyPart1
