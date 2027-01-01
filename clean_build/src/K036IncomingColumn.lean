import FastBound
import P043GlobalOriginalEnergySupport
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
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 300000
section P043GlobalOriginalInverseEnergyAssemblyPart1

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
set_option maxHeartbeats 6900000
set_option maxRecDepth 16384
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOriginalColumnEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037ActualNative P039FlatSignedSource
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
open P043RotationNativeCoordinates P043OriginalIncomingInverseGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "Conn" => coefficients x d S hS hAb anchor A g
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "backward" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "lift" => P043OriginalIncomingPhysicalInverse.liftCore x d n S hS hAb anchor hn w D26 delta mu
variable (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore) (i : (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.IncomingChartIndex×ℝ)×Bool) (z0 : Model 4)
  (hp0 : (C i).symm z0∈active)
local notation "κ" => chart (C i) z0 hp0
local notation "U" => P043GlobalIncomingRegularEnergy.domain i z0 hp0
local notation "P" => physicalPoint x d n S (C i) z0 hp0
local notation "rawField" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau i z0 hp0 R1

theorem raw_read (z : E4) (hz : z∈U) :
    rawField (backward s) z = rho ((C i).symm z) • (lift s).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p : deep := ⟨(κ z).val, (κ z).property.1, hz.2⟩
  have hpv : p.val = (C i).symm z := chart_read (C i) z0 hp0 z hz.1
  let dp : (Model 3 × ℝ) →L[ℝ] Model 4 :=
    mfderiv J (𝓡 4) (point x d n S) (κ z)
  let dz : E4 →L[ℝ] (Model 3 × ℝ) := mfderiv (𝓡 4) J κ z
  let dc : E4 →L[ℝ] (Model 3 × ℝ) := mfderiv (𝓡 4) J (C i).symm z
  have hd : (mfderiv (𝓡 4) (𝓡 4) P z : E4 →L[ℝ] Model 4) = dp.comp dz :=
    mfderiv_comp z (((point_smooth x d n S) (κ z)).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hc : dz = dc := chart_derivative (C i) z0 hp0 z hz.1
  have hVector (a : E4) : mfderiv (𝓡 4) (𝓡 4) P z a = dp (dc a) := by
    calc
      _ = dp (dz a) := congrArg (fun f : E4 →L[ℝ] Model 4 => f a) hd
      _ = dp (dc a) := congrArg (fun f : E4 →L[ℝ] (Model 3 × ℝ) => dp (f a)) hc
  let D := derivative n x d S hS hn p
  have hCancel (a : E4) : D.symm (mfderiv (𝓡 4) (𝓡 4) P z a) = dc a := by
    have hf : D (dc a) = dp (dc a) := derivative_read n x d S hS hn p (dc a)
    exact (congrArg D.symm ((hVector a).trans hf.symm)).trans (D.symm_apply_apply (dc a))
  apply ContinuousMultilinearMap.ext
  intro v
  let vP : Fin 1 → Model 4 := fun a => mfderiv (𝓡 4) (𝓡 4) P z (v a)
  have hSlots : (fun a => D.symm (vP a)) = fun a => dc (v a) :=
    funext (fun a => hCancel (v a))
  let post := posting n x d S p
  let F := P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau (C i) z0 hp0 z
  let QF := P026Ordinary.actualOriginalFrame S.bundle post
  let CI := colourInverse n x d S hS hAb anchor hR tau p
  let cyl := tangent x d S hS hAb anchor J C cv (lift s)
  let t := cyl p.val (fun a => D.symm (vP a))
  let valueAt := KnotHolonomy.P043OriginalRegularTensor.value S
    (physicalTensor S R1 (backward s)) P z v
  have hRaw : F (rawField (backward s) z v) = valueAt := by
    k036_done (P043GlobalIncomingRegularEnergy.raw_read x d n S hS hAb anchor hR tau
      i z0 hp0 R1 (backward s) z v)
  have hColour (y : AdjointModel) : F.symm y = CI y := by
    calc
      _ = inverseColour x d n S hS hAb anchor hR tau (κ z) y :=
        congrArg (fun f : AdjointModel →L[ℝ] V0 => f y)
          (P043GlobalIncomingRegularFrame.frame_symm_read x d n S hS hAb anchor hR tau
            (C i) z0 hp0 z)
      _ = _ := (colourInverse_read n x d S hS hAb anchor hR tau p y).symm
  have hPhysical : physicalTensor S R1 (backward s) post vP = rho p.val • QF (CI.symm t) := by
    k036_bind (@P043OriginalIncomingPhysicalInverse.sourceLinear_deep.{u}) from_slots
      [x, d, n, (inferInstance : NeZero n), S, hS, hAb, pos, anchor, hR, tau, hn, w, D26, R1,
        delta, mu, s, p, vP]
  have hChart : t = (lift s).val i z v := by
    calc
      _ = cyl p.val (fun a => dc (v a)) := congrArg (fun a : Fin 1 → Model 3 × ℝ => cyl p.val a) hSlots
      _ = cyl ((C i).symm z) (fun a => dc (v a)) :=
        congrArg (fun q : UnitS3 × ℝ => cyl q (fun a => dc (v a))) hpv
      _ = _ := tangent_chart x d S hS hAb anchor J C cv (lift s) i z hz.1.1 v
  calc
    rawField (backward s) z v = F.symm valueAt :=
      (F.symm_apply_apply _).symm.trans (congrArg F.symm hRaw)
    _ = CI valueAt := hColour _
    _ = CI (QF.symm (physicalTensor S R1 (backward s) post vP)) := rfl
    _ = CI (QF.symm (rho p.val • QF (CI.symm t))) :=
      congrArg (fun a => CI (QF.symm a)) hPhysical
    _ = rho p.val • t := by
      have hQ := (QF.symm.map_smul (rho p.val) (QF (CI.symm t))).trans
        (congrArg (fun u : AdjointModel => rho p.val • u) (QF.symm_apply_apply (CI.symm t)))
      have hC := (CI.map_smul (rho p.val) (CI.symm t)).trans
        (congrArg (fun u : V0 => rho p.val • u) (CI.apply_symm_apply t))
      k036_done ((congrArg (fun u : AdjointModel => CI u) hQ).trans hC)
    _ = (rho ((C i).symm z) • (lift s).val i z) v :=
      congrArg₂ (fun a : ℝ => fun b : V0 => a • b) (congrArg rho hpv) hChart


theorem regular_bound (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀k≤m,∀j y,y∈(A).domain j→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g j y)
        (P043NativeScalarJets.field A g rho k j y)≤B)
    (z : E4) (hz : z∈U) :
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) (P z).val≤
      (multiplierBudget 4 1 m B)^2*nativeJetEnergy Conn g (lift s) m i z := by
  have hU := P043GlobalIncomingRegularEnergy.domain_open i z0 hp0
  have hrho : ContDiffOn ℝ ∞ (fun y=>rho ((C i).symm y)) U :=
    ((P043RotationPhysicalCutoff.incoming_g_smooth x d n S hn anchor w.B).comp_contMDiffOn
      (C i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h=>h.1.1)
  have hcore : ContDiffOn ℝ ∞ ((lift s).val i) U :=
    (NativeCompactCore.core_smooth (lift s) i).mono (fun y hy=>hy.1.1)
  let φ := fun y => rho ((C i).symm y)
  let f := (lift s).val i
  let G := P026LC.nativeLC A g i
  let A0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0 := 0
  let e := Geometry.GG37.nativeMetricFrame A g i z
  have he := (P043OriginalEnergyReadback.energy_spec S hS R1 m (backward s)).2.2.2
    (.inr (P z)) (regularCenter S (P z)) (regularCenter_mem S (P z))
  have hp : (originalNativeAtlas S).projection (.inr (P z)) (regularCenter S (P z)) = (P z).val :=
    congrArg Subtype.val (regularCenter_point S (P z))
  have hEnergy := (congrArg (P043OriginalEnergyReadback.energy S hS R1 m (backward s)) hp).symm.trans he
  have hRaw := P043GlobalIncomingRegularEnergy.raw_energy x d n S hS hAb anchor hR tau hn
    i z0 hp0 R1 (backward s) m z hz
  have hCongr := P043GlobalLocalEnergyTools.energy_congrOn G A0
    (rawField (backward s)) (fun y => φ y • f y) hU
    (fun y hy => raw_read x d n S hS hAb pos anchor hR tau hn w D26 delta mu R1 s i z0 hp0 y hy)
    m e z hz
  have hNative := nativeJetEnergy_eq_jetEnergy Conn g (lift s) m i z
  have hBound := scalar_mul_jet_energy_bound G A0 hU
    ((P026LC.nativeLC_smooth A g i).mono (fun _ h => h.1.1)) contDiffOn_const
    φ f hrho hcore m z hz e B hB (fun k hk => hb k hk i z hz.1.1)
  calc
    P043OriginalEnergyReadback.energy S hS R1 m (backward s) (P z).val = _ := hEnergy
    _ = _ := hRaw.symm
    _ = _ := hCongr
    _ ≤ _ := hBound
    _ = (multiplierBudget 4 1 m B)^2 * nativeJetEnergy Conn g (lift s) m i z :=
      congrArg (fun a : ℝ => (multiplierBudget 4 1 m B)^2 * a) hNative.symm


#print axioms raw_read
#print axioms regular_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOriginalColumnEnergy

end
end P043GlobalOriginalInverseEnergyAssemblyPart1

