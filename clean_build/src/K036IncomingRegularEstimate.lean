import K036ExplicitApplication
import K036TargetAllOrders
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import CylinderTargetInverse


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace InnerProductSpace

namespace Knot036.Atlas.Incoming
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013 ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalTargetSpace KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGlobalNormalization
open P037OriginalFlat P037ActualNative P037NativeAtlas P039FlatSignedSource P037SameWitness
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
open P043RotationNativeCoordinates P043OriginalIncomingInverseGeometry
open P043OriginalPhysicalEndEnergy P036OriginalTargetDensity

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (D26 : GG26Data x d S hS hAb anchor)
  (pos : PositiveNormalConvention S) (w : Paired x d n S hn anchor)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (δ : ℝ) (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
attribute [local instance] NativeSobolevCompletion.completedCoreNormedGroup

local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "Jc" => SphereTimeModel
local notation "oldCharts" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "Ac" => P037ProductOriented.incomingCylinderAtlas
local notation "gc" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "conn" => coefficients x d S hS hAb anchor Ac gc
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "cut" => P043RotationPhysicalCutoff.gIncoming x d n S hn anchor w.B
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "O" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor w.B δ (-δ)
local notation "intoRetained" => toRetained x d n hn S hS hAb anchor D26 pos w hR tau
local notation "clamp" => P043GlobalIncomingOriginalEnergy.clampedPoint x d n S
local notation "cylProjection" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "cylInclusion" => P043GlobalPhysicalEndIntegral.inclusion

private theorem inverse_slot {X Slot Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Slot] [NormedSpace ℝ Slot]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : Slot ≃L[ℝ] Z)
    (D : X →L[ℝ] Z) (B : Slot →L[ℝ] Z) (C₀ C₁ : X →L[ℝ] Slot)
    (hD : D = B.comp C₀) (hC : C₀ = C₁) (hB : ∀ u, F u = B u) (t : X) :
    F.symm (D t) = C₁ t := by
  rw [hD, ContinuousLinearMap.comp_apply, hC, ← hB, F.symm_apply_apply]


section Ordered
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
  (s : P043GlobalOrderedChannelEnergy.Core
    (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)) r)
include s
local notation "oldValue" => k036_call (P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor w.B D26 (q := r)) [s]
local notation "EO" => P043OriginalEnergyReadback.energy S hS R
local notation "oldEnergy" => P043GlobalOrderedChannelEnergy.energy (O) r
local notation "cylEnergy" => P043GlobalOrderedChannelEnergy.energy (Q) r

section Regular
variable (i : (IncomingChartIndex × ℝ) × Bool) (z0 : Model 4)
  (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
local notation "κ" => chart (oldCharts i) z0 hp0
local notation "U" => P043GlobalIncomingRegularEnergy.domain i z0 hp0
local notation "P" => physicalPoint x d n S (oldCharts i) z0 hp0
local notation "rawField" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau i z0 hp0 R

set_option maxHeartbeats 2500000 in
private theorem retained_raw (z : E4) (hz : z ∈ U) :
    (rawField) (k036_call ((intoRetained) R) [s]) z = (cut) ((oldCharts i).symm z) • (oldValue).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p : deep := ⟨(κ z).val, (κ z).property.1, hz.2⟩
  have hpv : p.val = (oldCharts i).symm z := chart_read (oldCharts i) z0 hp0 z hz.1
  let dp : (Model 3 × ℝ) →L[ℝ] Model 4 :=
    mfderiv Jc (𝓡 4) (point x d n S) (κ z)
  let dz : E4 →L[ℝ] (Model 3 × ℝ) := mfderiv (𝓡 4) Jc κ z
  let dc : E4 →L[ℝ] (Model 3 × ℝ) := mfderiv (𝓡 4) Jc (oldCharts i).symm z
  have hd : (mfderiv (𝓡 4) (𝓡 4) P z : E4 →L[ℝ] Model 4) = dp.comp dz :=
    mfderiv_comp z (((point_smooth x d n S) (κ z)).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hc : dz = dc := chart_derivative (oldCharts i) z0 hp0 z hz.1
  let D := derivative n x d S hS hn p
  let DP : E4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) P z
  have hPost (u : Model 3 × ℝ) : D u = dp u := derivative_read n x d S hS hn p u
  have hCancel (a : E4) : D.symm (DP a) = dc a := by
    p053_kernel_application (inverse_slot (X := E4) (Slot := Model 3 × ℝ) (Z := Model 4))
      [D, DP, dp, dz, dc, hd, hc, hPost, a]
  apply ContinuousMultilinearMap.ext
  intro v
  let vP : Fin r → Model 4 := fun a => DP (v a)
  have hSlots : (fun a => D.symm (vP a)) = fun a => dc (v a) :=
    funext (fun a => hCancel (v a))
  let post := posting n x d S p
  let F := P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau (oldCharts i) z0 hp0 z
  let QF := P026Ordinary.actualOriginalFrame S.bundle post
  let CI := colourInverse n x d S hS hAb anchor hR tau p
  let T := tangent x d S hS hAb anchor Jc oldCharts oldCover (oldValue)
  let value := T p.val (fun a => D.symm (vP a))
  let phys := physicalTensor S R (k036_call ((intoRetained) R) [s])
  let read := KnotHolonomy.P043OriginalRegularTensor.value S phys P z v
  have hRaw : F ((rawField) (k036_call ((intoRetained) R) [s]) z v) = read := by
    p053_kernel_application (P043GlobalIncomingRegularEnergy.raw_read x d n S hS hAb anchor hR tau
      i z0 hp0 R) [k036_call ((intoRetained) R) [s], z, v]
  have hColour (y : AdjointModel) : F.symm y = CI y := by
    calc
      _ = inverseColour x d n S hS hAb anchor hR tau (κ z) y :=
        congrArg (fun f : AdjointModel →L[ℝ] V0 => f y)
          (P043GlobalIncomingRegularFrame.frame_symm_read x d n S hS hAb anchor hR tau
            (oldCharts i) z0 hp0 z)
      _ = _ := (colourInverse_read n x d S hS hAb anchor hR tau p y).symm
  have hPhysical : phys post vP = (cut) p.val • QF (CI.symm value) := by
    have he := k036_call (toRetained_physical x d n hn S hS hAb anchor D26 pos w hR tau R) [s]
    have hSlots := DFunLike.congr_fun (congrFun he post) vP
    have hVal := P043OriginalIncomingInverseTensor.tensor_read x d n S hS hAb anchor hR tau hn
      w.B pos D26 (oldValue) (k036_call (signed_old x d n hn S hS hAb anchor w.B D26 (q := r)) [s]) p vP
    k036_done hSlots.trans hVal
  have hChart : value = (oldValue).val i z v := by
    calc
      _ = T p.val (fun a => dc (v a)) := congrArg (fun a : Fin r → Model 3 × ℝ => T p.val a) hSlots
      _ = T ((oldCharts i).symm z) (fun a => dc (v a)) :=
        congrArg (fun q : UnitS3 × ℝ => T q (fun a => dc (v a))) hpv
      _ = _ := tangent_chart x d S hS hAb anchor Jc oldCharts oldCover (oldValue)
        i z hz.1.1 v
  calc
    (rawField) (k036_call ((intoRetained) R) [s]) z v = F.symm read :=
      (F.symm_apply_apply _).symm.trans (congrArg F.symm hRaw)
    _ = CI read := hColour _
    _ = CI (QF.symm (phys post vP)) := rfl
    _ = CI (QF.symm ((cut) p.val • QF (CI.symm value))) :=
      congrArg (fun a => CI (QF.symm a)) hPhysical
    _ = (cut) p.val • value := by
      have hQ := (QF.symm.map_smul ((cut) p.val) (QF (CI.symm value))).trans
        (congrArg (fun y : AdjointModel => (cut) p.val • y) (QF.symm_apply_apply (CI.symm value)))
      have hC := (CI.map_smul ((cut) p.val) (CI.symm value)).trans
        (congrArg (fun y : V0 => (cut) p.val • y) (CI.apply_symm_apply value))
      k036_done ((congrArg (fun y : AdjointModel => CI y) hQ).trans hC)
    _ = ((cut) ((oldCharts i).symm z) • (oldValue).val i z) v :=
      congrArg₂ (fun a : ℝ => fun b : V0 => a • b) (congrArg (cut) hpv) hChart

set_option maxHeartbeats 2700000 in
theorem retained_regular_bound (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ m, ∀ j y, y ∈ (Ac).domain j →
      coefficientL1 (Geometry.GG37.nativeMetricFrame Ac gc j y)
        (P043NativeScalarJets.field Ac gc cut k j y) ≤ B)
    (z : E4) (hz : z ∈ U) :
    (EO) m (k036_call ((intoRetained) R) [s]) (P z).val ≤
      (multiplierBudget 4 r m B)^2 * nativeJetEnergy conn gc (oldValue) m i z := by
  have hU := P043GlobalIncomingRegularEnergy.domain_open i z0 hp0
  have hCut : ContDiffOn ℝ ∞ (fun y => (cut) ((oldCharts i).symm y)) U :=
    ((P043RotationPhysicalCutoff.incoming_g_smooth x d n S hn anchor w.B).comp_contMDiffOn
      (oldCharts i).symm.contMDiffOn_toFun).contDiffOn.mono (fun _ h => h.1.1)
  have hCore : ContDiffOn ℝ ∞ ((oldValue).val i) U :=
    (NativeCompactCore.core_smooth (oldValue) i).mono (fun _ hy => hy.1.1)
  let G := P026LC.nativeLC Ac gc i
  let A0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0 := 0
  let e := Geometry.GG37.nativeMetricFrame Ac gc i z
  let a := k036_call ((intoRetained) R) [s]
  have he := (P043OriginalEnergyReadback.energy_spec S hS R m a).2.2.2
    (.inr (P z)) (regularCenter S (P z)) (regularCenter_mem S (P z))
  have hp : (originalNativeAtlas S).projection (.inr (P z)) (regularCenter S (P z)) = (P z).val :=
    congrArg Subtype.val (regularCenter_point S (P z))
  have hEnergy := (congrArg ((EO) m a) hp).symm.trans he
  have hRaw := P043GlobalIncomingRegularEnergy.raw_energy x d n S hS hAb anchor hR tau hn
    i z0 hp0 R a m z hz
  have hCongr := P043GlobalLocalEnergyTools.energy_congrOn G A0
    ((rawField) a) (fun y => (cut) ((oldCharts i).symm y) • (oldValue).val i y) hU
    (fun y hy => retained_raw x d n hn S hS hAb anchor D26 pos w δ hR tau R s i z0 hp0 y hy)
    m e z hz
  have hNative := nativeJetEnergy_eq_jetEnergy conn gc (oldValue) m i z
  have hBound := scalar_mul_jet_energy_bound G A0 hU
    ((P026LC.nativeLC_smooth Ac gc i).mono (fun _ h => h.1.1)) contDiffOn_const
    (fun y => (cut) ((oldCharts i).symm y)) ((oldValue).val i)
    hCut hCore m z hz e B hB (fun k hk => hb k hk i z hz.1.1)
  k036_done le_of_eq_of_le ((hEnergy.trans hRaw.symm).trans hCongr)
    (le_of_le_of_eq hBound (congrArg (fun t : ℝ => (multiplierBudget 4 r m B)^2 * t) hNative.symm))
end Regular
end Ordered
end Knot036.Atlas.Incoming
end
