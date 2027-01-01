import K036ExplicitApplication
import K036GapAlgebra

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 11000
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037SameWitness P036OriginalTargetDensity
open P043NativeChannelCores P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

open private zero_comp_slots eventually_below below_cutoff from K036GapAlgebra
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (pos : PositiveNormalConvention S)
  (w : Paired x d n S hn anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (δ : ℝ)


namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oldOriginal" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "Zq" => P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (Q)
local notation "Hs" => P043OriginalOutgoingPhysicalForward.sourceLinear
  x d n S hS hAb pos anchor hn w D26 R1 δ (-δ)
local notation "Ht" => P043OriginalOutgoingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hn w D26 Ra R2 R0 δ (-δ)


private theorem retained_old_low {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (c : OriginalCore S r R)
    (i : ((OutgoingChartIndex x d n hn × ℝ) × Bool)) (z : NativeE 4)
    (hz : z ∈ (oldC i).target) (ht : ((oldC i).symm z).2 < 2) :
    ((oldOriginal) R c).val i z = 0 := by
  let q : OutgoingCylinder x d n := (oldC i).symm z
  have hKnown : q ∈ P043OriginalOutgoingCylinderLocal.known x d n := Or.inl ht
  have hClock : q.2 ≤ 2+w.B.gamma/3 := below_cutoff q.2 w.B.gamma ht w.B.gamma_pos
  have hRead := k036_call (P043OriginalOutgoingCylinderCore.core_read x d n S hS hAb pos anchor hn w R)
    [c, i, z, hz, hKnown]
  have hZero := k036_call (P043OriginalOutgoingCylinderTensor.tensor_low x d n S hS hAb anchor R c hn w.B)
    [q, hClock]
  refine hRead.trans ?_
  exact zero_comp_slots (X := NativeE 4) (Y := BoundaryCoord × ℝ) _ _ hZero

private theorem retained_chart_low (r : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (c : OriginalCore S r R) (s : (QZ) r) (hOld : (oldZ) s = (oldOriginal) R c)
    (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4)
    (hz : z ∈ (newC i).target) (ht : (((Q).atlas.projection i z) : UnitS3 × ℝ).2 < 2) :
    s.val i z = 0 := by
  have hClock : ((oldC i.1).symm z).2 < 2 := by
    k036_done ht
  have hRead := k036_call (old_read x d n hn S hS hAb anchor w.B D26 r)
    [s, i, z, hz]
  have hValue := congrArg (fun b : (Zq) r => b.val i.1 z) hOld
  have hZero := k036_call (retained_old_low x d n hn S hS hAb anchor pos w R)
    [c, i.1, z, hz.1, hClock]
  k036_done hRead.symm.trans (hValue.trans hZero)


universe v₁ v₂

private theorem gap_of_chart_reads
    (D : OriginalNativeAnalyticChannel.{v₁,v₂})
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (clock : D.Base → ℝ) (hc : Continuous clock)
    (s : D.SourceCore) (t : D.TargetCore)
    (hs : ∀ i z, z ∈ D.atlas.domain i → clock (D.atlas.projection i z) < 2 →
      s.val i z = 0)
    (h₀ : ∀ i z, z ∈ D.atlas.domain i → clock (D.atlas.projection i z) < 2 →
      t.1.val i z = 0)
    (h₂ : ∀ i z, z ∈ D.atlas.domain i → clock (D.atlas.projection i z) < 2 →
      (P043NativeEnergyIntegration.targetTwo D t.2).val i z = 0) :
    ∀ p : D.Base, clock p ≤ 1 →
      targetEnergy D 0 (nativeCore D BL s - t) p = 0 := by
  intro p hp
  obtain ⟨i,z,hz,hpRead⟩ := D.atlas.covers p
  have hTime : clock (D.atlas.projection i z) < 2 :=
    (congrArg clock hpRead).trans_lt (hp.trans_lt (by norm_num : (1 : ℝ) < 2))
  have hsChart : s.val i =ᶠ[𝓝 z] fun _ => 0 := by
    have hd := (D.atlas.domain_open i).mem_nhds hz
    have hProj := (D.atlas.projection_continuous i).continuousAt hd
    have hClock : ContinuousAt (fun y => clock (D.atlas.projection i y)) z :=
      hc.continuousAt.comp hProj
    have hLow : ∀ᶠ y in 𝓝 z, clock (D.atlas.projection i y) < 2 :=
      hClock.tendsto.eventually (Iio_mem_nhds hTime)
    filter_upwards [hd,hLow] with y hy hyt
    exact hs i y hy hyt
  have hScalar := h₀ i z hz hTime
  have hTwo := h₂ i z hz hTime
  have htChart : Knot036.Cutoff.observe D i z t = 0 := by
    apply Prod.ext
    · have h := DFunLike.congr_fun hScalar Fin.elim0
      k036_done h.trans (ContinuousMultilinearMap.zero_apply _)
    · change t.2.val.val i z = 0
      apply ContinuousAlternatingMap.ext
      intro v
      have h := DFunLike.congr_fun hTwo v
      k036_done h.trans (ContinuousMultilinearMap.zero_apply _)
  have hVan := Knot036.Cutoff.native_vanish D BL i z s t hz hsChart htChart
  exact (congrArg (targetEnergy D 0 (nativeCore D BL s - t)) hpRead).symm.trans hVan


theorem retained_gap_outside
    (BL : NativeAdjointLaws (Q).atlas (Q).atlasLaws (Q).colour (Q).adjoint)
    (a : OriginalCore S 1 R1) (t : Analytic.A07.targetCore S hS R0 Ra) :
    ∀ p : UnitS3 × ℝ, p.2 ≤ 1 →
      targetEnergy (Q) 0 (nativeCore (Q) BL (runLinear (Hs) a) - runLinear (Ht) t) p = 0 := by
  let s := k036_call (runLinear (Hs)) [a]
  let t' := k036_call (runLinear (Ht)) [t]
  have hSourceOld := k036_call (P043GlobalOutgoingOriginalBound.oldCore_read x d n S hS hAb pos anchor hn w D26 δ (-δ) R1)
    [a]
  have hTargetOld := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ)
    [t]
  have hs := k036_call (retained_chart_low x d n hn S hS hAb anchor D26 pos w δ 1 R1)
      [a, s, hSourceOld]
  have h₀ := k036_call (retained_chart_low x d n hn S hS hAb anchor D26 pos w δ 0 R0)
      [t.1, t'.1, hTargetOld.1]
  have h₂ := k036_call (retained_chart_low x d n hn S hS hAb anchor D26 pos w δ 2 R2)
      [NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val, (TZ) t'.2,
       hTargetOld.2]
  k036_done k036_call (gap_of_chart_reads (Q))
    [BL, (fun q : UnitS3 × ℝ => q.2),
     (continuous_snd : Continuous (fun q : UnitS3 × ℝ => q.2)),
     s, t', hs, h₀, h₂]

#print axioms retained_gap_outside

end Outgoing


end Knot036.Atlas
end
