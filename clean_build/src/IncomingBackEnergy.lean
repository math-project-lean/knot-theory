import K036IncomingRegularEstimate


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

private theorem scaled_readback {a b j k : ℝ} (c : ℝ)
    (ha : a = b) (hb : a ≤ c ^ 2 * j) (hj : j = k) : b ≤ c ^ 2 * k :=
  le_of_eq_of_le ha.symm (le_of_le_of_eq hb (congrArg (fun t : ℝ => c ^ 2 * t) hj))

private theorem time_above_one {t : ℝ} (h : ¬ t < 2) : 1 < t :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_not_gt h)

private theorem one_positive : (0 : ℝ) < 1 := zero_lt_one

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


local notation "Kc" => P043OriginalIncomingInverseSupport.supportSet x d n S hS hAb anchor (oldValue)

private theorem retained_energy_zero (m : ℕ) (p : Completion.Ambient d.disk) (hp : p ∉ Kc) :
    (EO) m (k036_call ((intoRetained) R) [s]) p = 0 := by
  let old := oldValue
  let T := P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B old
  let H := P043OriginalIncomingInverseCoverage.localData x d n S hS hAb pos anchor hR tau hn w D26
    old (k036_call (signed_old x d n hn S hS hAb anchor w.B D26 (q := r)) [s])
  have hK := P043OriginalIncomingInverseSupport.supportSet_compact x d n S hS hAb anchor old
  have hTensor := P043OriginalIncomingInverseSupport.tensor_zero x d n S hS hAb anchor hR tau hn w.B old
  have hZero (j : OriginalNativeChart S) (z : Model 4) (hz : z ∈ (originalNativeAtlas S).domain j)
      (hj : originalNativeProjection S j z ∉ Kc) :
      (k036_call ((intoRetained) R) [s]).val j z = 0 := by
    k036_done P043RotationOriginalLocalCore.family_support S T H Kc hK hTensor j z hz hj
  p053_kernel_application (P043GlobalOriginalEnergySupport.energy_zero S hS R)
    [k036_call ((intoRetained) R) [s], Kc, hK, hZero, m, p, hp]

private theorem retained_energy_outside (m : ℕ) (p : Completion.Ambient d.disk)
    (hp : p ∉ P043GlobalPhysicalEndInverseIntegral.endRegion S false) :
    (EO) m (k036_call ((intoRetained) R) [s]) p = 0 := by
  apply retained_energy_zero x d n hn S hS hAb anchor D26 pos w δ hR tau R s m p
  intro hk
  have hs := k036_call (P043OriginalIncomingInverseSupport.supportSet_inside x d n S hS hAb anchor (oldValue))
    [p, hk]
  let y := hs.choose
  let t := hs.choose_spec.choose
  have ht := hs.choose_spec.choose_spec.1
  have he := hs.choose_spec.choose_spec.2
  apply hp
  change p ∈ physicalEndPoint S false '' {q : UnitS3 × Completion.PositiveTime | 1 < q.2.val}
  exact ⟨(incomingNativeSphereMap n y,t), show 1 < t.val from lt_of_lt_of_le (by norm_num) ht, he.symm⟩

private theorem retained_energy_low (m : ℕ) (p : UnitS3 × Completion.PositiveTime) (hp : p.2.val < 2) :
    (EO) m (k036_call ((intoRetained) R) [s]) (physicalEndPoint S false p) = 0 := by
  apply retained_energy_zero x d n hn S hS hAb anchor D26 pos w δ hR tau R s
  intro hk
  have hs := k036_call (P043OriginalIncomingInverseSupport.supportSet_inside x d n S hS hAb anchor (oldValue))
    [physicalEndPoint S false p, hk]
  let y := hs.choose
  let t := hs.choose_spec.choose
  have ht := hs.choose_spec.choose_spec.1
  have he := hs.choose_spec.choose_spec.2
  change openEndMap (d := d.disk) false p = openEndMap (d := d.disk) false
    (incomingNativeSphereMap n y,t) at he
  have he' := S.completion.innerOpenEnd_openEmbedding.injective he
  have hTime := congrArg (fun q : UnitS3 × Completion.PositiveTime => q.2.val) he'
  exact (not_lt_of_ge ht) (lt_of_eq_of_lt hTime.symm hp)

set_option maxHeartbeats 2500000 in
private theorem retained_point_bound (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ m, ∀ j y, y ∈ (Ac).domain j →
      coefficientL1 (Geometry.GG37.nativeMetricFrame Ac gc j y)
        (P043NativeScalarJets.field Ac gc cut k j y) ≤ B)
    (p : IncomingCylinder) :
    (EO) m (k036_call ((intoRetained) R) [s]) ((clamp) p) ≤
      (multiplierBudget 4 r m B)^2 * (oldEnergy) m (oldValue) p := by
  have hLeft := (P043OriginalEnergyReadback.energy_spec S hS R m (k036_call ((intoRetained) R) [s])).1.comp
    (P043GlobalIncomingOriginalEnergy.clampedPoint_continuous x d n S)
  have hConst : Continuous (fun _ : IncomingCylinder => (multiplierBudget 4 r m B)^2) := continuous_const
  have hRight := hConst.mul
    (P043GlobalOrderedChannelEnergy.energy_continuous O r m (oldValue))
  apply ContinuousWithinAt.closure_le
    (P043OriginalIncomingCylinderLocal.known_dense x d n S hS anchor hn w p)
    hLeft.continuousAt.continuousWithinAt hRight.continuousAt.continuousWithinAt
  intro q hq
  by_cases hlo : q.2 < 2
  · have hlow : max 1 q.2 < 2 := max_lt (by norm_num) hlo
    have hzero := retained_energy_low x d n hn S hS hAb anchor D26 pos w δ hR tau R s m
      (incomingNativeSphereMap n q.1, ⟨max 1 q.2,
        lt_of_lt_of_le one_positive (le_max_left 1 q.2)⟩) hlow
    have hnonneg := mul_nonneg (sq_nonneg (multiplierBudget 4 r m B))
      (P043GlobalOrderedChannelEnergy.energy_nonneg O r m (oldValue) q)
    k036_done le_of_eq_of_le hzero hnonneg
  have hreg : incomingNativeSphereMap n q.1 ∉ range KnotHolonomy.Unknotting.KnotType.unknotRepresentative :=
    hq.resolve_left hlo
  have hqa : q ∈ P043OriginalIncomingCylinderTensor.active := ⟨
    fun h => hreg ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff
      n q.1).mpr h), lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_of_not_gt hlo)⟩
  have hCover := (Ac).covers q
  let i := hCover.choose
  let z := hCover.choose_spec.choose
  have hz := hCover.choose_spec.choose_spec.1
  have hqz : (oldCharts i).symm z = q := by
    k036_done hCover.choose_spec.choose_spec.2
  have h0 : (oldCharts i).symm z ∈ P043OriginalIncomingCylinderTensor.active :=
    Eq.mpr (congrArg (fun u : IncomingCylinder => u ∈ P043OriginalIncomingCylinderTensor.active) hqz) hqa
  have hz0 := chart_mem (oldCharts i) z hz h0
  have hChart := (chart_read (oldCharts i) z h0 z hz0).trans hqz
  have hTime := congrArg (fun u : IncomingCylinder => u.2) hChart
  have ht : 1 < q.2 := time_above_one hlo
  have hzU : z ∈ P043GlobalIncomingRegularEnergy.domain i z h0 :=
    ⟨hz0, lt_of_lt_of_eq ht hTime.symm⟩
  have hBound := retained_regular_bound x d n hn S hS hAb anchor D26 pos w δ hR tau R s i z h0 m B hB hb z hzU
  have hP : (physicalPoint x d n S (oldCharts i) z h0 z).val = (clamp) q := by
    have hSphere := congrArg (fun u : IncomingCylinder => incomingNativeSphereMap n u.1) hChart
    let t : Completion.PositiveTime :=
      ⟨max 1 q.2, lt_of_lt_of_le one_positive (le_max_left 1 q.2)⟩
    let a := (chart (oldCharts i) z h0 z)
    have hParam : (parameter a).2 = t := Subtype.ext (hTime.trans (max_eq_right ht.le).symm)
    have he : (incomingNativeSphereMap n a.val.1, (parameter a).2) =
        (incomingNativeSphereMap n q.1, t) := Prod.ext hSphere hParam
    exact congrArg (physicalEndPoint S false) he
  have he := congrArg ((EO) m (k036_call ((intoRetained) R) [s])) hP
  have hRead := P043GlobalOrderedChannelEnergy.energy_read O r m (oldValue) i z hz
  have hOld := congrArg ((oldEnergy) m (oldValue)) hqz
  k036_done scaled_readback (multiplierBudget 4 r m B) he hBound (hRead.symm.trans hOld)

private theorem retained_tail_bound (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ m, ∀ j y, y ∈ (Ac).domain j →
      coefficientL1 (Geometry.GG37.nativeMetricFrame Ac gc j y)
        (P043NativeScalarJets.field Ac gc cut k j y) ≤ B)
    (p : UnitS3 × Completion.PositiveTime) :
    (EO) m (k036_call ((intoRetained) R) [s]) (physicalEndPoint S false p) ≤
      (multiplierBudget 4 r m B)^2 * (cylEnergy) m s (cylInclusion p) := by
  by_cases hp : p.2.val < 2
  · have hzero := retained_energy_low x d n hn S hS hAb anchor D26 pos w δ hR tau R s m p hp
    have hnonneg := mul_nonneg (sq_nonneg (multiplierBudget 4 r m B))
      (P043GlobalOrderedChannelEnergy.energy_nonneg Q r m s (cylInclusion p))
    k036_done le_of_eq_of_le hzero hnonneg
  have hs := incomingNativeSphereMap_surjective n (NeZero.pos n) p.1
  let y := hs.choose
  have hy := hs.choose_spec
  let q : IncomingCylinder := (y,p.2.val)
  have hq : (cylProjection) q = cylInclusion p := Prod.ext hy rfl
  have hBound := retained_point_bound x d n hn S hS hAb anchor D26 pos w δ hR tau R s m B hB hb q
  have hP : (clamp) q = physicalEndPoint S false p := by
    have ht : 1 ≤ p.2.val := (time_above_one hp).le
    let t : Completion.PositiveTime :=
      ⟨max 1 p.2.val, lt_of_lt_of_le one_positive (le_max_left 1 p.2.val)⟩
    have he : (incomingNativeSphereMap n y, t) = p := Prod.ext hy (Subtype.ext (max_eq_right ht))
    exact congrArg (physicalEndPoint S false) he
  have hRead := k036_call (P043GlobalCylinderOrderedEnergy.Incoming.energy_read x d n hn S hS hAb anchor
    w.B D26 δ (-δ) m (r := r)) [s, q]
  have hPush := congrArg ((cylEnergy) m s) hq
  have he := congrArg ((EO) m (k036_call ((intoRetained) R) [s])) hP
  k036_done scaled_readback (multiplierBudget 4 r m B) he hBound (hRead.symm.trans hPush)

omit s

private theorem ordered_retained_integral_bound (m : ℕ) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ s : P043GlobalOrderedChannelEnergy.Core (Q) r,
      (∫ p, (EO) m (k036_call ((intoRetained) R) [s]) p ∂originalFullMeasure S) ≤
        c₀ ^ 2 * (∫ p, (cylEnergy) m s p ∂((Q).measure)) := by
  have hs := P043CylinderCutoffCovariantBounds.Incoming.bounds x d n hn S hS anchor w.B m
  let B := hs.choose
  have hB := hs.choose_spec.1
  have hb := hs.choose_spec.2
  refine ⟨multiplierBudget 4 r m B, multiplierBudget_nonneg 4 r m hB, fun s => ?_⟩
  let e := (cylEnergy) m s
  let E := (EO) m (k036_call ((intoRetained) R) [s])
  have hec := P043GlobalOrderedChannelEnergy.energy_continuous Q r m s
  have hei := P043GlobalOrderedChannelEnergy.energy_integrable Q r m s
  have he0 := P043GlobalOrderedChannelEnergy.energy_nonneg Q r m s
  have hSpec := P043OriginalEnergyReadback.energy_spec S hS R m (k036_call ((intoRetained) R) [s])
  have hOut := retained_energy_outside x d n hn S hS hAb anchor D26 pos w δ hR tau R s m
  have hTail := retained_tail_bound x d n hn S hS hAb anchor D26 pos w δ hR tau R s m B hB
    (fun k hk i z hz => (hb k hk i z hz).2)
  p053_kernel_application (P043GlobalPhysicalEndInverseIntegral.integral_bound S hS anchor false)
    [(Q).measure, P043GlobalPhysicalEndIntegral.incoming_measure x d n S hS hn anchor w.B,
     e, E, hec, hSpec.1, hei, hSpec.2.2.1, he0, hOut, multiplierBudget 4 r m B, hTail]

end Ordered

local notation "Hodge" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "targetInsert" => KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS
local notation "targetReturn" => fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau
local notation "twoPart" => NativeTargetJets.alternatingCoreToOrdered Ra R2

local instance retainedTargetGroup (m : ℕ) :
    NormedAddCommGroup (targetSobolev S hS m R0 Ra R2 (Hodge)) :=
  NativeSobolevCompletion.completedCoreNormedGroup (targetForm S hS m R0 Ra R2 (Hodge))

private theorem retained_norm_sq (m : ℕ) (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖(targetInsert) m R0 Ra R2 (Hodge) a‖^2 =
      (∫ p, P043OriginalEnergyReadback.energy S hS R0 m a.1 p ∂originalFullMeasure S) +
        (1 / 2 : ℝ) * ∫ p, P043OriginalEnergyReadback.energy S hS R2 m ((twoPart) a.2.val) p
          ∂originalFullMeasure S := by
  let e0 := P043OriginalEnergyReadback.energy S hS R0 m a.1
  let e2 := P043OriginalEnergyReadback.energy S hS R2 m ((twoPart) a.2.val)
  let μ := originalFullMeasure S
  have h0 : Integrable e0 μ := (P043OriginalEnergyReadback.energy_spec S hS R0 m a.1).2.2.1
  have h2 : Integrable e2 μ := (P043OriginalEnergyReadback.energy_spec S hS R2 m ((twoPart) a.2.val)).2.2.1
  have hSplit := integral_add h0 (h2.const_mul (1 / 2 : ℝ))
  have hScale : (∫ p, (1 / 2 : ℝ) * e2 p ∂μ) = (1 / 2 : ℝ) * ∫ p, e2 p ∂μ :=
    integral_const_mul (1 / 2 : ℝ) e2
  have hNorm := P043OriginalEnergyReadback.target_completion_norm_sq_integral S hS m R0 Ra R2 a
  k036_done hNorm.trans (hSplit.trans (congrArg (fun t : ℝ => (∫ p, e0 p ∂μ) + t) hScale))

private theorem add_half_scaled {a b c d A : ℝ} (ha : a ≤ A * c) (hb : b ≤ A * d) :
    a + (1 / 2 : ℝ) * b ≤ A * (c + (1 / 2 : ℝ) * d) := by
  calc
    _ ≤ A * c + (1 / 2 : ℝ) * (A * d) :=
      add_le_add ha (mul_le_mul_of_nonneg_left hb (by norm_num))
    _ = _ := by ring

private theorem compare_retained_squares
    (c0 c2 u v a0 a2 b0 b2 j0 j2 : ℝ)
    (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : u ^ 2 = a0 + (1 / 2 : ℝ) * a2)
    (hv2 : v ^ 2 = j0 + (1 / 2 : ℝ) * j2)
    (he0 : a0 = b0) (he2 : a2 = b2)
    (hj0 : 0 ≤ j0) (hj2 : 0 ≤ j2)
    (hb0 : b0 ≤ c0 ^ 2 * j0) (hb2 : b2 ≤ c2 ^ 2 * j2) :
    u ≤ (c0 + c2) * v := by
  let c := c0 + c2
  have hc : 0 ≤ c := add_nonneg hc0 hc2
  have hSq0 : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 (le_add_of_nonneg_right hc2) 2
  have hSq2 : c2 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc2 (le_add_of_nonneg_left hc0) 2
  have h0 := le_of_eq_of_le he0 (hb0.trans (mul_le_mul_of_nonneg_right hSq0 hj0))
  have h2 := le_of_eq_of_le he2 (hb2.trans (mul_le_mul_of_nonneg_right hSq2 hj2))
  have hSum := add_half_scaled h0 h2
  have hScaled := congrArg (fun t : ℝ => c ^ 2 * t) hv2.symm
  have hSq := le_of_eq_of_le hu2 (le_of_le_of_eq hSum (hScaled.trans (mul_pow c v 2).symm))
  exact (sq_le_sq₀ hu (mul_nonneg hc hv)).mp hSq

private theorem nonneg_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (e : X → ℝ) (he : ∀ p, 0 ≤ e p) : 0 ≤ ∫ p, e p ∂μ :=
  integral_nonneg he

set_option maxHeartbeats 3000000 in
private theorem retained_bound_at (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : (Q).TargetCore,
      ‖(targetInsert) m R0 Ra R2 (Hodge) ((targetReturn) s)‖ ≤ C * ‖(Q).targetInsertion m s‖ := by
  have bound0 := ordered_retained_integral_bound x d n hn S hS hAb anchor D26 pos w δ hR tau R0 m
  let c0 := bound0.choose
  have hc0 := bound0.choose_spec.1
  have h0 := bound0.choose_spec.2
  have bound2 := ordered_retained_integral_bound x d n hn S hS hAb anchor D26 pos w δ hR tau R2 m
  let c2 := bound2.choose
  have hc2 := bound2.choose_spec.1
  have h2 := bound2.choose_spec.2
  let c := c0 + c2
  have hc : 0 ≤ c := add_nonneg hc0 hc2
  refine ⟨c,hc,fun s => ?_⟩
  let a := k036_call (targetReturn) [s]
  let s2 := (P043NativeEnergyIntegration.targetTwo (Q)) s.2
  let a2 := (twoPart) a.2.val
  let b0 := k036_call ((intoRetained) R0) [s.1]
  let b2 := k036_call ((intoRetained) R2) [s2]
  let E0 (t : OriginalCore S 0 R0) := ∫ p, P043OriginalEnergyReadback.energy S hS R0 m t p ∂originalFullMeasure S
  let E2 (t : OriginalCore S 2 R2) := ∫ p, P043OriginalEnergyReadback.energy S hS R2 m t p ∂originalFullMeasure S
  let e0 := k036_call (P043GlobalOrderedChannelEnergy.energy Q 0 m) [s.1]
  let e2 := k036_call (P043GlobalOrderedChannelEnergy.energy Q 2 m) [s2]
  let J0 := ∫ p, e0 p ∂((Q).measure)
  let J2 := ∫ p, e2 p ∂((Q).measure)
  let ins := (targetInsert) m R0 Ra R2 (Hodge) a
  let cyl := (Q).targetInsertion m s
  have hs0 := k036_call (scalar_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [s]
  have hs2 := k036_call (two_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [s]
  have hRet := k036_call (retained_norm_sq x d n S hS R0 Ra R2 m) [a]
  have hChannel := k036_call (P043GlobalOrderedChannelEnergy.target_norm_sq_split Q m) [s]
  have hn0 := k036_call (nonneg_integral (Q).measure)
    [e0, k036_call (P043GlobalOrderedChannelEnergy.energy_nonneg Q 0 m) [s.1]]
  have hn2 := k036_call (nonneg_integral (Q).measure)
    [e2, k036_call (P043GlobalOrderedChannelEnergy.energy_nonneg Q 2 m) [s2]]
  p053_kernel_application (compare_retained_squares)
    [c0, c2, ‖ins‖, ‖cyl‖, E0 a.1, E2 a2, E0 b0, E2 b2, J0, J2,
     hc0, hc2, norm_nonneg ins, norm_nonneg cyl, hRet, hChannel,
     congrArg E0 hs0, congrArg E2 hs2, hn0, hn2,
     k036_call (h0) [s.1], k036_call (h2) [s2]]

theorem retained_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : (Q).TargetCore,
      ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2
          (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS)
          (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau s)‖ ≤
        C * ‖(Q).targetInsertion 0 s‖ :=
  retained_bound_at x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau 0

#print axioms retained_bound
end Knot036.Atlas.Incoming
end
