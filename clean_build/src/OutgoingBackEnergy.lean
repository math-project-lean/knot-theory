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
set_option maxRecDepth 9800
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace Knot036.Atlas.Outgoing

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalTargetSpace KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGlobalNormalization
open P037OriginalFlat P037ActualNative P039FlatSignedSource P037SameWitness
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets NativeTargetJets
open P043RotationNativeCoordinates P043OriginalPhysicalEndEnergy
open P036OriginalTargetDensity

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (pos : PositiveNormalConvention S)
  (w : Paired x d n S hn anchor)

local instance : T2Space (Geometry.GG41Original.OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (Geometry.GG41Original.OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor w.B
local notation "Conn" => coefficients x d S hS hAb anchor A g
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
  P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "rho" => P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B
local notation "Q[" t "]" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 t (-t)
local notation "O[" t "]" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor w.B t (-t)
local notation "pi" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "Pclamp" => P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S
local notation "old" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "ret" => toRetained x d n hn S hS hAb anchor D26 pos w

private theorem zero_jet_value {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r k : ℕ} (Γ : X → X →L[ℝ] X →L[ℝ] X) (B : X → X →L[ℝ] V →L[ℝ] V)
    (f : X → ContinuousMultilinearMap ℝ (fun _ : Fin r => X) V) (e : Fin k → X) (z : X) :
    jetEnergy Γ B f 0 e z = coefficientEnergy e (f z) := by
  simp only [jetEnergy, Nat.zero_add, Finset.sum_range_one] <;> rfl

private theorem coefficient_energy_smul {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r k : ℕ} (e : Fin k → X) (t : ContinuousMultilinearMap ℝ (fun _ : Fin r => X) V) (b : ℝ) :
    coefficientEnergy e (b • t) = b ^ 2 * coefficientEnergy e t := by
  simp only [coefficientEnergy, ContinuousMultilinearMap.smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Finset.mul_sum]

private theorem inverse_slot {X Slot Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Slot] [NormedSpace ℝ Slot]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : Slot ≃L[ℝ] Z)
    (D : X →L[ℝ] Z) (B : Slot →L[ℝ] Z) (C₀ C₁ : X →L[ℝ] Slot)
    (hD : D = B.comp C₀) (hC : C₀ = C₁) (hB : ∀ u, F u = B u) (t : X) :
    F.symm (D t) = C₁ t := by
  rw [hD, ContinuousLinearMap.comp_apply, hC, ← hB, F.symm_apply_apply]

private theorem unit_square_mul (b : ℝ) : (1 : ℝ)^2 * b = b :=
  (congrArg (fun c : ℝ => c * b) (one_pow 2)).trans (one_mul b)

private theorem time_above_one {t : ℝ} (h : ¬ t < 2) : 1 < t :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_not_gt h)

private theorem point_clamped (a : active x d n) (ht : 1 ≤ a.val.2) :
    (point x d n S a).val = Pclamp a.val := by
  have hp := congrArg Subtype.val (point_eq_source x d n S a)
  let t : Completion.PositiveTime := ⟨max 1 a.val.2,
    lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_left 1 a.val.2)⟩
  have he : (⟨a.val.2, a.property.2⟩ : Completion.PositiveTime) = t :=
    Subtype.ext (max_eq_right ht).symm
  have hq := congrArg (fun b : Completion.PositiveTime =>
    physicalEndPoint S true (a.val.1.val.2, b)) he
  k036_done hp.trans hq

section Ordered

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
  (s : P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore
    x d n hn S hS hAb anchor w.B D26 r)

include s

local notation "e" => P043OriginalEnergyReadback.energy S hS R 0 ((ret) R s)
local notation "SK" => P043OriginalOutgoingInverseSupport.supportSet x d n S hS hAb anchor hn ((old) s)

section Chart

variable (i : (Geometry.GG41Original.OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : Model 4)
  (hp0 : ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
      Geometry.GG41Original.OutgoingBoundary x d n × ℝ) ∈ P043OriginalOutgoingCylinderTensor.active x d n)

local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "pC" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn i z0 hp0 R ((ret) R s)

private theorem retained_raw (z : E4)
    (hz : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0) :
    raw z = rho ((C i).symm z) • ((old) s).val i z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let a := κ z
  let p : P043OriginalOutgoingInverseGeometry.deep x d n := ⟨a.val, a.property.1, hz.2⟩
  have hpv : p.val = (C i).symm z := chart_read x d n (C i) z0 hp0 z hz.1
  let D := P043OriginalOutgoingInverseGeometry.derivative x d n hn S hS anchor w.B p
  let DP : E4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) pC z
  let DA : BoundaryCoord × ℝ →L[ℝ] Model 4 :=
    mfderiv J (𝓡 4) (P043OriginalOutgoingCylinderTensor.point x d n S) a
  let DK : E4 →L[ℝ] (BoundaryCoord × ℝ) := mfderiv (𝓡 4) J κ z
  let DC : E4 →L[ℝ] (BoundaryCoord × ℝ) := mfderiv (𝓡 4) J (C i).symm z
  have hComp : DP = DA.comp DK :=
    mfderiv_comp z (((point_smooth x d n S) a).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hChart : DK = DC := chart_derivative x d n (C i) z0 hp0 z hz.1
  have hPost (t : BoundaryCoord × ℝ) : D t = DA t :=
    P043OriginalOutgoingInverseGeometry.derivative_read x d n hn S hS anchor w.B p t
  have hSlot (t : E4) : D.symm (DP t) = DC t := by
    k036_bind (inverse_slot (X := E4) (Slot := BoundaryCoord × ℝ) (Z := Model 4))
      from_slots [D, DP, DA, DK, DC, hComp, hChart, hPost, t]
  apply ContinuousMultilinearMap.ext
  intro v
  let F := physicalFrame x d n S hS hAb anchor a
  let F₀ := P026Ordinary.actualOriginalFrame S.bundle (pC z)
  let u : Fin r → Model 4 := fun k => DP (v k)
  let t := physicalTensor S R ((ret) R s) (pC z) u
  let slots : Fin r → BoundaryCoord × ℝ := fun k => DC (v k)
  let val := tangent x d S hS hAb anchor J C cv ((old) s) p.val slots
  have hFrame : F₀.symm (F (raw z v)) = F₀.symm t := by
    k036_done P043GlobalOutgoingRegularEnergy.raw_read x d n S hS hAb anchor hn i z0 hp0 R ((ret) R s) z v
  have hTensor := k036_call (toRetained_physical x d n hn S hS hAb anchor D26 pos w R) [s]
  have hSigned := k036_call (signed_old x d n hn S hS hAb anchor w.B D26 (q := r)) [s]
  have hRead := k036_call (P043OriginalOutgoingInverseTensor.tensor_frame_read
    x d n S hS hAb anchor hn w.B pos D26 (r := r)) [((old) s), hSigned, p, u]
  have hAt := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 4) (Fiber S.bundle (pC z)) => T u)
    (congrFun hTensor (pC z))
  have hInv : t = rho p.val • F (tangent x d S hS hAb anchor J C cv ((old) s) p.val
      (fun k => D.symm (u k))) := by
    k036_done hAt.trans hRead
  have hSlots : (fun k => D.symm (u k)) = slots := funext (fun k => hSlot (v k))
  have hPhys : t = rho p.val • F val :=
    hInv.trans (congrArg (fun b : Fin r → BoundaryCoord × ℝ =>
      rho p.val • F (tangent x d S hS hAb anchor J C cv ((old) s) p.val b)) hSlots)
  have hScaled : raw z v = rho p.val • val := by
    apply F.injective
    exact (F₀.symm.injective hFrame).trans (hPhys.trans (map_smul F (rho p.val) val).symm)
  have hVal : val = ((old) s).val i z v := by
    have hMove := congrArg (fun q : Geometry.GG41Original.OutgoingBoundary x d n × ℝ => tangent x d S hS hAb anchor J C cv ((old) s) q slots) hpv
    have hChartRead := tangent_chart x d S hS hAb anchor J C cv ((old) s) i z hz.1.1 v
    k036_done hMove.trans hChartRead
  exact hScaled.trans ((congrArg (fun b : InitialFibre x d S hS hAb anchor => rho p.val • b) hVal).trans
    (congrArg (fun q : Geometry.GG41Original.OutgoingBoundary x d n × ℝ => rho q • ((old) s).val i z v) hpv))

private theorem retained_regular (z : E4)
    (hz : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0) :
    e (pC z).val ≤ nativeJetEnergy Conn g ((old) s) 0 i z := by
  let pc := pC z
  let frame := Geometry.GG37.nativeMetricFrame A g i z
  let LC := P026LC.nativeLC A g i
  let zeroC : E4 → E4 →L[ℝ] (InitialFibre x d S hS hAb anchor) →L[ℝ]
      (InitialFibre x d S hS hAb anchor) := 0
  have hRead := (P043OriginalEnergyReadback.energy_spec S hS R 0 ((ret) R s)).2.2.2
    (.inr pc) (regularCenter S pc) (regularCenter_mem S pc)
  have hProj : (originalNativeAtlas S).projection (.inr pc) (regularCenter S pc) = pc.val :=
    congrArg Subtype.val (regularCenter_point S pc)
  have hRaw := P043GlobalOutgoingRegularEnergy.raw_energy
    x d n S hS hAb pos anchor hn w.B i z0 hp0 R ((ret) R s) 0 z hz
  have hEnergy : e pc.val = jetEnergy LC zeroC raw 0 frame z := by
    k036_done ((congrArg e hProj).symm.trans hRead).trans hRaw.symm
  have hCoeff := retained_raw x d n hn S hS hAb anchor D26 pos w R s i z0 hp0 z hz
  have hSq : (rho ((C i).symm z)) ^ 2 ≤ 1 := by
    have he := P043RotationPhysicalCutoff.outgoing_circle x d n S hn anchor w.B ((C i).symm z)
    linarith only [he, sq_nonneg (P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor w.B ((C i).symm z))]
  have hMain : jetEnergy LC zeroC raw 0 frame z ≤
      coefficientEnergy frame (((old) s).val i z) := by
    have hZero := zero_jet_value LC zeroC raw frame z
    have hScale := coefficient_energy_smul frame (((old) s).val i z) (rho ((C i).symm z))
    have hRawValue := congrArg (fun b : ContinuousMultilinearMap ℝ (fun _ : Fin r => E4)
        (InitialFibre x d S hS hAb anchor) => coefficientEnergy frame b) hCoeff
    have hLe := mul_le_of_le_one_left (coefficientEnergy_nonneg frame (((old) s).val i z)) hSq
    k036_done le_of_eq_of_le (hZero.trans (hRawValue.trans hScale)) hLe
  have hNative := nativeJetEnergy_eq_jetEnergy Conn g ((old) s) 0 i z
  have hNativeValue : nativeJetEnergy Conn g ((old) s) 0 i z =
      coefficientEnergy frame (((old) s).val i z) := by
    k036_done hNative.trans
      (zero_jet_value ((Conn).christoffel i) ((Conn).coefficient i) (((old) s).val i) frame z)
  exact le_of_eq_of_le hEnergy (le_of_le_of_eq hMain hNativeValue.symm)

end Chart

private theorem retained_energy_zero (p : Completion.Ambient d.disk)
    (hp : p ∉ P043OriginalOutgoingInverseSupport.supportSet x d n S hS hAb anchor hn
      (P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 s)) :
    e p = 0 := by
  let T := P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn w.B ((old) s)
  have hSigned := k036_call (signed_old x d n hn S hS hAb anchor w.B D26 (q := r)) [s]
  let H := P043OriginalOutgoingInverseCoverage.localData x d n S hS hAb pos anchor hn w D26
    ((old) s) hSigned
  have hCompact := P043OriginalOutgoingInverseSupport.supportSet_compact x d n S hS hAb anchor hn ((old) s)
  have hTensor := P043OriginalOutgoingInverseSupport.tensor_zero x d n S hS hAb anchor hn w.B ((old) s)
  have hCore (i : OriginalNativeChart S) (z : Model 4)
      (hz : z ∈ (originalNativeAtlas S).domain i)
      (hiz : originalNativeProjection S i z ∉ P043OriginalOutgoingInverseSupport.supportSet
        x d n S hS hAb anchor hn
        (P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 s)) :
      ((ret) R s).val i z = 0 := by
    k036_done P043RotationOriginalLocalCore.family_support S T H SK hCompact hTensor i z hz hiz
  k036_done P043GlobalOriginalEnergySupport.energy_zero S hS R ((ret) R s) SK hCompact hCore 0 p hp

private theorem retained_outside_end (p : Completion.Ambient d.disk)
    (hp : p ∉ P043GlobalPhysicalEndInverseIntegral.endRegion S true) : e p = 0 := by
  have hOut : p ∉ SK := by
    intro hK
    have h := k036_call (P043OriginalOutgoingInverseSupport.supportSet_inside
      x d n S hS hAb anchor hn (r := r)) [((old) s), p, hK]
    let y := h.choose
    let t := h.choose_spec.choose
    have ht := h.choose_spec.choose_spec.1
    have he := h.choose_spec.choose_spec.2
    exact hp ⟨(y.val.2, t), lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht, he.symm⟩
  k036_done k036_call (retained_energy_zero x d n hn S hS hAb anchor D26 pos w R) [s, p, hOut]

private theorem retained_low (p : UnitS3 × Completion.PositiveTime) (hp : p.2.val < 2) :
    e (physicalEndPoint S true p) = 0 := by
  have hOut : physicalEndPoint S true p ∉ SK := by
    intro hK
    have h := k036_call (P043OriginalOutgoingInverseSupport.supportSet_inside
      x d n S hS hAb anchor hn (r := r)) [((old) s), physicalEndPoint S true p, hK]
    let y := h.choose
    let t := h.choose_spec.choose
    have ht := h.choose_spec.choose_spec.1
    have he := h.choose_spec.choose_spec.2
    have hPoint : p = (y.val.2, t) := S.completion.outerOpenEnd_openEmbedding.injective he
    have hTime := congrArg (fun q : UnitS3 × Completion.PositiveTime => q.2.val) hPoint
    exact (not_lt_of_ge (le_trans ht (le_of_eq hTime.symm))) hp
  k036_done k036_call (retained_energy_zero x d n hn S hS hAb anchor D26 pos w R)
    [s, physicalEndPoint S true p, hOut]

variable (δ : ℝ)
local notation "eO" => P043GlobalOrderedChannelEnergy.energy (O[δ]) r 0 ((old) s)
local notation "eQ" => P043GlobalOrderedChannelEnergy.energy (Q[δ]) r 0 s

set_option maxHeartbeats 1950000 in
private theorem retained_at_clamped (p : OutgoingCylinder x d n) :
    e (Pclamp p) ≤ eO p := by
  have hLeft := (P043OriginalEnergyReadback.energy_spec S hS R 0 ((ret) R s)).1.comp
    (P043GlobalOutgoingOriginalEnergy.clampedPoint_continuous x d n S)
  have hRight := P043GlobalOrderedChannelEnergy.energy_continuous (O[δ]) r 0 ((old) s)
  apply ContinuousWithinAt.closure_le
    (P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w p)
    hLeft.continuousAt.continuousWithinAt hRight.continuousAt.continuousWithinAt
  intro q hq
  by_cases hlo : q.2 < 2
  · have hc : max 1 q.2 < 2 := max_lt (by norm_num) hlo
    have hZero := retained_low x d n hn S hS hAb anchor D26 pos w R s
      (q.1.val.2, ⟨max 1 q.2, lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_left 1 q.2)⟩) hc
    have hNonneg := P043GlobalOrderedChannelEnergy.energy_nonneg (O[δ]) r 0 ((old) s) q
    k036_done le_of_eq_of_le hZero hNonneg
  have hreg : q.1.val.2 ∉ range d.representative := hq.resolve_left hlo
  have hqa : q ∈ active x d n :=
    ⟨hreg, lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) (le_of_not_gt hlo)⟩
  have hCover := (A).covers q
  let i := hCover.choose
  let z := hCover.choose_spec.choose
  have hz := hCover.choose_spec.choose_spec.1
  have hChart : (C i).symm z = q := by k036_done hCover.choose_spec.choose_spec.2
  have h0 : (C i).symm z ∈ active x d n :=
    (congrArg (fun a => a ∈ active x d n) hChart).mpr hqa
  have hz0 := chart_mem x d n (C i) z hz h0
  let a := P043OriginalOutgoingCylinderRegular.chart x d n (C i) z h0 z
  have ha : a.val = q := (chart_read x d n (C i) z h0 z hz0).trans hChart
  have ht : 1 < a.val.2 :=
    lt_of_lt_of_eq (time_above_one hlo) (congrArg Prod.snd ha).symm
  have hzU : z ∈ P043GlobalOutgoingRegularEnergy.domain x d n hn i z h0 := ⟨hz0, ht⟩
  have hRegular := k036_call (retained_regular x d n hn S hS hAb anchor D26 pos w R)
    [s, i, z, h0, z, hzU]
  have hP : (physicalPoint x d n S (C i) z h0 z).val = Pclamp q := by
    k036_done (point_clamped x d n S a ht.le).trans (congrArg Pclamp ha)
  have hLeftValue := congrArg e hP
  have hOldRead := P043GlobalOrderedChannelEnergy.energy_read (O[δ]) r 0 ((old) s) i z hz
  have hOldValue : nativeJetEnergy Conn g ((old) s) 0 i z = eO q := by
    k036_done hOldRead.symm.trans (congrArg eO hChart)
  k036_done le_of_eq_of_le hLeftValue.symm (le_of_le_of_eq hRegular hOldValue)

private theorem retained_at_tail (p : UnitS3 × Completion.PositiveTime) :
    e (physicalEndPoint S true p) ≤ eQ (P043GlobalPhysicalEndIntegral.inclusion p) := by
  by_cases hp : p.2.val < 2
  · have hZero := retained_low x d n hn S hS hAb anchor D26 pos w R s p hp
    have hNonneg := P043GlobalOrderedChannelEnergy.energy_nonneg (Q[δ]) r 0 s
      (P043GlobalPhysicalEndIntegral.inclusion p)
    exact le_of_eq_of_le hZero hNonneg
  have hY := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  let y := hY.choose
  have hy := hY.choose_spec
  let q : OutgoingCylinder x d n := (y, p.2.val)
  have hq : pi q = P043GlobalPhysicalEndIntegral.inclusion p := Prod.ext hy rfl
  have hBound := retained_at_clamped x d n hn S hS hAb anchor D26 pos w R s δ q
  have hP : Pclamp q = physicalEndPoint S true p := by
    let t : Completion.PositiveTime := ⟨max 1 p.2.val,
      lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_left 1 p.2.val)⟩
    have ht : t = p.2 := Subtype.ext (max_eq_right (time_above_one hp).le)
    have hpair : (y.val.2, t) = p := Prod.ext hy ht
    k036_done congrArg (physicalEndPoint S true) hpair
  have hEnergy := P043GlobalCylinderOrderedEnergy.Outgoing.energy_read
    x d n hn S hS hAb anchor w.B D26 δ (-δ) 0 s q
  have hOldValue : eO q = eQ (P043GlobalPhysicalEndIntegral.inclusion p) := by
    k036_done hEnergy.symm.trans (congrArg eQ hq)
  exact le_of_eq_of_le (congrArg e hP).symm (le_of_le_of_eq hBound hOldValue)

private theorem retained_ordered_integral :
    (∫ p, e p ∂originalFullMeasure S) ≤ ∫ q, eQ q ∂(Q[δ]).measure := by
  have he := P043OriginalEnergyReadback.energy_spec S hS R 0 ((ret) R s)
  have hPoint (p : UnitS3 × Completion.PositiveTime) :
      e (physicalEndPoint S true p) ≤ (1 : ℝ)^2 * eQ (P043GlobalPhysicalEndIntegral.inclusion p) := by
    have hTail := k036_call (retained_at_tail x d n hn S hS hAb anchor D26 pos w R) [s, δ, p]
    exact le_of_le_of_eq hTail (unit_square_mul _).symm
  have hBound := P043GlobalPhysicalEndInverseIntegral.integral_bound S hS anchor true (Q[δ]).measure
    (P043GlobalPhysicalEndIntegral.outgoing_measure x d n S hS hn anchor w.B)
    eQ e (P043GlobalOrderedChannelEnergy.energy_continuous (Q[δ]) r 0 s) he.1
    (P043GlobalOrderedChannelEnergy.energy_integrable (Q[δ]) r 0 s) he.2.2.1
    (P043GlobalOrderedChannelEnergy.energy_nonneg (Q[δ]) r 0 s)
    (retained_outside_end x d n hn S hS hAb anchor D26 pos w R s) 1 hPoint
  k036_done le_of_le_of_eq hBound (unit_square_mul _)

end Ordered

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2) (δ : ℝ)

attribute [local instance] NativeSobolevCompletion.completedCoreNormedGroup

local instance retainedTargetGroup (m : ℕ) :
    NormedAddCommGroup (targetSobolev S hS m R0 Ra R2
      (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS)) :=
  NativeSobolevCompletion.completedCoreNormedGroup
    (targetForm S hS m R0 Ra R2 (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS))

private theorem retained_norm_sq (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖completionInsertion S hS 0 R0 Ra R2 (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) a‖ ^ 2 =
      (∫ p, P043OriginalEnergyReadback.energy S hS R0 0 a.1 p ∂originalFullMeasure S) +
      (1 / 2 : ℝ) * ∫ p, P043OriginalEnergyReadback.energy S hS R2 0
        (alternatingCoreToOrdered Ra R2 a.2.val) p ∂originalFullMeasure S := by
  let e0 := P043OriginalEnergyReadback.energy S hS R0 0 a.1
  let e2 := P043OriginalEnergyReadback.energy S hS R2 0 (alternatingCoreToOrdered Ra R2 a.2.val)
  let μ := originalFullMeasure S
  have h0 : Integrable e0 μ := (P043OriginalEnergyReadback.energy_spec S hS R0 0 a.1).2.2.1
  have h2 : Integrable e2 μ := (P043OriginalEnergyReadback.energy_spec S hS R2 0
    (alternatingCoreToOrdered Ra R2 a.2.val)).2.2.1
  have hSplit := integral_add h0 (h2.const_mul (1 / 2 : ℝ))
  have hScale : (∫ p, (1 / 2 : ℝ) * e2 p ∂μ) = (1 / 2 : ℝ) * ∫ p, e2 p ∂μ :=
    integral_const_mul (1 / 2 : ℝ) e2
  have hNorm := P043OriginalEnergyReadback.target_completion_norm_sq_integral S hS 0 R0 Ra R2 a
  k036_done hNorm.trans (hSplit.trans (congrArg (fun t : ℝ => (∫ p, e0 p ∂μ) + t) hScale))

private theorem compare_retained_squares
    (u v a₀ a₂ b₀ b₂ j₀ j₂ : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : u ^ 2 = a₀ + (1 / 2 : ℝ) * a₂)
    (hv2 : v ^ 2 = j₀ + (1 / 2 : ℝ) * j₂)
    (he0 : a₀ = b₀) (he2 : a₂ = b₂)
    (hb0 : b₀ ≤ j₀) (hb2 : b₂ ≤ j₂) : u ≤ 1 * v := by
  have h0 := le_of_eq_of_le he0 hb0
  have h2 := le_of_eq_of_le he2 hb2
  have hSum := add_le_add h0 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hSquare := le_of_eq_of_le hu2 (le_of_le_of_eq hSum hv2.symm)
  exact le_of_le_of_eq ((sq_le_sq₀ hu hv).mp hSquare) (one_mul v).symm

set_option maxHeartbeats 2200000 in
theorem retained_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s :
      (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)).TargetCore,
      ‖KnotHolonomy.P036OriginalTargetSpace.completionInsertion S hS 0 R0 Ra R2
          (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS)
          (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ s)‖ ≤
        c * ‖(Q[δ]).targetInsertion 0 s‖ := by
  refine ⟨1, zero_le_one, ?_⟩
  intro s
  let a := k036_call (fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [s]
  let q2 := P043NativeEnergyIntegration.targetTwo (Q[δ]) s.2
  let a2 := alternatingCoreToOrdered Ra R2 a.2.val
  let b0 := k036_call (toRetained x d n hn S hS hAb anchor D26 pos w R0) [s.1]
  let b2 := k036_call (toRetained x d n hn S hS hAb anchor D26 pos w R2) [q2]
  let I0 (b : OriginalCore S 0 R0) := ∫ p, P043OriginalEnergyReadback.energy S hS R0 0 b p ∂originalFullMeasure S
  let I2 (b : OriginalCore S 2 R2) := ∫ p, P043OriginalEnergyReadback.energy S hS R2 0 b p ∂originalFullMeasure S
  let J0 := ∫ p, (k036_call (P043GlobalOrderedChannelEnergy.energy (Q[δ]) 0 0) [s.1]) p ∂(Q[δ]).measure
  let J2 := ∫ p, (k036_call (P043GlobalOrderedChannelEnergy.energy (Q[δ]) 2 0) [q2]) p ∂(Q[δ]).measure
  let ins := completionInsertion S hS 0 R0 Ra R2
    (KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS) a
  let cyl := (Q[δ]).targetInsertion 0 s
  have hRead0 := k036_call (scalar_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [s]
  have hRead2 := k036_call (two_fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [s]
  have hOriginal := k036_call (retained_norm_sq x d n S hS R0 Ra R2) [a]
  have hCylinder := k036_call (P043GlobalOrderedChannelEnergy.target_norm_sq_split (Q[δ]) 0) [s]
  have hBound0 := k036_call (retained_ordered_integral x d n hn S hS hAb anchor D26 pos w R0) [s.1, δ]
  have hBound2 := k036_call (retained_ordered_integral x d n hn S hS hAb anchor D26 pos w R2) [q2, δ]
  p053_kernel_application (compare_retained_squares)
    [‖ins‖, ‖cyl‖, I0 a.1, I2 a2, I0 b0, I2 b2, J0, J2,
     norm_nonneg ins, norm_nonneg cyl, hOriginal, hCylinder,
     congrArg I0 hRead0, congrArg I2 hRead2, hBound0, hBound2]

#print axioms retained_bound

end Knot036.Atlas.Outgoing

end
