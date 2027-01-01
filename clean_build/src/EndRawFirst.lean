import TailEntry
import ReverseCore
import ChartGradient
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 12288
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 320000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
  SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037OriginalProduct P037ActualNative P037NativeAtlas P043NativeTensorAlgebra

universe u v w e h

local instance {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := V) (F := AdjointModel) (σ₁₂ := RingHom.id ℝ)


private theorem regular_first_on_chart {K : Representative} {disk : ImmersedDisk K}
    {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk n omega) (hS : S.GeometryConditions)
    {M : Type w} [TopologicalSpace M] {E : Type e} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type h} [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {Idx : Type w}
    (C : Idx → PartialDiffeomorph I (𝓡 4) M (Model 4) ∞)
    (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
    (g : NativeMetricData (ofDiffeomorphicCover I C cover)) (i : Idx)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Model 4 → Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUi : U ⊆ (C i).target) (hP : KnotHolonomy.P043OriginalRegularTensor.pointSmooth S P U)
    (hmetric : letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      ∀ z ∈ U, ∀ a b, g.tensor i z a b = S.metricData.metric.tensor (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z a) (mfderiv (𝓡 4) (𝓡 4) P z b))
    (L : Model 4 → V ≃ₗᵢ[ℝ] AdjointModel)
    (hL : ContDiffOn ℝ ∞ (fun z => (L z).toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hparallel : letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      ∀ z ∈ U, ∀ a c,
        fderiv ℝ (fun y => (L y).toContinuousLinearEquiv.toContinuousLinearMap) z a c +
          P026Ordinary.actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
            (P z) (mfderiv (𝓡 4) (𝓡 4) P z a) (L z c) = 0)
    (T : KnotHolonomy.P036OriginalAllJets.SmoothTensor S 1)
    (t : Model 4 → NativeOrdered 4 1 V) (ht : ContDiffOn ℝ ∞ t U)
    (hRead : ∀ y ∈ U, ∀ a : Fin 1 → Model 4,
      L y (t y a) = KnotHolonomy.P043OriginalRegularTensor.value S T.val P y a)
    (z : Model 4) (hz : z ∈ U) (v : Fin 2 → Model 4) :
    L z (P043NativeTensorAlgebra.jet (P026LC.nativeLC (ofDiffeomorphicCover I C cover) g i)
      (0 : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) t 1 z v) =
      KnotHolonomy.P043OriginalRegularTensor.value S
        (KnotHolonomy.P036OriginalAllJets.jet S T 1).val P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  set_option backward.isDefEq.respectTransparency true in
  have hJetsPrefix := @P043GlobalOriginalPointJets.all_jets K disk n omega S hS V
    ‹NormedAddCommGroup V› (inferInstance : NormedSpace ℝ V)
    P U hU hP (g.tensor i) ((g.smooth i).mono hUi)
    (fun y hy => g.symmetric i y (hUi hy)) (fun y hy => g.positive i y (hUi hy)) hmetric
    (fun y : Model 4 => (L y).toContinuousLinearEquiv.toContinuousLinearMap)
  have hGamma := (P026LC.nativeLC_smooth (ofDiffeomorphicCover I C cover) g i).mono hUi
  k036_bind hJetsPrefix from_slots [hL, hparallel, hGamma, (1 : ℕ), T, t, ht, hRead, (1 : ℕ), z, hz, v]

namespace Incoming

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0 < n)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

variable (i : (IncomingChartIndex × ℝ) × Bool) (z0 : Model 4)
  (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R)
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau (C i) z0 hp0
local notation "U" => P043GlobalIncomingRegularEnergy.domain i z0 hp0
local notation "raw" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau i z0 hp0 R s
local notation "T" => (⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ :
  KnotHolonomy.P036OriginalAllJets.SmoothTensor S 1)


theorem regular_first (z : E4) (hz : z ∈ U) (v : Fin 2 → E4) :
    L z (P043NativeTensorAlgebra.jet (P026LC.nativeLC A g i)
      (0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0) raw 1 z v) =
      KnotHolonomy.P043OriginalRegularTensor.value S
        (KnotHolonomy.P036OriginalAllJets.jet S T 1).val P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hUi : U ⊆ (C i).target := fun _ hy => hy.1.1
  have hU := P043GlobalIncomingRegularEnergy.domain_open i z0 hp0
  have hP : KnotHolonomy.P043OriginalRegularTensor.pointSmooth S P U :=
    (P043OriginalIncomingCylinderRegular.physicalPoint_smooth x d n S (C i) z0 hp0).mono
    inter_subset_left
  have hL : ContDiffOn ℝ ∞ (fun y => (L y).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    (P043GlobalIncomingRegularFrame.frame_smooth x d n S hS hAb anchor hR tau (C i)
    z0 hp0).mono inter_subset_left
  have hMetric (y : E4) (hy : y ∈ U) :=
    P043GlobalIncomingRegularMetric.metric x d n S hS hn i z0 hp0 y hy.1 hy.2
  have hParallel (y : E4) (hy : y ∈ U) (a : E4) (b : V0) :=
    P043GlobalIncomingRegularFrame.parallel x d n S hS hAb anchor hR tau (C i) z0 hp0 y hy.1
      (by rw [P043GlobalIncomingRegularMetric.clock x d n S i z0 hp0 y]; exact hy.2) a b
  have hSmooth := P043GlobalIncomingRegularEnergy.raw_smooth x d n S hS hAb anchor hR tau
    i z0 hp0 R s
  have hRead (y : E4) (_hy : y ∈ U) (a : Fin 1 → E4) :=
    P043GlobalIncomingRegularEnergy.raw_read x d n S hS hAb anchor hR tau i z0 hp0 R s y a
  k036_bind (regular_first_on_chart S hS J C cv (g) i (V := V0) P U) from_slots
    [hU, hUi, hP, hMetric, L, hL, hParallel, T, raw, hSmooth, hRead, z, hz, v]


theorem regular_value (z : E4) (hz : z ∈ U) :
    jetEnergy (P026LC.nativeLC A g i) (0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0) raw 0
      (Geometry.GG37.nativeMetricFrame A g i z) z =
      P043OriginalEnergyReadback.energy S hS R 0 s (P z).val := by
  let p := P z
  let e := P043OriginalEnergyReadback.energy S hS R 0 s
  have hRead := (P043OriginalEnergyReadback.energy_spec S hS R 0 s).2.2.2
    (.inr p) (regularCenter S p) (regularCenter_mem S p)
  have hPoint : (originalNativeAtlas S).projection (.inr p) (regularCenter S p) = p.val :=
    congrArg Subtype.val (regularCenter_point S p)
  have hEnergy := (congrArg e hPoint).symm.trans hRead
  have hRaw := P043GlobalIncomingRegularEnergy.raw_energy x d n S hS hAb anchor hR tau hn
    i z0 hp0 R s 0 z hz
  k036_done hRaw.trans hEnergy.symm

#print axioms regular_first
#print axioms regular_value

end Incoming

namespace Outgoing

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (B : GG41OriginalSelection x d n S hn anchor)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

variable (i : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : Model 4)
  (hp0 : ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
    OutgoingBoundary x d n × ℝ) ∈ P043OriginalOutgoingCylinderTensor.active x d n)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R)
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalOutgoingRegularFrame.frame x d n S hS hAb anchor (C i) z0 hp0
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn i z0 hp0 R s
local notation "T" => (⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ :
  KnotHolonomy.P036OriginalAllJets.SmoothTensor S 1)


include pos in
theorem regular_first (z : E4) (hz : z ∈ U) (v : Fin 2 → E4) :
    L z (P043NativeTensorAlgebra.jet (P026LC.nativeLC A g i)
      (0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0) raw 1 z v) =
      KnotHolonomy.P043OriginalRegularTensor.value S
        (KnotHolonomy.P036OriginalAllJets.jet S T 1).val P z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hUi : U ⊆ (C i).target := fun _ hy => hy.1.1
  have hU := P043GlobalOutgoingRegularEnergy.domain_open x d n hn i z0 hp0
  have hP : KnotHolonomy.P043OriginalRegularTensor.pointSmooth S P U :=
    (P043OriginalOutgoingCylinderRegular.physicalPoint_smooth x d n S (C i) z0 hp0).mono
    inter_subset_left
  have hL : ContDiffOn ℝ ∞ (fun y => (L y).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    (P043GlobalOutgoingRegularFrame.frame_smooth x d n S hS hAb pos anchor (C i)
    z0 hp0).mono inter_subset_left
  have hMetric (y : E4) (hy : y ∈ U) :=
    P043GlobalOutgoingRegularMetric.metric x d n S hS hn anchor B i z0 hp0 y hy.1 hy.2
  have hParallel (y : E4) (hy : y ∈ U) (a : E4) (b : V0) :=
    P043GlobalOutgoingRegularFrame.parallel x d n S hS hAb pos anchor (C i) z0 hp0 y hy.1 hy.2 a b
  have hSmooth := P043GlobalOutgoingRegularEnergy.raw_smooth x d n S hS hAb pos anchor hn
    i z0 hp0 R s
  have hRead (y : E4) (_hy : y ∈ U) (a : Fin 1 → E4) :=
    P043GlobalOutgoingRegularEnergy.raw_read x d n S hS hAb anchor hn i z0 hp0 R s y a
  k036_bind (regular_first_on_chart S hS J C cv (g) i (V := V0) P U) from_slots
    [hU, hUi, hP, hMetric, L, hL, hParallel, T, raw, hSmooth, hRead, z, hz, v]


include pos in
theorem regular_value (z : E4) (hz : z ∈ U) :
    jetEnergy (P026LC.nativeLC A g i) (0 : E4 → E4 →L[ℝ] V0 →L[ℝ] V0) raw 0
      (Geometry.GG37.nativeMetricFrame A g i z) z =
      P043OriginalEnergyReadback.energy S hS R 0 s (P z).val := by
  let p := P z
  let e := P043OriginalEnergyReadback.energy S hS R 0 s
  have hRead := (P043OriginalEnergyReadback.energy_spec S hS R 0 s).2.2.2
    (.inr p) (regularCenter S p) (regularCenter_mem S p)
  have hPoint : (originalNativeAtlas S).projection (.inr p) (regularCenter S p) = p.val :=
    congrArg Subtype.val (regularCenter_point S p)
  have hEnergy := (congrArg e hPoint).symm.trans hRead
  have hRaw := P043GlobalOutgoingRegularEnergy.raw_energy x d n S hS hAb pos anchor hn B
    i z0 hp0 R s 0 z hz
  k036_done hRaw.trans hEnergy.symm

#print axioms regular_first
#print axioms regular_value

end Outgoing
end Knot036.Back
end
