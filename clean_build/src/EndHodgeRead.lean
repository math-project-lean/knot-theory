import NativeGradient
import PartialZero
import ProjectionMove
import FullEndStar
import RegularDetection
import ZeroEnergy
import CylinderHodgeInverse
import CylinderRanks
import PhysicalQuadrant

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12288
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 320000

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDGeometry
  ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
  SourceCapFilledHausdorff SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalFlat P037OriginalProduct P037ActualNative P037NativeAtlas

universe u

namespace Incoming

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0 < n)
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "I₀" => SphereTimeModel
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

variable (i : (IncomingChartIndex × ℝ) × Bool) (z0 : Model 4)
  (hp0 : (P043IncomingCylinderAtlas.oldCharts i).symm z0 ∈ P043OriginalIncomingCylinderTensor.active)
local notation "κ" => P043OriginalIncomingCylinderRegular.chart (C i) z0 hp0
local notation "P" => P043OriginalIncomingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau (C i) z0 hp0
local notation "U" => P043GlobalIncomingRegularEnergy.domain i z0 hp0


theorem regular_hodge (z : E4) (hz : z ∈ U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let T := mfderiv (𝓡 4) (𝓡 4) (P) z
    let J := (P026Ordinary.actualOriginalFrame S.bundle ((P) z)).symm.trans ((L) z).symm
    ∀ (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z))
      (a : NativeAlternating 4 2 V0),
      (∀ v : Fin 2 → E4, a v = J (A (fun k => T (v k)))) →
      ∀ v : Fin 2 → E4,
        P037Hodge.calibratedHodge P037BandFields.nativeBasis ((g).tensor i z) 1 a v =
          J (hodgeAt S.completion S.metricData.metric ((P) z) A (fun k => T (v k))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := (κ) z
  let T := mfderiv (𝓡 4) (𝓡 4) (P) z
  let G := P026Ordinary.actualOriginalFrame S.bundle ((P) z)
  let J := G.symm.trans ((L) z).symm
  let Q := P043OriginalIncomingCylinderTensor.point x d n S
  let Q' := mfderiv (I₀) (𝓡 4) Q p
  let D := mfderiv (𝓡 4) (I₀) (C i).symm z
  have hBack := (P043OriginalIncomingCylinderRegular.chart_read
    (C i) z0 hp0 z hz.1).symm
  have hChain : T = Q'.comp (mfderiv (𝓡 4) (I₀) (κ) z) := by
    exact mfderiv_comp z
      ((P043OriginalIncomingCylinderTensor.point_smooth x d n S p).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hDer := P043OriginalIncomingCylinderRegular.chart_derivative (C i) z0 hp0 z hz.1
  have hMap : T = Q'.comp D :=
    hChain.trans (congrArg (fun E : E4 →L[ℝ] (Model 3 × ℝ) => Q'.comp E) hDer)
  have hFrame := P043GlobalIncomingRegularFrame.frame_symm_read x d n S hS hAb anchor hR tau
    (C i) z0 hp0 z
  have hColour (b : Fiber S.bundle ((P) z)) :
      P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau p b = J b := by
    have hFibre := P043OriginalIncomingPhysicalFibre.fibre_read x d n S hS hAb anchor hR tau p b
    have hFrameValue := DFunLike.congr_fun hFrame (G.symm b)
    k036_done hFibre.trans hFrameValue.symm
  let pull (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z)) :
      NativeAlternating 4 2 V0 :=
    P043OriginalIncomingCylinderHodge.positivePull x d n S hS hAb anchor hR tau p i z A
  have hRead (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z))
      (v : Fin 2 → E4) : pull A v = J (A (fun j => T (v j))) := by
    have hPull := P043OriginalIncomingCylinderHodge.positivePull_read x d n S hS hAb anchor hR tau
      p i z hz.1.1 A v
    have hFibre := hColour (A (fun j => Q' (D (v j))))
    have hSlots := congrArg (fun E : E4 →L[ℝ] E4 => J (A (fun j => E (v j)))) hMap
    k036_done hPull.trans (hFibre.trans hSlots.symm)
  intro _ _ A a ha v
  have ha' : a = pull A := by
    apply ContinuousAlternatingMap.ext
    intro w
    exact (ha w).trans (hRead A w).symm
  have hStar := positive_star x d n S hS hAb anchor hR tau hn
    p hz.2 i z hz.1.1 hBack A
  have hInput := congrArg (fun b : NativeAlternating 4 2 V0 =>
    P037Hodge.calibratedHodge P037BandFields.nativeBasis ((g).tensor i z) 1 b v) ha'
  have hStarValue := DFunLike.congr_fun hStar v
  have hOutput := hRead (hodgeAt S.completion S.metricData.metric ((P) z) A) v
  k036_done hInput.trans (hStarValue.trans hOutput)

#print axioms regular_hodge
end Incoming

namespace Outgoing

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0 < n) (B : GG41OriginalSelection x d n S hn anchor)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ, BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "I₀" => OutgoingNativeProductModel
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

variable (i : (OutgoingChartIndex x d n hn × ℝ) × Bool) (z0 : Model 4)
  (hp0 : ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
    OutgoingBoundary x d n × ℝ) ∈ P043OriginalOutgoingCylinderTensor.active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalOutgoingRegularFrame.frame x d n S hS hAb anchor (C i) z0 hp0
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn i z0 hp0


theorem regular_hodge (z : E4) (hz : z ∈ U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let T := mfderiv (𝓡 4) (𝓡 4) (P) z
    let J := (P026Ordinary.actualOriginalFrame S.bundle ((P) z)).symm.trans ((L) z).symm
    ∀ (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z))
      (a : NativeAlternating 4 2 V0),
      (∀ v : Fin 2 → E4, a v = J (A (fun k => T (v k)))) →
      ∀ v : Fin 2 → E4,
        P037Hodge.calibratedHodge P037BandFields.nativeBasis ((g).tensor i z) 1 a v =
          J (hodgeAt S.completion S.metricData.metric ((P) z) A (fun k => T (v k))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := (κ) z
  let T := mfderiv (𝓡 4) (𝓡 4) (P) z
  let G := P026Ordinary.actualOriginalFrame S.bundle ((P) z)
  let J := G.symm.trans ((L) z).symm
  let Q := P043OriginalOutgoingCylinderTensor.point x d n S
  let Q' := mfderiv (I₀) (𝓡 4) Q p
  let D := mfderiv (𝓡 4) (I₀) (C i).symm z
  have hBack := (P043OriginalOutgoingCylinderRegular.chart_read x d n
    (C i) z0 hp0 z hz.1).symm
  have hChain : T = Q'.comp (mfderiv (𝓡 4) (I₀) (κ) z) := by
    exact mfderiv_comp z
      ((P043OriginalOutgoingCylinderTensor.point_smooth x d n S p).mdifferentiableAt (by simp))
      ((κ).mdifferentiableAt (by simp) hz.1)
  have hDer := P043OriginalOutgoingCylinderRegular.chart_derivative x d n (C i) z0 hp0 z hz.1
  have hMap : T = Q'.comp D :=
    hChain.trans (congrArg (fun E : E4 →L[ℝ] (BoundaryCoord × ℝ) => Q'.comp E) hDer)
  let G₀ := P043OriginalOutgoingCylinderTensor.physicalFrame x d n S hS hAb anchor p
  have hColour (b : Fiber S.bundle ((P) z)) : G₀.symm b = J b := by
    have hFrameValue := congrArg (fun q : Fiber S.bundle ((P) z) => G₀.symm q)
      (G.apply_symm_apply b)
    k036_done hFrameValue.symm
  let pull (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z)) :
      NativeAlternating 4 2 V0 :=
    P043OriginalOutgoingCylinderHodge.positivePull x d n S hS hAb anchor hn p i z A
  have hRead (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z))
      (v : Fin 2 → E4) : pull A v = J (A (fun j => T (v j))) := by
    have hPull := P043OriginalOutgoingCylinderHodge.positivePull_read x d n S hS hAb anchor hn
      p i z hz.1.1 A v
    have hFibre := hColour (A (fun j => Q' (D (v j))))
    have hSlots := congrArg (fun E : E4 →L[ℝ] E4 => J (A (fun j => E (v j)))) hMap
    k036_done hPull.trans (hFibre.trans hSlots.symm)
  intro _ _ A a ha v
  have ha' : a = pull A := by
    apply ContinuousAlternatingMap.ext
    intro w
    exact (ha w).trans (hRead A w).symm
  have hStar := positive_star x d n S hS hAb anchor hn B
    p hz.2 i z hz.1.1 hBack A
  have hInput := congrArg (fun b : NativeAlternating 4 2 V0 =>
    P037Hodge.calibratedHodge P037BandFields.nativeBasis ((g).tensor i z) 1 b v) ha'
  have hStarValue := DFunLike.congr_fun hStar v
  have hOutput := hRead (hodgeAt S.completion S.metricData.metric ((P) z) A) v
  k036_done hInput.trans (hStarValue.trans hOutput)

#print axioms regular_hodge
end Outgoing
end Knot036.Back
