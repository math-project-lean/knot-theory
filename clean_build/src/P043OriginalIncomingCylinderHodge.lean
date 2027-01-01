import P043OriginalIncomingCylinderTensor
import P037IncomingSourceOrientation
import P043OriginalIncomingPhysicalFibre
import P043OriginalIncomingTangent
import P037ActualHodgeRefinement
import P053E29OriginalIncomingCylinderAtlas

/-! Genuine physical hodgeAt self-duality on every original regular
incoming end point with time greater than one. The original positive
cylinder metric and orientation are obtained through their exact raw
chart refinement, in both actual tangent slots. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeMetricCoordinates NativeCovariantCalculus
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037OriginalFlat P037ActualNative P037ProductCalibration
open P037Matching P037Hodge P037BandFields P037OrientedCharts P037OrientedMetric
open P043OriginalIncomingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C0" => incomingCylinderChartE4
local notation "cal" => incomingCylinderData
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "g0" => P037CylinderMetric.incomingCylinder x d n hn S hS
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS

def rawPull (p : active) (ia : IncomingChartIndex×ℝ) (z : E4)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p)) :
    E4 [⋀^Fin 2]→L[ℝ]V0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau p).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap (incomingChartTangent x d n S (parameter p) ia z))

theorem rawSelfDual (p : active) (ht : 1<p.val.2)
    (ia : IncomingChartIndex×ℝ) (z : E4) (hz : z∈(C0 ia).target)
    (hb : (C0 ia).symm z=p.val)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (hA : hodgeAt S.completion S.metricData.metric (point x d n S p) A=A) :
    calibratedHodge nativeBasis ((g0).tensor ia z) (incomingCylinderSign ia z)
      (rawPull x d n S hS hAb anchor hR tau p ia z A)=rawPull x d n S hS hAb anchor hR tau p ia z A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let T := incomingChartTangentEquiv x d n hn S hS (parameter p) ht ia z hz hb
  let F := (P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau p)
  have hg (v w : E4) : (g0).tensor ia z v w=
      actualMetricBilinear S.metricData.metric (point x d n S p) (T v) (T w) := by
    change (g0).tensor ia z v w=S.metricData.metric.tensor (point x d n S p)
      (incomingChartTangent x d n S (parameter p) ia z v)
      (incomingChartTangent x d n S (parameter p) ia z w)
    exact incomingChartTangent_metric x d n hn S hS (parameter p) ht ia z hb v w
  have hs : incomingCylinderSign ia z=nativeScalarOrientationSign
      (orientationForm S.completion (point x d n S p) (fun j=>T (nativeBasis j))) := by
    exact incomingChartTangent_orientation x d n S (parameter p) ia z hz hb
  exact (originalCalibratedSD S.completion S.metricData.metric (point x d n S p)
    nativeBasis T F ((g0).tensor ia z) (incomingCylinderSign ia z) hg hs ⟨A,hA⟩).property

def positivePull (p : active) (i : (IncomingChartIndex×ℝ)×Bool) (z : E4)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p)) :
    E4 [⋀^Fin 2]→L[ℝ]V0 :=
  (rawPull x d n S hS hAb anchor hR tau p i.1 ((signEquiv (m:=4) i.2).symm z) A).compContinuousLinearMap
    (signEquiv (m:=4) i.2).symm.toContinuousLinearMap

theorem positiveSelfDual (p : active) (ht : 1<p.val.2)
    (i : (IncomingChartIndex×ℝ)×Bool) (z : E4) (hz : z∈(C i).target)
    (hb : (C i).symm z=p.val)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (hA : hodgeAt S.completion S.metricData.metric (point x d n S p) A=A) :
    calibratedHodge nativeBasis ((g).tensor i z) 1 (positivePull x d n S hS hAb anchor hR tau p i z A)=
      positivePull x d n S hS hAb anchor hR tau p i z A := by
  let R := (signEquiv (m:=4) i.2).symm
  have hr : R z∈(C0 i.1).target :=
    refined_target_raw J C0 (cal).sign (cal).locally_constant i z hz
  have hs := rawSelfDual x d n S hS hAb anchor hR tau hn p ht i.1 (R z) hr hb A hA
  have hh := P037ActualHodgeRefinement.incomingCylinder_hodge2
    (V:=V0) x d n hn S hS i z hz
      (rawPull x d n S hS hAb anchor hR tau p i.1 (R z) A)
  have hslots := congrArg (fun T : E4 [⋀^Fin 2]→L[ℝ]V0 =>
    T.compContinuousLinearMap (signEquiv (m:=4) i.2).symm.toContinuousLinearMap) hs
  exact hh.symm.trans hslots

theorem positive_inverse_derivative (i : (IncomingChartIndex×ℝ)×Bool)
    (z : E4) (hz : z∈(C i).target) :
    (mfderiv (𝓡 4) J (C i).symm z : E4→L[ℝ]VT)=
      (mfderiv (𝓡 4) J (C0 i.1).symm ((signEquiv (m:=4) i.2).symm z)).comp
        (signEquiv (m:=4) i.2).symm.toContinuousLinearMap := by
  have hr := refined_target_raw J C0 (cal).sign (cal).locally_constant i z hz
  have hd := mfderiv_comp z ((C0 i.1).symm.mdifferentiableAt (by simp) hr)
    (signEquiv (m:=4) i.2).symm.mdifferentiableAt
  rw [ContinuousLinearEquiv.mfderiv_eq] at hd
  exact hd

theorem positivePull_read (p : active)
    (i : (IncomingChartIndex×ℝ)×Bool) (z : E4) (hz : z∈(C i).target)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (v : Fin 2→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    positivePull x d n S hS hAb anchor hR tau p i z A v=
      (P043OriginalIncomingPhysicalFibre.fibre x d n S hS hAb anchor hR tau p)
        (A (fun a=>mfderiv J (𝓡 4) (point x d n S) p
          (mfderiv (𝓡 4) J (C i).symm z (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [positive_inverse_derivative i z hz,P043OriginalIncomingTangent.point_derivative x d n S p]
  rfl

#print axioms rawSelfDual
#print axioms positiveSelfDual
#print axioms positivePull_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingCylinderHodge
