import P043OriginalOutgoingCylinderTensor
import P043OriginalOutgoingTangent
import P037OutgoingSourceOrientation
import P037ActualHodgeRefinement
import P053E29OriginalOutgoingCylinderAtlas

/-! Genuine physical hodgeAt self-duality on every original regular
outgoing end point with time greater than one. The original positive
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261020 NativeMetricCoordinates NativeCovariantCalculus
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037OriginalFlat P037ActualNative P037ProductCalibration
open P037Matching P037Hodge P037BandFields P037OrientedCharts P037OrientedMetric
open P043OriginalOutgoingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C0" => outgoingCylinderChartE4 x d n hn
local notation "cal" => outgoingCylinderData x d n hn
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "g0" => P037CylinderMetric.outgoingCylinder x d n hn S anchor B
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B

theorem parameter_derivative (p : active x d n) :
    (mfderiv J J (parameter x d n) p : VT→L[ℝ]VT)=ContinuousLinearMap.id ℝ VT := by
  exact P043OriginalOutgoingTangent.parameter_derivative x d n p

include hn in
theorem point_derivative_source (p : active x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (mfderiv J (𝓡 4) (point x d n S) p : VT→L[ℝ]Model 4)=
      mfderiv J (𝓡 4) (outgoingSourcePoint x d n S) (parameter x d n p) := by
  exact P043OriginalOutgoingTangent.point_derivative x d n S hn p

def rawPull (p : active x d n) (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p)) :
    E4 [⋀^Fin 2]→L[ℝ]V0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (physicalFrame x d n S hS hAb anchor p).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap (outgoingChartTangent x d n hn S (parameter x d n p) ia z))

theorem rawSelfDual (p : active x d n) (ht : 1<p.val.2)
    (ia : OutgoingChartIndex x d n hn×ℝ) (z : E4) (hz : z∈(C0 ia).target)
    (hb : (C0 ia).symm z=p.val)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (hA : hodgeAt S.completion S.metricData.metric (point x d n S p) A=A) :
    calibratedHodge nativeBasis ((g0).tensor ia z) (outgoingCylinderSign x d n hn ia z)
      (rawPull x d n S hS hAb anchor hn p ia z A)=rawPull x d n S hS hAb anchor hn p ia z A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let T := outgoingChartTangentEquiv x d n hn S hS anchor B (parameter x d n p) ht ia z hz hb
  let F := (physicalFrame x d n S hS hAb anchor p).symm
  have hg (v w : E4) : (g0).tensor ia z v w=
      actualMetricBilinear S.metricData.metric (point x d n S p) (T v) (T w) := by
    change (g0).tensor ia z v w=S.metricData.metric.tensor (point x d n S p)
      (outgoingChartTangent x d n hn S (parameter x d n p) ia z v)
      (outgoingChartTangent x d n hn S (parameter x d n p) ia z w)
    rw [point_eq_source]
    exact outgoingChartTangent_metric x d n hn S hS anchor B (parameter x d n p) ht ia z hb v w
  have hs : outgoingCylinderSign x d n hn ia z=nativeScalarOrientationSign
      (orientationForm S.completion (point x d n S p) (fun j=>T (nativeBasis j))) := by
    rw [point_eq_source]
    exact outgoingChartTangent_orientation x d n hn S (parameter x d n p) ia z hz hb
  exact (originalCalibratedSD S.completion S.metricData.metric (point x d n S p)
    nativeBasis T F ((g0).tensor ia z) (outgoingCylinderSign x d n hn ia z) hg hs ⟨A,hA⟩).property

def positivePull (p : active x d n) (i : (OutgoingChartIndex x d n hn×ℝ)×Bool) (z : E4)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p)) :
    E4 [⋀^Fin 2]→L[ℝ]V0 :=
  (rawPull x d n S hS hAb anchor hn p i.1 ((signEquiv (m:=4) i.2).symm z) A).compContinuousLinearMap
    (signEquiv (m:=4) i.2).symm.toContinuousLinearMap

theorem positiveSelfDual (p : active x d n) (ht : 1<p.val.2)
    (i : (OutgoingChartIndex x d n hn×ℝ)×Bool) (z : E4) (hz : z∈(C i).target)
    (hb : (C i).symm z=p.val)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (hA : hodgeAt S.completion S.metricData.metric (point x d n S p) A=A) :
    calibratedHodge nativeBasis ((g).tensor i z) 1 (positivePull x d n S hS hAb anchor hn p i z A)=
      positivePull x d n S hS hAb anchor hn p i z A := by
  let R := (signEquiv (m:=4) i.2).symm
  have hr : R z∈(C0 i.1).target :=
    refined_target_raw J C0 (cal).sign (cal).locally_constant i z hz
  have hs := rawSelfDual x d n S hS hAb anchor hn B p ht i.1 (R z) hr hb A hA
  have hh := P037ActualHodgeRefinement.outgoingCylinder_hodge2
    (V:=V0) x d n hn S anchor B i z hz
      (rawPull x d n S hS hAb anchor hn p i.1 (R z) A)
  have hslots := congrArg
    (fun W : E4 [⋀^Fin 2]→L[ℝ]V0=>W.compContinuousLinearMap R.toContinuousLinearMap) hs
  exact hh.symm.trans hslots

theorem positive_inverse_derivative (i : (OutgoingChartIndex x d n hn×ℝ)×Bool)
    (z : E4) (hz : z∈(C i).target) :
    (mfderiv (𝓡 4) J (C i).symm z : E4→L[ℝ]VT)=
      (mfderiv (𝓡 4) J (C0 i.1).symm ((signEquiv (m:=4) i.2).symm z)).comp
        (signEquiv (m:=4) i.2).symm.toContinuousLinearMap := by
  have hr := refined_target_raw J C0 (cal).sign (cal).locally_constant i z hz
  have hd := mfderiv_comp z ((C0 i.1).symm.mdifferentiableAt (by simp) hr)
    (signEquiv (m:=4) i.2).symm.mdifferentiableAt
  rw [ContinuousLinearEquiv.mfderiv_eq] at hd
  exact hd

theorem positivePull_read (p : active x d n)
    (i : (OutgoingChartIndex x d n hn×ℝ)×Bool) (z : E4) (hz : z∈(C i).target)
    (A : TangentSpace (𝓡 4) (point x d n S p) [⋀^Fin 2]→L[ℝ]Fiber S.bundle (point x d n S p))
    (v : Fin 2→E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    positivePull x d n S hS hAb anchor hn p i z A v=
      (physicalFrame x d n S hS hAb anchor p).symm
        (A (fun a=>mfderiv J (𝓡 4) (point x d n S) p
          (mfderiv (𝓡 4) J (C i).symm z (v a)))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [positive_inverse_derivative x d n hn i z hz,point_derivative_source x d n S hn p]
  rfl

#print axioms rawSelfDual
#print axioms positiveSelfDual
#print axioms positivePull_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderHodge
