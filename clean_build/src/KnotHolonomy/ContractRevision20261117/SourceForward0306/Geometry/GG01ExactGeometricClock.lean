import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PostedBoxMeridianClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open SourceNativeDiskPositiveLift SourceNativeDiskRadial SourceNativeProductAngleCover SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.Development.ReferenceConnection
theorem sameCenteredDiskClock (hn : 0<n) (a : axisPlane) {R : ℝ} (hR : 0<R)
    (r : ℝ) (hr : 0<r) (hrR : r<R) :
    let f := ((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)
    ∃ v : punctBox (a:=a) (R:=R),∀ t,ordinaryNativeTrace n hn v t=f (positiveLoop t) := by
  let f := ((centerNative (a:=a) hR).comp (ballToNative R)).comp (positiveBallCircle R r hr hrR)
  obtain ⟨w,ew⟩ := nativeDiskCover_surjective n hn R (f 1).2
  refine ⟨(⟨a,Metric.mem_ball_self hR⟩,w),?_⟩
  intro t
  apply Prod.ext
  · rfl
  · change nativeDiskCover n R (nativeDiskPositiveLiftPath n w t)=_
    rw [nativeDiskPositiveLiftPath_projection n hn,ew]
    apply Subtype.ext
    change nativeNormalRotation (positiveLoop t) ((f 1).2.val)=(f (positiveLoop t)).2.val
    rw [show (f 1).2.val=nativeCircleVector r 1 from native_positive_ball_readback R r hr hrR _,
      show (f (positiveLoop t)).2.val=nativeCircleVector r (positiveLoop t) from native_positive_ball_readback R r hr hrR _]
    change nativeNormalRotation (positiveLoop t) (r • complexToNative (1:ℂ))=r • complexToNative ((positiveLoop t):ℂ)
    rw [map_smul]
    apply congrArg (fun z : Model 2=>r • z)
    change complexToNative (((positiveLoop t):ℂ)*normalComplexCLM (complexToNative 1))=_
    rw [show normalComplexCLM (complexToNative 1)=1 by rw [complexToNative_one]; apply Complex.ext <;> simp [normalComplexCLM],mul_one]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.sameCenteredDiskClock
