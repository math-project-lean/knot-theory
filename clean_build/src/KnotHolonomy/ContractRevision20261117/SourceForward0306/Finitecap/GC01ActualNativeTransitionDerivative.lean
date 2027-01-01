import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativePhaseLinear
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionFreeze
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 200000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceActualCapNativeCoverTransition SourceCapFullDiskSmoothTransition
open SourceCapNativeChartSmoothTransition SourceCapHalfspaceModel
open KnotHolonomy.Geometry.SurfaceLocalGeometry

theorem actualNativeConstantRotation_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x) (c : ℂ) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapFullChartDomain x d p => (b.1.val,nativeNormalRotation c b.2.val)) := by
  have hb : ContMDiff NativeCapProductModel boundaryModel ∞
      (fun b : CapSmoothFullDomain x d p => b.1.val) :=
    (contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst
  have hz : ContMDiff NativeCapProductModel (modelWithCornersSelf ℝ E2) ∞
      (fun b : CapSmoothFullDomain x d p => b.2.val) :=
    (contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd
  exact hb.prodMk ((actualNativeRotationLinear c).contDiff.contMDiff.comp hz)

/-- The actual native transition, not a chosen linear substitute, has the
derivative of base identity times its SAME original deck rotation at the point. -/
theorem actualNativeTransition_raw_mfderiv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapFullChartDomain x d p =>
        ((capNativeChartTransition x d n hn p q b).1.val,
          (capNativeChartTransition x d n hn p q b).2.val)) a =
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapFullChartDomain x d p =>
        (b.1.val,nativeNormalRotation
          (capTransitionPhaseExtended x d n hn p q a.1.val) b.2.val)) a := by
  exact (((actualNativeConstantRotation_smooth x d p
    (capTransitionPhaseExtended x d n hn p q a.1.val) a).mdifferentiableAt
      (by simp)).hasMFDerivAt.congr_of_eventuallyEq
        (actualNativeTransition_eventually_constant_rotation x d n hn p q a ha)).mfderiv

#print axioms actualNativeConstantRotation_smooth
#print axioms actualNativeTransition_raw_mfderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
