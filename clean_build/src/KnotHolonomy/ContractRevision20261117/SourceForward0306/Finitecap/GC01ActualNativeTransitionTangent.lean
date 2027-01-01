import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOpenSubtypeDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativePhaseDeterminant
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceActualCapNativeCoverTransition
open SourceCapFullDiskSmoothTransition SourceCapNativeChartSmoothTransition SourceCapHalfspaceModel
open KnotHolonomy.Geometry.SurfaceLocalGeometry

theorem actualNativeConstantRotation_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x) (c : ℂ)
    (a : CapSmoothFullDomain x d p) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,nativeNormalRotation c b.2.val)) a =
      (ContinuousLinearMap.id ℝ E2).prodMap (actualNativeRotationLinear c) := by
  have hb : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) := contMDiff_subtype_val
  have hz : ContMDiff (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2) ∞
      (Subtype.val : capSmoothNormalDisk x d → E2) := contMDiff_subtype_val
  have hc := (actualNativeRotation_hasFDerivAt c a.2.val).hasMFDerivAt.comp a.2
    ((hz a.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hce : mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
      (fun z : capSmoothNormalDisk x d => nativeNormalRotation c z.val) a.2 =
      actualNativeRotationLinear c := by
    have hec : mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (fun z : capSmoothNormalDisk x d => nativeNormalRotation c z.val) a.2 =
        (actualNativeRotationLinear c).comp
          (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
            (Subtype.val : capSmoothNormalDisk x d → E2) a.2) := hc.mfderiv
    rw [actualCapNormalRestriction_mfderiv] at hec
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L => L v) hec
  have hh := ((hb a.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap hc
  have he := hh.mfderiv
  change mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,nativeNormalRotation c b.2.val)) a =
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) a.1).prodMap
      (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (fun z : capSmoothNormalDisk x d => nativeNormalRotation c z.val) a.2) at he
  rw [actualCapSurfaceRestriction_mfderiv,hce] at he
  exact he

theorem actualNativeTransition_raw_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        ((capNativeChartTransition x d n hn p q b).1.val,
          (capNativeChartTransition x d n hn p q b).2.val)) a =
      (ContinuousLinearMap.id ℝ E2).prodMap (actualNativeRotationLinear
        (capTransitionPhaseExtended x d n hn p q a.1.val)) := by
  exact (actualNativeTransition_raw_mfderiv x d n hn p q a ha).trans
    (actualNativeConstantRotation_tangent x d p
      (capTransitionPhaseExtended x d n hn p q a.1.val) a)


theorem actualNativeRawRestriction_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapSmoothFullDomain x d p => (b.1.val,b.2.val)) := by
  have hb : ContMDiff NativeCapProductModel boundaryModel ∞
      (fun b : CapSmoothFullDomain x d p => b.1.val) :=
    (contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst
  have hz : ContMDiff NativeCapProductModel (modelWithCornersSelf ℝ E2) ∞
      (fun b : CapSmoothFullDomain x d p => b.2.val) :=
    (contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd
  exact hb.prodMk hz

theorem actualNativeRawRestriction_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,b.2.val)) a =
      ContinuousLinearMap.id ℝ (E2 × E2) := by
  have hb : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) := contMDiff_subtype_val
  have hz : ContMDiff (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2) ∞
      (Subtype.val : capSmoothNormalDisk x d → E2) := contMDiff_subtype_val
  have hh := ((hb a.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
    ((hz a.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have he := hh.mfderiv
  change mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,b.2.val)) a =
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) a.1).prodMap
      (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (Subtype.val : capSmoothNormalDisk x d → E2) a.2) at he
  rw [actualCapSurfaceRestriction_mfderiv,actualCapNormalRestriction_mfderiv] at he
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L => L v) he

/-- Original nonlinear partial chart transition itself, not only its raw
underlying pair: exact tangent matrix on its actual overlap, axis included. -/
theorem actualNativeTransition_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a =
      (ContinuousLinearMap.id ℝ E2).prodMap (actualNativeRotationLinear
        (capTransitionPhaseExtended x d n hn p q a.1.val)) := by
  have ht0 : ContMDiffAt NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a :=
    (capNativeChartTransition_smoothOn x d n hn p q a ha).contMDiffAt
      ((capNativeChartTransition x d n hn p q).open_source.mem_nhds ha)
  have ht := ht0.mdifferentiableAt (by simp)
  have hr := (actualNativeRawRestriction_smooth x d q
    (capNativeChartTransition x d n hn p q a)).mdifferentiableAt (by simp)
  have hc := hr.hasMFDerivAt.comp a ht.hasMFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have hchain := congrArg (fun L => L v) hc.mfderiv
  have hraw := congrArg (fun L => L v)
    (actualNativeTransition_raw_tangent x d n hn p q a ha)
  have hrestriction := congrArg
    (fun L => L ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a) v))
    (actualNativeRawRestriction_tangent x d q
      (capNativeChartTransition x d n hn p q a : CapSmoothFullDomain x d q))
  exact hrestriction.symm.trans (hchain.symm.trans hraw)

theorem actualNativeTransition_tangent_det_one (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a).toLinearMap.det = 1 := by
  have he := congrArg (fun L : (E2 × E2) →L[ℝ] (E2 × E2) => L.toLinearMap.det)
    (actualNativeTransition_tangent x d n hn p q a ha)
  exact he.trans (actualNativeTransition_four_det_one x d n hn p q a ha)

#print axioms actualNativeTransition_tangent
#print axioms actualNativeTransition_tangent_det_one

#print axioms actualNativeConstantRotation_tangent
#print axioms actualNativeTransition_raw_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
