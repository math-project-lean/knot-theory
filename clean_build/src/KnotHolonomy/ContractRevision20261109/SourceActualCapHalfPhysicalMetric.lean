import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfProductMetric

/-! The actual punctured normal part of the same half collar maps to the
SAME original S. Its metric pullback equals the already supplied full-axis
half tensor, with the actual open-subtype differential displayed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPhysicalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceEndpointContracts SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapCoveredCollar SourceActualCapNativeFullMetric SourceActualCapNativeHalfMetric
open SourceActualCapHalfProductMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativePuncturedHalfOpen : TopologicalSpace.Opens (CollarNormalSource x d) :=
  ⟨{q | (q.1.1,q.2) ∈ nativeTubeSourceOpen d.representative},
    (nativeTubeSourceOpen d.representative).isOpen.preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩

def capNativeHalfToCovered (q : capNativePuncturedHalfOpen x d) : CapHalfCoveredSource x d :=
  (⟨(q.val.1.1,q.val.2),q.property⟩,q.val.1.2)

theorem capNativeHalfToCovered_smooth :
    ContMDiff CollarNormalModel HalfCoveredModel ∞ (capNativeHalfToCovered x d) := by
  apply ContMDiff.prodMk
  · apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen d.representative) _).mp
    exact ((contMDiff_fst.comp contMDiff_fst).comp contMDiff_subtype_val).prodMk
      (contMDiff_snd.comp contMDiff_subtype_val)
  · exact (contMDiff_snd.comp contMDiff_fst).comp contMDiff_subtype_val

theorem capNativeHalfToCovered_readout :
    capHalfCoveredInclusion x d ∘ capNativeHalfToCovered x d =
      capNativeHalfReadout x d ∘ (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) := rfl

theorem capNativeHalfToCovered_readout_derivative (q : capNativePuncturedHalfOpen x d)
    (u : TangentSpace CollarNormalModel q) :
    mfderiv HalfCoveredModel CoveredCollarModel (capHalfCoveredInclusion x d)
      (capNativeHalfToCovered x d q)
      (mfderiv CollarNormalModel HalfCoveredModel (capNativeHalfToCovered x d) q u) =
      mfderiv CollarNormalModel CoveredCollarModel (capNativeHalfReadout x d) q.val
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) q u) := by
  have h := congrArg (fun f : capNativePuncturedHalfOpen x d → NativeFullCollarSource =>
    mfderiv CollarNormalModel CoveredCollarModel f q u) (capNativeHalfToCovered_readout x d)
  rw [mfderiv_comp q
      ((capHalfCoveredInclusion_smooth x d _).mdifferentiableAt (by simp))
      ((capNativeHalfToCovered_smooth x d q).mdifferentiableAt (by simp)),
    mfderiv_comp q ((capNativeHalfReadout_smooth x d q.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp))] at h
  exact h

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def capNativeHalfPhysical (q : capNativePuncturedHalfOpen x d) : ASDGeometry.Complement S.completion :=
  capHalfCoveredPhysical x d S (capNativeHalfToCovered x d q)

theorem capNativeHalfPhysical_smooth :
    ContMDiff CollarNormalModel (𝓡 4) ∞ (capNativeHalfPhysical x d S) :=
  (capHalfCoveredPhysical_smooth x d S).comp (capNativeHalfToCovered_smooth x d)

theorem capNativeHalfPhysical_derivative (q : capNativePuncturedHalfOpen x d)
    (u : TangentSpace CollarNormalModel q) :
    mfderiv CollarNormalModel (𝓡 4) (capNativeHalfPhysical x d S) q u =
      mfderiv HalfCoveredModel (𝓡 4) (capHalfCoveredPhysical x d S)
        (capNativeHalfToCovered x d q)
        (mfderiv CollarNormalModel HalfCoveredModel (capNativeHalfToCovered x d) q u) := by
  have h := mfderiv_comp q ((capHalfCoveredPhysical_smooth x d S _).mdifferentiableAt (by simp))
    ((capNativeHalfToCovered_smooth x d q).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
theorem capNativeHalfPhysical_metric (q : capNativePuncturedHalfOpen x d)
    (hq : ‖q.val.2‖ ≤ innerRadius d.representative)
    (u v : TangentSpace CollarNormalModel q) :
    S.metricData.metric.tensor (capNativeHalfPhysical x d S q)
      (mfderiv CollarNormalModel (𝓡 4) (capNativeHalfPhysical x d S) q u)
      (mfderiv CollarNormalModel (𝓡 4) (capNativeHalfPhysical x d S) q v) =
      capNativeHalfTensor x d q.val
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) q u)
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) q v) := by
  rw [capNativeHalfPhysical_derivative,capNativeHalfPhysical_derivative]
  have hm := capHalfCoveredPhysical_metric x d S hS (capNativeHalfToCovered x d q) hq
    (mfderiv CollarNormalModel HalfCoveredModel (capNativeHalfToCovered x d) q u)
    (mfderiv CollarNormalModel HalfCoveredModel (capNativeHalfToCovered x d) q v)
  refine hm.trans ?_
  rw [capNativeHalfToCovered_readout_derivative,capNativeHalfToCovered_readout_derivative]
  rfl

#print axioms capNativeHalfPhysical_metric
end KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPhysicalMetric
