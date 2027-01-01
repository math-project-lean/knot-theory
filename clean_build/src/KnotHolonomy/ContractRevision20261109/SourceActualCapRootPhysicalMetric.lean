import KnotHolonomy.ContractRevision20261109.SourceActualCapHalfPhysicalMetric
import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeRootMetric

/-! The same generated local-root tensor is the exact original S pullback
on its actual punctured open domain. The normal radius is checked at the
actual root coordinate; neither a global root nor a new ambient metric is
introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRootPhysicalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeHalfMetric SourceActualCapNativeRootMetric
open SourceActualCapHalfPhysicalMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRootPhysicalOpen (e : NativeCollarRoot x d) : TopologicalSpace.Opens (CollarNormalSource x d) :=
  ⟨e.source ∩ e ⁻¹' capNativePuncturedHalfOpen x d,
    e.toOpenPartialHomeomorph.isOpen_inter_preimage (capNativePuncturedHalfOpen x d).isOpen⟩

def capRootToHalf (e : NativeCollarRoot x d) (q : capRootPhysicalOpen x d e) :
    capNativePuncturedHalfOpen x d := ⟨e q.val,q.property.2⟩

theorem capRootToHalf_smooth (e : NativeCollarRoot x d) :
    ContMDiff CollarNormalModel CollarNormalModel ∞ (capRootToHalf x d e) := by
  apply (ContMDiff.subtypeVal_comp_iff (capNativePuncturedHalfOpen x d) _).mp
  exact e.contMDiffOn_toFun.comp_contMDiff contMDiff_subtype_val (fun q => q.property.1)

theorem capRootToHalf_readout_derivative (e : NativeCollarRoot x d) (q : capRootPhysicalOpen x d e)
    (u : TangentSpace CollarNormalModel q) :
    mfderiv CollarNormalModel CollarNormalModel
      (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) (capRootToHalf x d e q)
      (mfderiv CollarNormalModel CollarNormalModel (capRootToHalf x d e) q u) =
      mfderiv CollarNormalModel CollarNormalModel e q.val
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) q u) := by
  have he : (Subtype.val : capNativePuncturedHalfOpen x d → CollarNormalSource x d) ∘ capRootToHalf x d e =
      e ∘ (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) := rfl
  have h := congrArg (fun f : capRootPhysicalOpen x d e → CollarNormalSource x d =>
    mfderiv CollarNormalModel CollarNormalModel f q u) he
  have heq := (e.contMDiffOn_toFun q.val q.property.1).contMDiffAt
    (e.open_source.mem_nhds q.property.1)
  rw [mfderiv_comp q
      ((contMDiff_subtype_val (n := ∞) (capRootToHalf x d e q)).mdifferentiableAt (by simp))
      ((capRootToHalf_smooth x d e q).mdifferentiableAt (by simp)),
    mfderiv_comp q (heq.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp))] at h
  exact h

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def capRootPhysical (e : NativeCollarRoot x d) (q : capRootPhysicalOpen x d e) :
    ASDGeometry.Complement S.completion := capNativeHalfPhysical x d S (capRootToHalf x d e q)

theorem capRootPhysical_smooth (e : NativeCollarRoot x d) :
    ContMDiff CollarNormalModel (𝓡 4) ∞ (capRootPhysical x d S e) :=
  (capNativeHalfPhysical_smooth x d S).comp (capRootToHalf_smooth x d e)

theorem capRootPhysical_derivative (e : NativeCollarRoot x d) (q : capRootPhysicalOpen x d e)
    (u : TangentSpace CollarNormalModel q) :
    mfderiv CollarNormalModel (𝓡 4) (capRootPhysical x d S e) q u =
      mfderiv CollarNormalModel (𝓡 4) (capNativeHalfPhysical x d S) (capRootToHalf x d e q)
        (mfderiv CollarNormalModel CollarNormalModel (capRootToHalf x d e) q u) := by
  have h := mfderiv_comp q ((capNativeHalfPhysical_smooth x d S _).mdifferentiableAt (by simp))
    ((capRootToHalf_smooth x d e q).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) h

include hS in
theorem capRootPhysical_metric (e : NativeCollarRoot x d) (q : capRootPhysicalOpen x d e)
    (hq : ‖(e q.val).2‖ ≤ innerRadius d.representative)
    (u v : TangentSpace CollarNormalModel q) :
    S.metricData.metric.tensor (capRootPhysical x d S e q)
      (mfderiv CollarNormalModel (𝓡 4) (capRootPhysical x d S e) q u)
      (mfderiv CollarNormalModel (𝓡 4) (capRootPhysical x d S e) q v) =
      capNativeRootTensor x d e q.val
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) q u)
        (mfderiv CollarNormalModel CollarNormalModel
          (Subtype.val : capRootPhysicalOpen x d e → CollarNormalSource x d) q v) := by
  rw [capRootPhysical_derivative,capRootPhysical_derivative]
  have hm := capNativeHalfPhysical_metric x d S hS (capRootToHalf x d e q) hq
    (mfderiv CollarNormalModel CollarNormalModel (capRootToHalf x d e) q u)
    (mfderiv CollarNormalModel CollarNormalModel (capRootToHalf x d e) q v)
  refine hm.trans ?_
  rw [capRootToHalf_readout_derivative,capRootToHalf_readout_derivative]
  rfl

#print axioms capRootPhysical_smooth
#print axioms capRootPhysical_metric
end KnotHolonomy.ContractRevision20261109.SourceActualCapRootPhysicalMetric
