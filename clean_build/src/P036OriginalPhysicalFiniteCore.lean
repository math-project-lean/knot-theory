import P036OriginalCoreJetNorm
import P036OriginalJetMeasurability
import KnotHolonomy.ContractRevision20261021.DomainSubmodules

/-! Production of the literal original finite-norm orbifold core from the
full-native compact core, together with the unchanged original jetMap norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalJetMeasurability
open KnotHolonomy.P036OriginalJetIntegrability
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

variable {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (m : ℕ) (s : OriginalCore S r R)

def physicalCore : ContractRevision20261021.ASDDomains.OrbifoldCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint r m :=
  ⟨⟨physicalTensor S R s, physicalTensor_smooth S R s, fun j =>
    (memLp_two_iff_integrable_sq_norm
      (physical_weightedJet_aestronglyMeasurable S hS R s j.val)).mpr
        (physical_weightedJet_sq_integrable S hS R s j.val)⟩,
      physicalTensor_orbifold_smooth S R s⟩

@[simp] theorem physicalCore_value :
    (physicalCore S hS R m s).val.val = physicalTensor S R s := rfl

/-- The unchanged old jetMap realizes exactly the original ordered form. -/
theorem physicalJetMap_norm_sq :
    ‖ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint r m
      (physicalCore S hS R m s)‖ ^ 2 =
      (orderedForm S hS m r R).inner s s := by
  exact (P036OriginalCoreJetNorm.originalJetMap_norm_sq S r m
    (physicalCore S hS R m s)).trans (finite_energy_integral S hS R s m)

theorem physicalCore_add (t : OriginalCore S r R) :
    physicalCore S hS R m (s+t) =
      revisedOrbifoldCoreAdd S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r m
        (physicalCore S hS R m s) (physicalCore S hS R m t) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [revisedOrbifoldCoreAdd_value]
  exact (physicalTensorLinear S R).map_add s t

theorem physicalCore_smul (c : ℝ) (t : OriginalCore S r R) :
    physicalCore S hS R m (c • t) =
      revisedOrbifoldCoreSmul S.bundle S.atlas S.adjoint S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r m c (physicalCore S hS R m t) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [revisedOrbifoldCoreSmul_value]
  exact (physicalTensorLinear S R).map_smul c t

/-- The actual old jetMap of the actual physical core is linear. The
algebra is the original core algebra, with unchanged physical values. -/
def physicalJetMapLinear : OriginalCore S r R →ₗ[ℝ]
    ContractRevision20261021.ASDDomains.JetSpace S.measure r m where
  toFun t := ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint r m
    (physicalCore S hS R m t)
  map_add' t u := by
    rw [physicalCore_add]
    exact revisedJetMap_add S.bundle S.atlas S.adjoint S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r m
      (physicalCore S hS R m t) (physicalCore S hS R m u)
  map_smul' c t := by
    rw [physicalCore_smul]
    exact revisedJetMap_smul S.bundle S.atlas S.adjoint S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint r m c (physicalCore S hS R m t)

@[simp] theorem physicalJetMapLinear_apply :
    physicalJetMapLinear S hS R m s =
      ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint r m
        (physicalCore S hS R m s) := rfl

theorem physicalJetMapLinear_norm_sq :
    ‖physicalJetMapLinear S hS R m s‖ ^ 2 =
      (orderedForm S hS m r R).inner s s := physicalJetMap_norm_sq S hS R m s

#print axioms physicalCore
#print axioms physicalJetMap_norm_sq
#print axioms physicalJetMapLinear
#print axioms physicalJetMapLinear_norm_sq
end KnotHolonomy.P036OriginalPhysicalFiniteCore
