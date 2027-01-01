import P053E29RawOriginalNativePhysicalCore
import P053E29RawOriginalNativeReadTransport

/-! Full-native reading of an original smooth orbifold tensor. The full
normal lifts are the original OrbifoldSmoothTensor witnesses, and the
regular lifts are reconstructed from its literal preferred coefficients. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) {r : ℕ}
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle

def originalRegularTensorField (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (x : Model 4) :
    NativeOrdered 4 r ASDAdjoint.AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin r → Fin 4 =>
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q
      ⟨(extChartAt (𝓡 4) q).symm x,
        T ((extChartAt (𝓡 4) q).symm x) (fun j => chartFrame q x (index j))⟩).2)

theorem originalRegularTensorField_smooth
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (originalRegularTensorField S T q) (originalRegularDomain S q) := by
  apply actualModelTensorFromCoefficients_contDiffOn
  intro index
  simpa [originalRegularDomain, originalRegularFrameBase, extChartAt] using hT q index

theorem originalRegularTensorField_read
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (q : ASDGeometry.Complement S.completion) (x : Model 4)
    (hx : x ∈ originalRegularDomain S q) (v : Fin r → Model 4) :
    originalRegularTensorField S T q x v =
      nativeRead S T (Sum.inr q) ⟨x,hx,(originalRegularPoint S q x).property⟩ v := by
  let z : OriginalNativeOffAxis S (Sum.inr q) :=
    ⟨x,hx,(originalRegularPoint S q x).property⟩
  let U : NativeOrdered 4 r ASDAdjoint.AdjointModel :=
    (originalNativeFrame S (Sum.inr q) z).toContinuousLinearMap.compContinuousMultilinearMap
      ((T (originalNativePoint S (Sum.inr q) z)).compContinuousLinearMap
        (fun _ => originalNativeTangent S (Sum.inr q) z))
  have heq : originalRegularTensorField S T q x = U := by
    apply actualModelTensor_ext_basis
    intro index
    rw [originalRegularTensorField, actualModelTensorFromCoefficients_basis]
    rfl
  exact congrArg (fun W => W v) heq

/-- The original normal witness is reused literally on each full normal
chart. The second branch uses exactly the original regular coefficients. -/
def originalTensorNativeUncut (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T) :
    ∀ i : OriginalNativeChart S, Model 4 → NativeOrdered 4 r (OriginalNativeColour S i)
  | Sum.inl p => (hOrb p).choose
  | Sum.inr q => originalRegularTensorField S T q

theorem originalTensorNativeUncut_smooth
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (originalTensorNativeUncut S T hOrb i) ((originalNativeAtlas S).domain i) := by
  cases i with
  | inl p => exact (hOrb p).choose_spec.1
  | inr q => exact originalRegularTensorField_smooth S T hT q

theorem originalTensorNativeUncut_read
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas r T)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    originalTensorNativeUncut S T hOrb i z.val v = nativeRead S T i z v := by
  cases i with
  | inl p => exact (hOrb p).choose_spec.2.1 ⟨z.val,z.property⟩ v
  | inr q => exact originalRegularTensorField_read S T q z.val z.property.1 v

#print axioms originalRegularTensorField_smooth
#print axioms originalRegularTensorField_read
#print axioms originalTensorNativeUncut_smooth
#print axioms originalTensorNativeUncut_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
