import P053NativeAlternatingCoreFromOrdered
import P053FlatLowDegreeCore

/-! The existing normalized alternating projection identifies the original
ordered and alternating compact cores in degrees zero and one, for the
actual given signed native coefficient transports. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeTargetJets
namespace P053.N12NativeLowDegreeCore
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ)
  (Ro : NativeOrderedTensorData A V B q) (Ra : NativeAlternatingTensorData A V B q)
  (hq : q ≤ 1)
local notation "OC" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) Ro.toNativeLinearTransport
local notation "AC" => NativeCompactCore.Core A
  (fun i => NativeAlternating A.dimension q (V i)) Ra.toNativeLinearTransport

include hq in
theorem alternating (s : OC) (i : A.Chart) (z : A.Model) (_hz : z ∈ A.domain i) :
    ∃ t : NativeAlternating A.dimension q (V i),
      t.toContinuousMultilinearMap = s.val i z := by
  refine ⟨AlternatingPullbackSmooth.projection q (s.val i z), ?_⟩
  apply ContinuousMultilinearMap.ext
  exact FlatLowDegree.projection_apply q hq (s.val i z)

def toAlternating : OC →ₗ[ℝ] AC :=
  NativeAlternatingCoreFromOrdered.core A V B q Ro Ra (LinearMap.id : OC →ₗ[ℝ] OC)
    (alternating A V B q Ro hq)

theorem readback (s : OC) (i : A.Chart) (z : A.Model) :
    ((toAlternating A V B q Ro Ra hq s).val i z).toContinuousMultilinearMap = s.val i z :=
  NativeAlternatingCoreFromOrdered.core_readback A V B q Ro Ra (LinearMap.id : OC →ₗ[ℝ] OC)
    (alternating A V B q Ro hq) s i z

def equivalence : OC ≃ₗ[ℝ] AC where
  __ := toAlternating A V B q Ro Ra hq
  invFun := alternatingCoreToOrdered Ra Ro
  left_inv s := by
    apply NativeCompactCore.ext
    intro i z
    exact readback A V B q Ro Ra hq s i z
  right_inv s := by
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (fun t : NativeOrdered A.dimension q (V i) => t v)
      (readback A V B q Ro Ra hq (alternatingCoreToOrdered Ra Ro s) i z)

#print axioms equivalence
#print axioms readback
end P053.N12NativeLowDegreeCore
