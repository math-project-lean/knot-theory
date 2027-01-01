import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetShift
import P053E29RawOriginalJetRecursion

/-! All original physical covariant jets read as the full-native I02 jets.
The recursion is the original covariant derivative, with its original
reference connection and its original Levi-Civita correction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalAllJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalJetRecursion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

abbrev SmoothTensor (r : ℕ) :=
  { T : ASDAdjoint.CovariantTensor S.bundle r //
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T }

def step {r : ℕ} (T : SmoothTensor S r) : SmoothTensor S (r+1) := by
  letI := S.completion.ambientT2
  exact ⟨nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val T.val T.property,
    nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T.val T.property⟩

/-- The old physical iteration, with the arithmetically identical rank `r+n`. -/
def jet {r : ℕ} (T : SmoothTensor S r) : (n : ℕ) → SmoothTensor S (r+n)
  | 0 => T
  | n+1 => step S (jet T n)

@[simp] theorem jet_zero {r : ℕ} (T : SmoothTensor S r) : jet S T 0 = T := rfl
@[simp] theorem jet_succ {r : ℕ} (T : SmoothTensor S r) (n : ℕ) :
    jet S T (n+1) = step S (jet S T n) := rfl

theorem jet_rank_iteration {r : ℕ} (T : SmoothTensor S r) (n : ℕ) :
    (Sigma.mk (r+n) (jet S T n) : NativeSmoothTensorRanks ASDAdjoint.AdjointModel) =
      (nativeSmoothTensorRankStep ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1)^[n]
          ⟨r,T⟩ := by
  letI := S.completion.ambientT2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Equality with the original packaged physical jet, including its rank.
This equality uses the original producer, not a new jet axiom. -/
theorem jet_eq_original {r : ℕ} (T : SmoothTensor S r) (n : ℕ) :
    (Sigma.mk (r+n) (jet S T n) : NativeSmoothTensorRanks ASDAdjoint.AdjointModel) =
      ⟨CovariantSobolev.tensorRank r n,
        nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
          T.val T.property n⟩ := by
  letI := S.completion.ambientT2
  exact (jet_rank_iteration S T n).trans
    (nativeSmoothTensorJet_rank_iteration ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T.val T.property n).symm

/-- Every finite old physical jet has the exact full-native I02 readback,
on all off-axis points of every original normal or regular chart. -/
theorem physical_all_jets (hS : S.GeometryConditions) {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R)
    (n : ℕ) (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (v : Fin (r+n) → Model 4) :
    nativeRead S (jet S ⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ n).val i z v =
      orderedCovariantTensorJet (originalNativeConnection S hS) s n i z.val v := by
  letI := S.completion.ambientT2
  induction n generalizing i with
  | zero => exact physicalTensor_nativeRead S R s i z v
  | succ n ih =>
    apply nativeRead_eq_of_center_eq S
      (jet S ⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ (n+1)).val
      (orderedCovariantTensorJet (originalNativeConnection S hS) s (n+1))
    · exact orderedJets_follow_actual_first_arrow (originalNativeAdjoint S)
        (originalNativeConnection S hS)
        (originalNativeConnection_colour_smooth S hS)
        (originalNativeConnection_tangent_smooth S hS)
        (originalNativeConnection_firstArrow S hS) s (n+1)
    · intro q w
      exact physical_step_regular S hS
        (jet S ⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ n).val
        (jet S ⟨physicalTensor S R s, physicalTensor_smooth S R s⟩ n).property q
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n (Sum.inr q))
        (orderedCovariantTensorJet_smooth (originalNativeConnection S hS) s
          (originalNativeConnection_colour_smooth S hS)
          (originalNativeConnection_tangent_smooth S hS) n (Sum.inr q))
        (fun y hy w => ih (Sum.inr q) ⟨y,hy,(originalRegularPoint S q y).property⟩ w)
        (regularCenter S q) (regularCenter_mem S q) w

#print axioms jet_eq_original
#print axioms physical_all_jets
end KnotHolonomy.P036OriginalAllJets
