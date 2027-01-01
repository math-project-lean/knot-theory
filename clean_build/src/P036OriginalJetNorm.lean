import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
import P053E29RawOriginalAllJets

/-! Exact equality of the original physical weighted-jet norm and the
original native inverse-Gram contraction, at every finite order. -/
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
namespace KnotHolonomy.P036OriginalJetNorm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalAllJets
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The physical recursion has exactly the original weighted-jet norm.
The equality follows by applying the old weightedTensor to the equality
with the original packaged jet, so no norm is redefined. -/
theorem jet_weighted_norm_sq {r : ℕ} (T : SmoothTensor S r)
    (weight : ASDGeometry.Complement S.completion → ℝ) (n : ℕ)
    (q : ASDGeometry.Complement S.completion) :
    ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis weight (jet S T n).val q‖ ^ 2 =
    ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis weight T.val n q‖ ^ 2 := by
  letI := S.completion.ambientT2
  have h := congrArg
    (fun Z : NativeSmoothTensorRanks ASDAdjoint.AdjointModel =>
      ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis weight Z.snd.val q‖ ^ 2)
    (jet_eq_original S T n)
  change _ = ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis weight
      (nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
        T.val T.property n).val q‖ ^ 2 at h
  rw [nativeSmoothTensorJet_weighted_eq] at h
  exact h

/-- The revised original measurable coefficient model has the same old
physical norm, as already proved by the original coefficient bridge. -/
theorem revisedJet_weighted_norm_sq {r : ℕ} (T : SmoothTensor S r)
    (weight : ASDGeometry.Complement S.completion → ℝ) (n : ℕ)
    (q : ASDGeometry.Complement S.completion) :
    ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      weight T.val n q‖ ^ 2 =
    ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis weight (jet S T n).val q‖ ^ 2 := by
  letI := S.completion.ambientT2
  rw [ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis S.nativeAdjoint.property.1 weight T.val T.property n q]
  exact (jet_weighted_norm_sq S T weight n q).symm

theorem physical_weightedJet_norm_sq_regular (hS : S.GeometryConditions) {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R) (n : ℕ)
    (q : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S q) :
    ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (physicalTensor S R s) n (originalRegularPoint S q x)‖ ^ 2 =
      nativeOrderedPairing (originalNativeMetric S hS) (Sum.inr q) x
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n (Sum.inr q) x)
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n (Sum.inr q) x) := by
  letI := S.completion.ambientT2
  let z : OriginalNativeOffAxis S (Sum.inr q) :=
    ⟨x,hx,(originalRegularPoint S q x).property⟩
  let T : SmoothTensor S r := ⟨physicalTensor S R s, physicalTensor_smooth S R s⟩
  let J := jet S T n
  let C := orderedCovariantTensorJet (originalNativeConnection S hS) s n (Sum.inr q) x
  have hC : ∀ v : Fin (r+n) → Model 4,
      C v = originalNativeFrameIsometry S (Sum.inr q) z
        (J.val (originalNativePoint S (Sum.inr q) z)
          (fun j => originalNativeTangent S (Sum.inr q) z (v j))) := by
    intro v
    exact (physical_all_jets S hS R s n (Sum.inr q) z v).symm
  have hL : Function.Bijective
      (originalNativeTangent S (Sum.inr q) z).toLinearMap :=
    (regularTangentEquiv S q x hx).bijective
  have hnorm := actualWeightedTensor_norm_sq_of_pullback S.metricData.metric
    (originalNativePoint S (Sum.inr q) z) ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis J.val
    (originalNativeTangent S (Sum.inr q) z).toLinearMap hL
    (originalNativeFrameIsometry S (Sum.inr q) z) C hC
  have hgram : actualTangentPullbackGram S.metricData.metric
      (originalNativePoint S (Sum.inr q) z)
      (originalNativeTangent S (Sum.inr q) z).toLinearMap =
      metricGram (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        ((originalNativeMetric S hS).tensor (Sum.inr q) x) := by
    ext a b
    exact (originalNativeMetricTensor_eq_original S hS (Sum.inr q) z
      ((EuclideanSpace.basisFun (Fin 4) ℝ) a)
      ((EuclideanSpace.basisFun (Fin 4) ℝ) b)).symm
  rw [hgram] at hnorm
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) J.val (originalRegularPoint S q x)‖ ^ 2 =
    nativeOrderedPairing (originalNativeMetric S hS) (Sum.inr q) x C C at hnorm
  exact (revisedJet_weighted_norm_sq S T (fun _ => 1) n (originalRegularPoint S q x)).trans hnorm

/-- Pointwise equality for the literal original target norm, at every order. -/
theorem physical_weightedJet_norm_sq (hS : S.GeometryConditions) {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R) (n : ℕ)
    (q : ASDGeometry.Complement S.completion) :
    ‖ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) (physicalTensor S R s) n q‖ ^ 2 =
      nativeOrderedPairing (originalNativeMetric S hS) (Sum.inr q) (regularCenter S q)
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n
          (Sum.inr q) (regularCenter S q))
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n
          (Sum.inr q) (regularCenter S q)) := by
  have h := physical_weightedJet_norm_sq_regular S hS R s n q
    (regularCenter S q) (regularCenter_mem S q)
  have hp : originalRegularPoint S q (regularCenter S q) = q := originalRegularPoint_self S q
  rw [hp] at h
  exact h

#print axioms jet_weighted_norm_sq
#print axioms revisedJet_weighted_norm_sq
#print axioms physical_weightedJet_norm_sq
end KnotHolonomy.P036OriginalJetNorm
