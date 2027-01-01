import I07OriginalAdjointContraction
import I07OriginalLocalReadback

/-! Actual normal-cover readback of the original reference formal adjoint.
The atlas, connection, colour fibre and tangent transport are the literal
original producers. The remaining metric premise is only its Gram readback,
to be supplied by the independently constructed original metric producer. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalNativeAdjointReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverMetricGram
open I07OriginalLocalAtlas I07OriginalLocalReadback I07OriginalCoverTransportReadback
open I07OriginalAdjointContraction I07NativeCovariantCoefficients NativeFiniteJets
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- CP5's native contraction, in the exact original local atlas, equals the
transport of the original physical reference adjoint tensor. The two input
lift equations identify actual tensors and are not an operator assumption. -/
theorem nativeContraction_physical_readback
    (B : NativeAdjointData (atlas S s) (fun _ => AdjointModel))
    (g : NativeMetricData (atlas S s))
    (q₀ : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (u : Model 4 → RawTarget 4 AdjointModel)
    (hf : ContDiffOn ℝ ∞ (fun y => scalarTensor (u y)) ((atlas S s).domain ()))
    (hU : ContDiffOn ℝ ∞ (fun y => formTensor (u y)) ((atlas S s).domain ()))
    (hflift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      scalarTensor (u z.val) = coverTensorReadout S s f0 z)
    (hFlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      formTensor (u z.val) = coverTensorReadout S s F z)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel f0)
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel F)
    (i : (atlas S s).Chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hgram : metricGram (EuclideanSpace.basisFun (Fin (atlas S s).dimension) ℝ).toBasis
      (g.tensor i z.val) =
      actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    nativeContraction B (referenceConnection S s hS) g i u z.val =
      coverTensorReadout S s
        (intrinsicContraction S
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0)
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F hF)) z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have h0 : orderedCovariantTensor (referenceConnection S s hS) i
      (fun y => scalarTensor (u y)) z.val =
      coverTensorReadout S s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val f0 hf0) z := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact localCovariant_physical_readback S hS s q₀ f0 _ hf hflift hf0 i z v
  have h2 : orderedCovariantTensor (referenceConnection S s hS) i
      (fun y => formTensor (u y)) z.val =
      coverTensorReadout S s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val F hF) z := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact localCovariant_physical_readback S hS s q₀ F _ hU hFlift hF i z v
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [nativeContraction, h0, h2, sub_apply, neg_apply]
  rw [nativeContractFirstTwo_in_coordinates (atlas S s) g i z.val z.property.1,
    hgram]
  exact (intrinsicContraction_cover_coordinates S hS s _ _ z v).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalNativeAdjointReadback
