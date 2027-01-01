import I07OriginalWeightedCoefficientApplication
import I07OriginalDensityWeightApplication

set_option maxHeartbeats 8000000

/-! Separate application of the unfolded coefficient formula to the ORIGINAL
weighted physical formal adjoint. All geometry and the weight are the actual
original-S producers. The source and target frames remain exactly the supplied
I06 frames, with independent coordinate ranks. The finite readout-column
regularity hypothesis is explicit: this file does not manufacture the missing
binding or smoothness of the originally intended target frame. The weight
hypothesis is the ORIGINAL named regular-weight condition, with S.delta. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalPhysicalDensityWeightApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport
open I07OriginalLocalAtlas I07SameTargetFrameInverse
open I07OriginalCoverTransportReadback I07OriginalActualAdjointApplication
open I07OriginalLocalCoefficientApplication I07OriginalWeightedCoefficientApplication
open I07OriginalDensityWeightZeroOrder I07OriginalDensityWeightApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S reducible)
  (ns nt : (atlas S s).Chart → ℕ)
  (sourceFrame : ∀ i, ∀ _x : (atlas S s).domain i,
    NativeOrdered 4 1 AdjointModel ≃L[ℝ] EuclideanSpace ℝ (Fin (ns i)))
  (targetFrame : ∀ i, ∀ x : (atlas S s).domain i,
    genuineTargetFibre (I07OriginalLocalHodge.hodge S s hS)
      (I07OriginalLocalMetric.metric S s hS) (I07OriginalLocalAdjoint.adjoint S s) i x
      ≃L[ℝ] EuclideanSpace ℝ (Fin (nt i)))

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

local notation "D" => actualI06 S s hS ns nt sourceFrame targetFrame

/-- Physical original weighted adjoint in the same supplied I06 frames, with
the inverse-frame derivative and both original density/weight logarithmic
derivatives retained in `densityWeightZeroOrder`. -/
theorem original_weighted_adjoint_expanded_of_columns
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (i : (atlas S s).Chart)
    (u : (atlas S s).Model → I07I06FibreMaps.TargetCoordinates D i)
    (hf : ContDiffOn ℝ ∞
      (fun y => I07NativeCovariantCoefficients.scalarTensor
        (I07I06FibreMaps.targetInverse D i y (u y))) ((atlas S s).domain ()))
    (hU : ContDiffOn ℝ ∞
      (fun y => I07NativeCovariantCoefficients.formTensor
        (I07I06FibreMaps.targetInverse D i y (u y))) ((atlas S s).domain ()))
    (hflift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      I07NativeCovariantCoefficients.scalarTensor
        (I07I06FibreMaps.targetInverse D i z.val (u z.val)) =
          coverTensorReadout S s f0 z)
    (hFlift : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      I07NativeCovariantCoefficients.formTensor
        (I07I06FibreMaps.targetInverse D i z.val (u z.val)) =
          coverTensorReadout S s F z)
    (hf0 : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • f0 x))
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun x => (S.weight x)⁻¹ • F x))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i ⟨z.val,z.property.1⟩ y (coordinateVector (nt i) j)) z.val)
    (hu : DifferentiableAt ℝ u z.val) :
    I07I06FibreMaps.source D i z.val
      (coverTensorReadout S s (originalWeightedAdjointTensor S f0 F hf0 hF) z) =
      (∑ j : Fin (atlas S s).dimension,
        bareLeading S s hS ns nt sourceFrame targetFrame i j z.val
          (coordinateDerivative u j z.val)) +
      densityWeightZeroOrder S s hS ns nt sourceFrame targetFrame hphi i z.val (u z.val) := by
  rw [original_weighted_adjoint_coefficients_of_columns
    S s hS (delta := S.delta) hphi ns nt sourceFrame targetFrame
    (coverPoint nu (S.atlas.charts s).chart z) f0 F i u
    hf hU hflift hFlift hf0 hF z hcolumns hu]
  unfold differential
  rw [original_zeroOrder_log_formula S s hS ns nt sourceFrame targetFrame hphi
    i (⟨z.val,z.property.1⟩ : (atlas S s).domain i) hcolumns]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [original_leading_eq_bare S s hS ns nt sourceFrame targetFrame hphi]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalPhysicalDensityWeightApplication
