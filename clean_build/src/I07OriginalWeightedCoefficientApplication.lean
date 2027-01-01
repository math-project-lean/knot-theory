import I07OriginalLocalCoefficientApplication
import I07OriginalProjectionWeightApplication

/-! Separate application to the ORIGINAL weighted physical formal adjoint.
All atlas/colour/connection/metric/Hodge/weight arguments are actual original-S
producers. The same supplied I06 frames and their distinct ranks are retained.
Only the original frame binding and its finite readout-column regularity are
not manufactured here. The physical readback is on the exact OffAxisSource;
the full-axis native coefficient and original jet identities are separate.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalWeightedCoefficientApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport
open I07OriginalLocalAtlas I07SameTargetFrameInverse
open I07OriginalCoverTransportReadback I07OriginalActualAdjointApplication
open I07OriginalLocalCoefficientApplication I07OriginalProjectionWeightApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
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
local notation "w" => I07OriginalLocalWeight.originalWeight S hphi s

/-- Same-I06 coefficients for the original weighted formal adjoint, conditional
only on the specified original frame's column regularity and the natural smooth
input/readback data. No operator or geometric identification is assumed. -/
theorem original_weighted_adjoint_coefficients_of_columns
    (q₀ : ASDGeometry.Complement S.completion)
    (f0 : CovariantTensor S.bundle 0) (F : CovariantTensor S.bundle 2)
    (i : (atlas S s).Chart)
    (u : (atlas S s).Model → EuclideanSpace ℝ (Fin (nt i)))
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
      differential (I07NativeI06Coefficients.leading D w i)
        (I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS) w i) u z.val := by
  have hp := actualProjectionWeightedContraction_physical_readback S hS s hphi q₀ f0 F
    (fun y => I07I06FibreMaps.targetInverse D i y (u y))
    hf hU hflift hFlift hf0 hF i z
  have hc := original_weighted_contraction_coefficients_of_columns
    S s hS hphi ns nt sourceFrame targetFrame i u
    (⟨z.val,z.property.1⟩ : (atlas S s).domain i) hcolumns hu
  exact (congrArg (I07I06FibreMaps.source D i z.val) hp).symm.trans hc

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalWeightedCoefficientApplication
