import I07OriginalLocalCoefficientApplication
import I07AbstractScalarFrameRegularity

/-! The complete CP5 zero-order coefficient on the literal original chart.
The source and target frames are exactly the supplied accepted-I06 frames.
Only their actual density factors are separated. The inverse-frame derivative,
the original sqrt-density derivative, and the original S.weight derivative
all remain in the final formula. The readout-column premise is explicit. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open scoped ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalBareTargetRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeChartLocalization I07FirstOrderTransport
open I07OriginalLocalAtlas I07SameTargetFrameInverse
open I07OriginalLocalCoefficientApplication

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions)
  (ns nt : (atlas S s).Chart → ℕ)
  (sourceFrame : ∀ i, ∀ _x : (atlas S s).domain i,
    NativeOrdered 4 1 AdjointModel ≃L[ℝ] EuclideanSpace ℝ (Fin (ns i)))
  (targetFrame : ∀ i, ∀ x : (atlas S s).domain i,
    genuineTargetFibre (I07OriginalLocalHodge.hodge S s hS)
      (I07OriginalLocalMetric.metric S s hS) (I07OriginalLocalAdjoint.adjoint S s) i x
      ≃L[ℝ] EuclideanSpace ℝ (Fin (nt i)))

local instance originalBaseT2 : T2Space (Base S s) := by
  let := S.completion.ambientT2
  infer_instance

local notation "D" => actualI06 S s hS ns nt sourceFrame targetFrame

/-- The original sqrt-density times the same I06 inverse is differentiable.
The only frame regularity premise is the actual finite readout columns. -/
theorem density_stripped_targetInverse_differentiable_of_columns
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val) :
    DifferentiableAt ℝ (fun y : (atlas S s).Model =>
      I07OriginalCoverDensity.sqrtDensity S s y • I07I06FibreMaps.targetInverse D i y) x.val := by
  exact I07AbstractScalarFrameRegularity.scalar_clm_point_differentiableAt
    (d := (atlas S s).dimension)
    (F := I07I06FibreMaps.TargetCoordinates D i)
    (G := I07I06FibreMaps.RawTarget (A := atlas S s) (V := fun _ => AdjointModel) i)
    (I07OriginalCoverDensity.sqrtDensity S s) (I07I06FibreMaps.targetInverse D i) x.val
    (I07OriginalCoverDensity.sqrtDensity_differentiableAt S hS s x.val)
    (same_target_inverse_differentiable_of_columns S s hS ns nt sourceFrame targetFrame
      i x hcolumns)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalBareTargetRegularity
