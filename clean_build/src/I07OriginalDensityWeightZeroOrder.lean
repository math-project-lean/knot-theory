import I07OriginalDensityFrameMaps

set_option maxHeartbeats 8000000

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDensityWeightZeroOrder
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

local instance originalWeightBaseT2 : T2Space (Base S s) := by
  let := S.completion.ambientT2
  infer_instance

local notation "D" => actualI06 S s hS ns nt sourceFrame targetFrame
local notation "rho" => nativeDensity S s
local notation "sigma" => nativeSigma S s

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

theorem originalWeight_coordinateDerivative (i : (atlas S s).Chart)
    (x : (atlas S s).domain i) (j : Fin (atlas S s).dimension) :
    coordinateDerivative
      (I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i)
      j x.val = coordinateDerivative (I07OriginalCoverWeight.weight S hphi s) j x.val := by
  unfold coordinateDerivative
  rw [I07OriginalLocalWeight.weightOnChart_fderiv S hphi s i x.val x.property]
  rfl

theorem original_leading_eq_bare (i : (atlas S s).Chart) (j : Fin (atlas S s).dimension) (x : (atlas S s).Model) :
    I07NativeI06Coefficients.leading D (I07OriginalLocalWeight.originalWeight S hphi s) i j x =
      bareLeading S s hS ns nt sourceFrame targetFrame i j x := by
  have h := density_weight_leading_eq
    (I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i)
    rho (bareSource S s hS ns nt sourceFrame targetFrame i)
    (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
      (I07OriginalLocalMetric.metric S s hS) i)
    (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) j x
    (I07OriginalLocalWeight.weightOnChart_ne_zero S hphi s i x)
    (I07OriginalCoverDensity.density_positive S s x)
  rw [source_density_factorization, target_density_factorization] at h
  exact h

/-- Same original data, same supplied frames, and all three lower-term parts. -/
theorem original_zeroOrder_of_columns
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val) :
    I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i x.val =
      bareZeroOrder S s hS ns nt sourceFrame targetFrame i x.val -
        (∑ j : Fin (atlas S s).dimension, ((sigma x.val)⁻¹ * coordinateDerivative sigma j x.val) •
          bareLeading S s hS ns nt sourceFrame targetFrame i j x.val) -
        ∑ j : Fin (atlas S s).dimension, ((I07OriginalCoverWeight.weight S hphi s x.val)⁻¹ *
          coordinateDerivative (I07OriginalCoverWeight.weight S hphi s) j x.val) •
            bareLeading S s hS ns nt sourceFrame targetFrame i j x.val := by
  have h := density_weight_zeroOrder_eq
    (I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i)
    rho (bareSource S s hS ns nt sourceFrame targetFrame i)
    (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
      (I07OriginalLocalMetric.metric S s hS) i)
    (I07NativeCovariantCoefficients.lower (I07OriginalLocalAdjoint.adjoint S s)
      (referenceConnection S s hS) (I07OriginalLocalMetric.metric S s hS) i)
    (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) x.val
    (I07OriginalLocalWeight.weightOnChart_differentiableAt S hphi s i x.val x.property)
    (I07OriginalLocalWeight.weightOnChart_ne_zero S hphi s i x.val)
    (I07OriginalCoverDensity.sqrtDensity_differentiableAt S hS s x.val)
    (I07OriginalCoverDensity.density_positive S s x.val)
    (bareTargetInverse_differentiable_of_columns S s hS ns nt sourceFrame targetFrame i x hcolumns)
  rw [source_density_factorization, target_density_factorization] at h
  change I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i x.val =
    bareZeroOrder S s hS ns nt sourceFrame targetFrame i x.val -
      (∑ j : Fin (atlas S s).dimension, ((sigma x.val)⁻¹ * coordinateDerivative sigma j x.val) •
        bareLeading S s hS ns nt sourceFrame targetFrame i j x.val) -
      ∑ j : Fin (atlas S s).dimension,
        ((I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i x.val)⁻¹ *
          coordinateDerivative
            (I07NativeI06Coefficients.weightOnChart (I07OriginalLocalWeight.originalWeight S hphi s) i)
            j x.val) • bareLeading S s hS ns nt sourceFrame targetFrame i j x.val at h
  simp_rw [originalWeight_coordinateDerivative] at h
  simpa only [I07NativeI06Coefficients.weightOnChart,
    I07OriginalLocalWeight.weight_projection S hphi s i x.val x.property] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDensityWeightZeroOrder
