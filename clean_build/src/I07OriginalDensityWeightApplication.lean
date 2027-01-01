import I07OriginalDensityWeightZeroOrder
import I07OriginalDensityLogDerivative

set_option maxHeartbeats 8000000

/-! Separate actual original-S application. Both coordinate ranks stay
independent. The original inverse target frame, original density and original
weight all contribute to C0. Only the still-missing same-frame readout-column
regularity premise remains explicit. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open scoped ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDensityWeightApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeChartLocalization I07FirstOrderTransport
open I07OriginalLocalAtlas I07SameTargetFrameInverse
open I07OriginalLocalCoefficientApplication I07OriginalDensityWeightZeroOrder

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
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

local instance originalBaseT2 : T2Space (Base S s) := by
  let := S.completion.ambientT2
  infer_instance

local notation "D" => actualI06 S s hS ns nt sourceFrame targetFrame
local notation "rho" => nativeDensity S s
local notation "phi" => I07OriginalCoverWeight.weight S hphi s

def densityWeightZeroOrder (i : (atlas S s).Chart) (x : (atlas S s).Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  bareZeroOrder S s hS ns nt sourceFrame targetFrame i x -
    (∑ j : Fin (atlas S s).dimension, ((1 / 2 : ℝ) * (rho x)⁻¹ * coordinateDerivative rho j x) •
      bareLeading S s hS ns nt sourceFrame targetFrame i j x) -
    ∑ j : Fin (atlas S s).dimension, ((phi x)⁻¹ * coordinateDerivative phi j x) •
      bareLeading S s hS ns nt sourceFrame targetFrame i j x

theorem original_zeroOrder_log_formula
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val) :
    I07NativeI06Coefficients.zeroOrder D (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i x.val =
      densityWeightZeroOrder S s hS ns nt sourceFrame targetFrame hphi i x.val := by
  have hlog (j : Fin (atlas S s).dimension) :
      (nativeSigma S s x.val)⁻¹ * coordinateDerivative (nativeSigma S s) j x.val =
        (1 / 2 : ℝ) * (rho x.val)⁻¹ * coordinateDerivative rho j x.val :=
    I07OriginalDensityLogDerivative.sqrtDensity_log_derivative S hS s j x.val
  unfold densityWeightZeroOrder
  rw [original_zeroOrder_of_columns S s hS ns nt sourceFrame targetFrame hphi i x hcolumns]
  simp_rw [hlog]

theorem original_leading_same_frames
    (i : (atlas S s).Chart) (j : Fin (atlas S s).dimension) (x : (atlas S s).domain i) :
    I07NativeI06Coefficients.leading D (I07OriginalLocalWeight.originalWeight S hphi s) i j x.val =
      ((D).sourceFrame i x).toContinuousLinearMap.comp
        ((I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
          (I07OriginalLocalMetric.metric S s hS) i j x.val).comp
            (frameInverseAt D i x)) := by
  rw [original_leading_eq_bare S s hS ns nt sourceFrame targetFrame hphi]
  unfold bareLeading I07FirstOrderTransport.leading
  rw [bareSource_on_chart, bareTargetInverse_on_chart]

/-- Full derivative of the same bare inverse target map remains visible. -/
theorem densityWeightZeroOrder_readback
    (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    densityWeightZeroOrder S s hS ns nt sourceFrame targetFrame hphi i x.val =
      ((D).sourceFrame i x).toContinuousLinearMap.comp
        ((I07NativeCovariantCoefficients.lower (I07OriginalLocalAdjoint.adjoint S s)
          (referenceConnection S s hS) (I07OriginalLocalMetric.metric S s hS) i x.val).comp
            (frameInverseAt D i x) +
          ∑ j : Fin (atlas S s).dimension,
            (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
              (I07OriginalLocalMetric.metric S s hS) i j x.val).comp
                (fderiv ℝ (bareTargetInverse S s hS ns nt sourceFrame targetFrame i)
                  x.val (EuclideanSpace.single j 1))) -
      (∑ j : Fin (atlas S s).dimension, ((1 / 2 : ℝ) * (rho x.val)⁻¹ * coordinateDerivative rho j x.val) •
        bareLeading S s hS ns nt sourceFrame targetFrame i j x.val) -
      ∑ j : Fin (atlas S s).dimension, ((phi x.val)⁻¹ * coordinateDerivative phi j x.val) •
        bareLeading S s hS ns nt sourceFrame targetFrame i j x.val := by
  unfold densityWeightZeroOrder
  rw [bareZeroOrder_readback]

theorem original_weighted_contraction_expanded_of_columns
    (i : (atlas S s).Chart) (u : (atlas S s).Model → I07I06FibreMaps.TargetCoordinates D i)
    (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val)
    (hu : DifferentiableAt ℝ u x.val) :
    I07NativeI06Coefficients.localizedNativeContraction D (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i u x.val =
      (∑ j : Fin (atlas S s).dimension, bareLeading S s hS ns nt sourceFrame targetFrame i j x.val
        (coordinateDerivative u j x.val)) +
      densityWeightZeroOrder S s hS ns nt sourceFrame targetFrame hphi i x.val (u x.val) := by
  rw [original_weighted_contraction_coefficients_of_columns
    S s hS hphi ns nt sourceFrame targetFrame i u x hcolumns hu]
  unfold differential
  rw [original_zeroOrder_log_formula S s hS ns nt sourceFrame targetFrame hphi i x hcolumns]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [original_leading_eq_bare S s hS ns nt sourceFrame targetFrame hphi]

/-- The rectangular matrix uses the same independent source and target indices. -/
theorem original_zeroOrderMatrix_log_formula
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val)
    (a : Fin (ns i)) (b : Fin (nt i)) :
    I07NativeI06Coefficients.zeroOrderMatrix D (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i x.val a b =
      densityWeightZeroOrder S s hS ns nt sourceFrame targetFrame hphi i x.val
        (EuclideanSpace.single b 1) a := by
  unfold I07NativeI06Coefficients.zeroOrderMatrix
  rw [original_zeroOrder_log_formula S s hS ns nt sourceFrame targetFrame hphi i x hcolumns]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDensityWeightApplication
