import I07OriginalBareTargetRegularity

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

local instance originalBaseT2 : T2Space (Base S s) := by
  let := S.completion.ambientT2
  infer_instance

local notation "D" => actualI06 S s hS ns nt sourceFrame targetFrame
abbrev nativeDensity : (atlas S s).Model → ℝ := I07OriginalCoverDensity.density S s
abbrev nativeSigma : (atlas S s).Model → ℝ := I07OriginalCoverDensity.sqrtDensity S s

local notation "rho" => nativeDensity S s
local notation "sigma" => nativeSigma S s

/-- Removing only the original sqrt-density from the same source map. -/
def bareSource (i : (atlas S s).Chart) (x : (atlas S s).Model) :
    NativeOrdered (atlas S s).dimension 1 AdjointModel →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  (sigma x)⁻¹ • I07I06FibreMaps.source D i x

/-- Removing only the inverse original sqrt-density from the same inverse. -/
def bareTargetInverse (i : (atlas S s).Chart) (x : (atlas S s).Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ]
      I07I06FibreMaps.RawTarget (A := atlas S s) (V := fun _ => AdjointModel) i :=
  sigma x • I07I06FibreMaps.targetInverse D i x

theorem source_density_factorization (i : (atlas S s).Chart) :
    weightedOutput (densityFactor rho)
      (bareSource S s hS ns nt sourceFrame targetFrame i) =
      I07I06FibreMaps.source D i := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change sigma x • ((sigma x)⁻¹ • I07I06FibreMaps.source D i x v) = _
  rw [smul_smul, mul_inv_cancel₀
    (I07OriginalCoverDensity.sqrtDensity_positive S s x).ne', one_smul]

theorem target_density_factorization (i : (atlas S s).Chart) :
    weightedInverseInput (densityFactor rho)
      (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) =
      I07I06FibreMaps.targetInverse D i := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change (sigma x)⁻¹ • (sigma x • I07I06FibreMaps.targetInverse D i x v) = _
  rw [smul_smul, inv_mul_cancel₀
    (I07OriginalCoverDensity.sqrtDensity_positive S s x).ne', one_smul]

theorem bareSource_on_chart (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    bareSource S s hS ns nt sourceFrame targetFrame i x.val =
      ((D).sourceFrame i x).toContinuousLinearMap := by
  unfold bareSource
  rw [I07I06FibreMaps.source_on_chart D i x]
  apply ContinuousLinearMap.ext
  intro v
  change (sigma x.val)⁻¹ •
    (Real.sqrt (NativeChartWeakJets.nativeMetricDensity (I07OriginalLocalMetric.metric S s hS) i x.val) •
      (D).sourceFrame i x v) = _
  rw [I07OriginalLocalMetric.sqrtDensity_original, smul_smul,
    inv_mul_cancel₀ (I07OriginalCoverDensity.sqrtDensity_positive S s x.val).ne', one_smul]
  rfl

theorem bareTargetInverse_on_chart (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    bareTargetInverse S s hS ns nt sourceFrame targetFrame i x.val =
      frameInverseAt D i x := by
  unfold bareTargetInverse
  rw [I07I06FibreMaps.targetInverse_on_chart D i x, targetInverseAt_eq_density_smul]
  apply ContinuousLinearMap.ext
  intro v
  change sigma x.val •
    ((Real.sqrt (NativeChartWeakJets.nativeMetricDensity
      (I07OriginalLocalMetric.metric S s hS) i x.val))⁻¹ • frameInverseAt D i x v) = _
  rw [I07OriginalLocalMetric.sqrtDensity_original, smul_smul,
    mul_inv_cancel₀ (I07OriginalCoverDensity.sqrtDensity_positive S s x.val).ne', one_smul]

theorem bareTargetInverse_differentiable_of_columns
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout D i x y (coordinateVector (nt i) j)) x.val) :
    DifferentiableAt ℝ (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) x.val := by
  exact I07OriginalBareTargetRegularity.density_stripped_targetInverse_differentiable_of_columns
    S s hS ns nt sourceFrame targetFrame i x hcolumns

def bareLeading (i : (atlas S s).Chart) (j : Fin (atlas S s).dimension) (x : (atlas S s).Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  I07FirstOrderTransport.leading
    (bareSource S s hS ns nt sourceFrame targetFrame i)
    (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
      (I07OriginalLocalMetric.metric S s hS) i)
    (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) j x

def bareZeroOrder (i : (atlas S s).Chart) (x : (atlas S s).Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ] I07I06FibreMaps.SourceCoordinates D i :=
  I07FirstOrderTransport.zeroOrder
    (bareSource S s hS ns nt sourceFrame targetFrame i)
    (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
      (I07OriginalLocalMetric.metric S s hS) i)
    (I07NativeCovariantCoefficients.lower (I07OriginalLocalAdjoint.adjoint S s)
      (referenceConnection S s hS) (I07OriginalLocalMetric.metric S s hS) i)
    (bareTargetInverse S s hS ns nt sourceFrame targetFrame i) x

theorem bareZeroOrder_readback (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    bareZeroOrder S s hS ns nt sourceFrame targetFrame i x.val =
      ((D).sourceFrame i x).toContinuousLinearMap.comp
        ((I07NativeCovariantCoefficients.lower (I07OriginalLocalAdjoint.adjoint S s)
          (referenceConnection S s hS) (I07OriginalLocalMetric.metric S s hS) i x.val).comp
            (frameInverseAt D i x) +
          ∑ j : Fin (atlas S s).dimension,
            (I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
              (I07OriginalLocalMetric.metric S s hS) i j x.val).comp
                (fderiv ℝ (bareTargetInverse S s hS ns nt sourceFrame targetFrame i)
                  x.val (EuclideanSpace.single j 1))) := by
  unfold bareZeroOrder
  rw [I07FirstOrderTransport.zeroOrder_readback, bareSource_on_chart,
    bareTargetInverse_on_chart]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDensityWeightZeroOrder
