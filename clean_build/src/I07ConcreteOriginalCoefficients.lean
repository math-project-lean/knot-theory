import I07ConcreteOriginalFrames
import I07OriginalDensityWeightApplication

set_option maxHeartbeats 8000000

/-! Closed same-frame coefficients of the original weighted adjoint.
The source and genuine target frames are the concrete original-chart frames,
not arbitrary parameters. Their regularity is proved, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteOriginalCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalLocalAtlas I07ConcreteOriginalFrames I07ConcreteCoordinateRanks
open I07OriginalDensityWeightApplication I07FirstOrderTransport

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)
  (hS : S.GeometryConditions) {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S reducible)

local instance originalBaseT2 : T2Space (Base S s) := by
  let _ := S.completion.ambientT2
  infer_instance

abbrev C (i : (atlas S s).Chart) := I07NativeI06Coefficients.leading
  (actual S s hS) (I07OriginalLocalWeight.originalWeight S hphi s) i

abbrev C0 (i : (atlas S s).Chart) := I07NativeI06Coefficients.zeroOrder
  (actual S s hS) (referenceConnection S s hS)
  (I07OriginalLocalWeight.originalWeight S hphi s) i

theorem native_adjoint_coefficients
    (i : (atlas S s).Chart) (u : (atlas S s).Model → Coordinates)
    (x : (atlas S s).domain i) (hu : DifferentiableAt ℝ u x.val) :
    I07NativeI06Coefficients.localizedNativeContraction (actual S s hS)
      (referenceConnection S s hS) (I07OriginalLocalWeight.originalWeight S hphi s)
      i u x.val = differential (C S s hS hphi i) (C0 S s hS hphi i) u x.val :=
  I07OriginalLocalCoefficientApplication.original_weighted_contraction_coefficients_of_columns
    S s hS hphi (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS)
    i u x (inverse_columns S s hS i x) hu

theorem principal_coefficient
    (i : (atlas S s).Chart) (j : Fin 4) (x : (atlas S s).domain i) :
    C S s hS hphi i j x.val =
      ((actual S s hS).sourceFrame i x).toContinuousLinearMap.comp
        ((I07NativeCovariantCoefficients.leading (I07OriginalLocalAdjoint.adjoint S s)
          (I07OriginalLocalMetric.metric S s hS) i j x.val).comp
            (I07SameTargetFrameInverse.frameInverseAt (actual S s hS) i x)) :=
  original_leading_same_frames S s hS (fun _ => 12) (fun _ => 12)
    (fs S s) (ft S s hS) hphi i j x

theorem zero_order_coefficient
    (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    C0 S s hS hphi i x.val =
      densityWeightZeroOrder S s hS (fun _ => 12) (fun _ => 12)
        (fs S s) (ft S s hS) hphi i x.val :=
  original_zeroOrder_log_formula S s hS (fun _ => 12) (fun _ => 12)
    (fs S s) (ft S s hS) hphi i x (inverse_columns S s hS i x)

theorem zero_order_expanded
    (i : (atlas S s).Chart) (x : (atlas S s).domain i) :
    C0 S s hS hphi i x.val =
      I07OriginalDensityWeightZeroOrder.bareZeroOrder S s hS
        (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS) i x.val -
      (∑ j : Fin 4,
        ((1 / 2 : ℝ) * (I07OriginalDensityWeightZeroOrder.nativeDensity S s x.val)⁻¹ *
          coordinateDerivative (I07OriginalDensityWeightZeroOrder.nativeDensity S s) j x.val) •
        I07OriginalDensityWeightZeroOrder.bareLeading S s hS
          (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS) i j x.val) -
      ∑ j : Fin 4,
        ((I07OriginalCoverWeight.weight S hphi s x.val)⁻¹ *
          coordinateDerivative (I07OriginalCoverWeight.weight S hphi s) j x.val) •
        I07OriginalDensityWeightZeroOrder.bareLeading S s hS
          (fun _ => 12) (fun _ => 12) (fs S s) (ft S s hS) i j x.val := by
  rw [zero_order_coefficient]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConcreteOriginalCoefficients
