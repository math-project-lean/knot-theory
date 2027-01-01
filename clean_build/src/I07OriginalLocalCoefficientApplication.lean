import I07OriginalLocalAdjoint
import I07OriginalLocalHodge
import I07OriginalLocalMetric
import I07OriginalLocalWeight
import I07SameFrameColumnApplication

/-! An actual original-S application of the adopted I06 constructor. All
geometric and weight inputs are constructed from the literal original full
uniformizer. The SAME supplied source/target frames are retained. The finite
readout-column regularity obligation is explicit and is not inferred from
pointwise linear equivalences. No final closed frame application is claimed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalCoefficientApplication
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeChartLocalization NativeFiniteJets I07FirstOrderTransport
open I07OriginalLocalAtlas I07SameTargetFrameInverse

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

abbrev actualI06 := I06.actual ns nt sourceFrame targetFrame

theorem same_target_inverse_differentiable_of_columns
    (i : (atlas S s).Chart) (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout (actualI06 S s hS ns nt sourceFrame targetFrame) i x y
        (coordinateVector (nt i) j)) x) :
    DifferentiableAt ℝ
      (I07I06FibreMaps.targetInverse (actualI06 S s hS ns nt sourceFrame targetFrame) i) x :=
  targetInverse_differentiableAt_of_readout_columns
    (actualI06 S s hS ns nt sourceFrame targetFrame) i x hcolumns

theorem original_weighted_contraction_coefficients_of_columns
    (i : (atlas S s).Chart) (u : (atlas S s).Model → EuclideanSpace ℝ (Fin (nt i)))
    (x : (atlas S s).domain i)
    (hcolumns : ∀ j : Fin (nt i), DifferentiableAt ℝ
      (fun y => readout (actualI06 S s hS ns nt sourceFrame targetFrame) i x y
        (coordinateVector (nt i) j)) x)
    (hu : DifferentiableAt ℝ u x) :
    I07NativeI06Coefficients.localizedNativeContraction
      (actualI06 S s hS ns nt sourceFrame targetFrame) (referenceConnection S s hS)
      (I07OriginalLocalWeight.originalWeight S hphi s) i u x =
    differential
      (I07NativeI06Coefficients.leading (actualI06 S s hS ns nt sourceFrame targetFrame)
        (I07OriginalLocalWeight.originalWeight S hphi s) i)
      (I07NativeI06Coefficients.zeroOrder (actualI06 S s hS ns nt sourceFrame targetFrame)
        (referenceConnection S s hS) (I07OriginalLocalWeight.originalWeight S hphi s) i)
      u x :=
  I07NativeI06Coefficients.localizedNativeContraction_eq_coefficients
    (actualI06 S s hS ns nt sourceFrame targetFrame) (referenceConnection S s hS)
    (I07OriginalLocalWeight.originalWeight S hphi s) i u x
    (I07OriginalLocalWeight.weightOnChart_differentiableAt S hphi s i x.val x.property)
    (I07OriginalLocalWeight.weightOnChart_ne_zero S hphi s i x.val)
    (same_target_inverse_differentiable_of_columns S s hS ns nt sourceFrame targetFrame
      i x hcolumns) hu

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalCoefficientApplication
