import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureBianchiChart
import KnotHolonomy.ContractRevision20261029.WeakCurvatureCyclicAlgebra
import KnotHolonomy.ContractRevision20261029.ActualWeakEndSpatialCurvature

/-! Genuine intrinsic Bianchi for the SAME E21 weak curvature and its
proved finite-energy covariant derivative, on the ORIGINAL physical
measure.  One common full-measure set works for every tangent triple,
including every actual product-end frame.  No smoothness, Bianchi,
end-evolution, spectral, or trace premise is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureCovariantBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeWeakCurvatureConstruction NativeMetricVolume NativeMetricCoordinates
open NativeProductEndTangentBasis
open ActualWeakCurvatureFirstJet ActualWeakCurvatureBianchiChart WeakCurvatureCyclicAlgebra

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualWeakBianchiTensor
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ASDAdjoint.CovariantTensor S.bundle 3 :=
  covariantBianchiTensor S.bundle (canonicalBackground S hS u.val) (actualCurvature S hS u)
    (actualWeakCurvatureDerivative S hS hAbelian u)

/-- The SAME original tensor, with every coordinate already identified,
vanishes for the original physical measure. -/
theorem actualWeakBianchiTensor_ae_zero
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, actualWeakBianchiTensor S hS hAbelian u q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  apply (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) hS.volume
    (fun q => actualWeakBianchiTensor S hS hAbelian u q = 0)).mpr
  intro q
  filter_upwards [actualWeakCurvature_chart_cyclic_partial_ae S hS hAbelian u q] with z hz hzU
  apply nativeTensor_eq_of_chartCoefficient_eq ASDAdjoint.AdjointModel b
    (actualWeakBianchiTensor S hS hAbelian u) 0 q z hzU
  intro index out
  have hindex : index = ![index 0,index 1,index 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hindex]
  change tensorCoefficient ASDAdjoint.AdjointModel b
      (covariantBianchiTensor S.bundle (canonicalBackground S hS u.val) (actualCurvature S hS u)
        (actualWeakCurvatureDerivative S hS hAbelian u)) q ![index 0,index 1,index 2] out z = _
  rw [covariantBianchiTensor_coefficient S.bundle S.adjoint b S.metricData.metric
    S.reference S.nativeAdjoint _ _ _ q z hzU]
  rw [hz (index 0) (index 1) (index 2) out hzU,sub_self]
  exact (actualTensorCoefficient_zero ASDAdjoint.AdjointModel b q z hzU 3
    ![index 0,index 1,index 2] out).symm

/-- Intrinsic covariant Bianchi on a single physical AE set, for every
actual tangent triple of the SAME weak F and SAME weak derivative. -/
theorem actualWeakCurvature_covariant_bianchi_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ X Y Z : TangentSpace (𝓡 4) q,
      let F := actualCurvature S hS u
      let a := canonicalBackground S hS u.val
      let D := actualWeakCurvatureDerivative S hS hAbelian u
      (D q ![X,Y,Z] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => X)) (F q ![Y,Z])) -
      (D q ![Y,X,Z] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => Y)) (F q ![X,Z])) +
      (D q ![Z,X,Y] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => Z)) (F q ![X,Y])) = 0 := by
  filter_upwards [actualWeakBianchiTensor_ae_zero S hS hAbelian u] with q hq X Y Z
  have h := congrArg (fun T :
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q) =>
        T ![X,Y,Z]) hq
  change covariantBianchiTensor S.bundle (canonicalBackground S hS u.val) (actualCurvature S hS u)
    (actualWeakCurvatureDerivative S hS hAbelian u) q ![X,Y,Z] = 0 at h
  rw [covariantBianchiTensor_apply] at h
  exact h

/-- The same actual regular representative and SAME first derivative
satisfy the intrinsic identity without a new choice of F or derivative. -/
theorem actualRegularCurvature_covariant_bianchi_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ X Y Z : TangentSpace (𝓡 4) q,
      let F := actualRegularCurvature S hS u
      let a := canonicalBackground S hS u.val
      let D := actualWeakCurvatureDerivative S hS hAbelian u
      (D q ![X,Y,Z] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => X)) (F q ![Y,Z])) -
      (D q ![Y,X,Z] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => Y)) (F q ![X,Z])) +
      (D q ![Z,X,Y] + actualCommutator (S.bundle.Fiber q) (a q (fun _ => Z)) (F q ![X,Y])) = 0 := by
  filter_upwards [actualWeakCurvature_covariant_bianchi_ae S hS hAbelian u,
    actualRegularCurvature_ae S hS u] with q hq heq X Y Z
  simpa only [heq] using hq X Y Z

/-- The original actual product-end frame is evaluated on that same
common physical AE set, with no independently supplied end derivative. -/
theorem actualWeakEnd_covariant_bianchi_frame
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ (z0 : Circle) (side : Bool)
      (p : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      q = ASDGeometry.endPoint S.completion side p hp → ∀ i j k : Fin 4,
      let F := actualRegularCurvature S hS u
      let a := canonicalBackground S hS u.val
      let D := actualWeakCurvatureDerivative S hS hAbelian u
      let x := ASDGeometry.endPoint S.completion side p hp
      let e := actualProductEndFrame S.completion nu z0 side p hp
      (D x ![e i,e j,e k] + actualCommutator (S.bundle.Fiber x)
        (a x (fun _ => e i)) (F x ![e j,e k])) -
      (D x ![e j,e i,e k] + actualCommutator (S.bundle.Fiber x)
        (a x (fun _ => e j)) (F x ![e i,e k])) +
      (D x ![e k,e i,e j] + actualCommutator (S.bundle.Fiber x)
        (a x (fun _ => e k)) (F x ![e i,e j])) = 0 := by
  filter_upwards [actualRegularCurvature_covariant_bianchi_ae S hS hAbelian u]
    with q hq z0 side p hp hpoint i j k
  subst q
  exact hq _ _ _

#print axioms actualWeakBianchiTensor_ae_zero
#print axioms actualWeakCurvature_covariant_bianchi_ae
#print axioms actualRegularCurvature_covariant_bianchi_ae
#print axioms actualWeakEnd_covariant_bianchi_frame
end KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureCovariantBianchi
end
