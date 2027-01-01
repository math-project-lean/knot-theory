import KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows

/-! SOURCE_ONLY. The SAME scalar plus self-dual physical target is read
in the actual signed end coordinates. Pointwise polarization retains the
original ordered two-tensor norm and both end signs. No identification
of unrelated target completions or adjoint domains is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndGenuineTargetPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeProductEndAdjointFrame
open NativeWeakCurvatureConstruction NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021
open CoreGraphSequence TensorReconstruction ActualProductEndTargetNormalization
open ActualProductEndCoordinateChart ActualNativeGraphCoefficientBound
open KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
open KnotHolonomy.ContractRevision20261030.ActualNativeCoefficientInner
open KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows

private theorem actualScalarSignCoordinates_add (a : ℝ) (v w : RealForm) :
    actualScalarSignCoordinates a (v+w) =
      actualScalarSignCoordinates a v + actualScalarSignCoordinates a w := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [actualScalarSignCoordinates,smul_add]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualEndGenuineTargetCoordinates
    (b : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  actualScalarSignCoordinates (if side then 1 else -1)
    (actualProductEndTargetCoordinates S.completion nu z0 side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
      S.bundle (b (nativeProductEndPoint S.completion side p) ![])
      (F (nativeProductEndPoint S.completion side p)))

theorem actualEndGenuineTargetCoordinates_add
    (b c : CovariantTensor S.bundle 0) (F G : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) :
    actualEndGenuineTargetCoordinates S (b+c) (F+G) z0 side p =
      actualEndGenuineTargetCoordinates S b F z0 side p +
        actualEndGenuineTargetCoordinates S c G z0 side p := by
  let q := nativeProductEndPoint S.completion side p
  have hp : ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∉
      range (Completion.surfaceMap d) :=
    (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let L := actualProductEndTargetCoordinatesLinear S.completion nu z0 side
    (p.1.val,p.2) hp S.bundle
  change actualScalarSignCoordinates (if side then 1 else -1)
      (L ((b q ![],F q)+(c q ![],G q))) =
    actualScalarSignCoordinates (if side then 1 else -1) (L (b q ![],F q)) +
      actualScalarSignCoordinates (if side then 1 else -1) (L (c q ![],G q))
  rw [map_add,actualScalarSignCoordinates_add]

include hS in
/-- Exact same-target norm, including the factor two on the electric
self-dual coefficients. No alternate norm is substituted. -/
theorem actualEndGenuineTargetCoordinates_norm_sq
    (b : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (F (nativeProductEndPoint S.completion side p)) =
        F (nativeProductEndPoint S.completion side p)) :
    ‖actualEndGenuineTargetCoordinates S b F z0 side p‖^2 =
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b
        (nativeProductEndPoint S.completion side p)‖^2 +
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (F q).toContinuousMultilinearMap)
        (nativeProductEndPoint S.completion side p)‖^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  rw [actualEndGenuineTargetCoordinates,actualScalarSignCoordinates_norm _ hsign]
  rw [actualProductEndTargetCoordinates_norm_sq S.completion nu z0 side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
    S.metricData hS.metric ht S.bundle _ _ hF]
  have hscalar :
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b
        (nativeProductEndPoint S.completion side p)‖^2 =
      ‖b (nativeProductEndPoint S.completion side p) ![]‖^2 := by
    rw [← real_inner_self_eq_norm_sq,
      actualNativeScalarCoefficient_inner S b b,real_inner_self_eq_norm_sq]
  rw [hscalar]
  congr 1
  exact (actualTwoForm_revised_norm_sq_productEnd nu S hS F z0 side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property) ht).symm

include hS in
theorem actualEndGenuineTargetCoordinates_inner
    (b c : CovariantTensor S.bundle 0) (F G : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (F (nativeProductEndPoint S.completion side p)) =
        F (nativeProductEndPoint S.completion side p))
    (hG : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (G (nativeProductEndPoint S.completion side p)) =
        G (nativeProductEndPoint S.completion side p)) :
    inner ℝ (actualEndGenuineTargetCoordinates S b F z0 side p)
      (actualEndGenuineTargetCoordinates S c G z0 side p) =
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b
      (nativeProductEndPoint S.completion side p))
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric c
        (nativeProductEndPoint S.completion side p)) +
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun q => (F q).toContinuousMultilinearMap) (nativeProductEndPoint S.completion side p))
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (G q).toContinuousMultilinearMap) (nativeProductEndPoint S.completion side p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let q := nativeProductEndPoint S.completion side p
  have hFG : ASDGeometry.hodgeAt S.completion S.metricData.metric q ((F+G) q) = (F+G) q := by
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q+G q) = F q+G q
    rw [nativeHodgeAt_add,hF,hG]
  have hsum := actualEndGenuineTargetCoordinates_norm_sq S hS (b+c) (F+G) z0 side p ht hFG
  have hadd0 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (b+c) q =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q +
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric c q :=
    congrFun (weightedTensor_add AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b c) q
  have hadd2 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => ((F+G) x).toContinuousMultilinearMap) q =
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun x => (F x).toContinuousMultilinearMap) q +
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun x => (G x).toContinuousMultilinearMap) q := by
    have he : (fun x => ((F+G) x).toContinuousMultilinearMap) =
        (fun x => (F x).toContinuousMultilinearMap) +
          (fun x => (G x).toContinuousMultilinearMap) := by
      funext x
      exact ContinuousAlternatingMap.toContinuousMultilinearMap_add (F x) (G x)
    rw [he]
    exact congrFun (weightedTensor_add AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (fun x => (F x).toContinuousMultilinearMap)
      (fun x => (G x).toContinuousMultilinearMap)) q
  rw [actualEndGenuineTargetCoordinates_add,hadd0,hadd2] at hsum
  simp only [norm_add_sq_real] at hsum
  have hleft := actualEndGenuineTargetCoordinates_norm_sq S hS b F z0 side p ht hF
  have hright := actualEndGenuineTargetCoordinates_norm_sq S hS c G z0 side p ht hG
  nlinarith only [hsum,hleft,hright]

/-- The existing actual core output uses this very signed target readout. -/
theorem actualEndTensorPhysicalRows_eq_genuineTarget
    (T : CovariantTensor S.bundle 2) (z0 : Circle) (side : Bool)
    (p : NativeEndProduct K side) :
    actualEndTensorPhysicalRows S T z0 side p =
      actualEndGenuineTargetCoordinates S (nativeTensorTraceLast S.metricData.metric T)
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (nativeTensorExteriorOutput S.bundle T)) z0 side p := by
  rfl

#print axioms actualEndGenuineTargetCoordinates_add
#print axioms actualEndGenuineTargetCoordinates_norm_sq
#print axioms actualEndGenuineTargetCoordinates_inner
#print axioms actualEndTensorPhysicalRows_eq_genuineTarget
end KnotHolonomy.ContractRevision20261030.ActualEndGenuineTargetPairing
end
