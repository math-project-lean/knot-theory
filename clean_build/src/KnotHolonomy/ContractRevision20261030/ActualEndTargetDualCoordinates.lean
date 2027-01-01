import KnotHolonomy.ContractRevision20261030.ActualEndGenuineTargetPairing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
SOURCE_ONLY.  The forward end target readout is recovered by pairing the
SAME original E21 scalar/two-tensor coefficients with the already verified
Borel inverse columns.  The auxiliary finite orthonormal basis is used
only for reconstruction; the output is proved equal to the literal
original signed physical readout.  No new measurable physical tensor,
preferred chart, target norm, or regularity assumption is substituted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndTargetDualCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261021
open CoreGraphSequence TensorReconstruction ActualNativeGraphCoefficientBound
open ActualEndBorelOneFormCoordinates ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndBorelTargetCoordinates ActualEndTargetL2 ActualEndTargetTensor
open ActualEndSignedL2Readback
open KnotHolonomy.ContractRevision20261030.ActualEndGenuineTargetPairing

abbrev ActualEndCoefficient (p : ℕ) :=
  EuclideanSpace ℝ ((Fin p → Fin 4) ×
    Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)

abbrev ActualEndTargetBasisIndex := Fin (Module.finrank ℝ RealForm)

def actualEndTargetAuxiliaryBasis : OrthonormalBasis ActualEndTargetBasisIndex ℝ RealForm :=
  stdOrthonormalBasis ℝ RealForm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualSignedEndInverseScalarCoordinates (side : Bool)
    (q : ASDGeometry.Complement S.completion) (w : RealForm) : ActualEndCoefficient 0 :=
  actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis side q
      (actualScalarSignCoordinates (if side then 1 else -1) w)

def actualSignedEndInverseTwoCoordinates (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (w : RealForm) : ActualEndCoefficient 2 :=
  actualEndBorelTwoFormTargetCoordinates S.completion nu z0 S.bundle S.adjoint
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
      side anchor q (actualScalarSignCoordinates (if side then 1 else -1) w)

theorem actualSignedEndInverseCoordinates_norm_sq (hS : S.GeometryConditions)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (w : RealForm) :
    ‖actualSignedEndInverseScalarCoordinates S side
      (nativeProductEndPoint S.completion side p) w‖^2 +
    ‖actualSignedEndInverseTwoCoordinates S z0 side anchor
      (nativeProductEndPoint S.completion side p) w‖^2 = ‖w‖^2 := by
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  unfold actualSignedEndInverseScalarCoordinates actualSignedEndInverseTwoCoordinates
  rw [actualEndBorelTarget_norm_sq S hS z0 side anchor p ht,
    actualScalarSignCoordinates_norm _ hsign]

/-- A literal physical target pairs with each SAME inverse column by the
original scalar/ordered-two-tensor inner product. -/
theorem actualSignedEndInverseCoordinates_physical_pairing (hS : S.GeometryConditions)
    (b : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (F (nativeProductEndPoint S.completion side p)) =
        F (nativeProductEndPoint S.completion side p)) (w : RealForm) :
    inner ℝ (actualEndGenuineTargetCoordinates S b F z0 side p) w =
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b
        (nativeProductEndPoint S.completion side p))
        (actualSignedEndInverseScalarCoordinates S side (nativeProductEndPoint S.completion side p) w) +
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (F q).toContinuousMultilinearMap) (nativeProductEndPoint S.completion side p))
        (actualSignedEndInverseTwoCoordinates S z0 side anchor
          (nativeProductEndPoint S.completion side p) w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let q := nativeProductEndPoint S.completion side p
  let sig : ℝ := if side then 1 else -1
  have hsign : sig*sig=1 := by cases side <;> norm_num [sig]
  let sw : NativeEndProduct K side → RealForm := fun _ => actualScalarSignCoordinates sig w
  let b0 := actualEndTargetScalarTensor S side anchor sw
  let F2 := actualEndTargetTwoForm S z0 side anchor sw
  let b2 := actualEndTargetTwoTensor S z0 side anchor sw
  have hread : actualEndGenuineTargetCoordinates S b0 F2 z0 side p = w :=
    actualEndSignedTargetTensors_readback S hS sig hsign z0 side anchor (fun _ => w) p ht
  have h0 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b0 q =
      actualSignedEndInverseScalarCoordinates S side q w := by
    change (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetScalarTensor S side anchor sw)) q = _
    rw [actualEndTargetScalarTensor_coefficients]
    rfl
  have hpoint : (F2 q).toContinuousMultilinearMap = b2 q := by
    dsimp only [F2,b2,q]
    rw [actualEndTargetTwoForm_atPoint S hS z0 side anchor sw p ht,
      actualEndTargetTwoTensor_atPoint S hS z0 side anchor sw p ht]
  have h2 : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => (F2 x).toContinuousMultilinearMap) q =
        actualSignedEndInverseTwoCoordinates S z0 side anchor q w := by
    rw [KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound.nativeOutputTensorCoefficient_congr_at
      S.bundle S.adjoint S.metricData.metric (fun x => (F2 x).toContinuousMultilinearMap) b2 q hpoint]
    change (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetTwoTensor S z0 side anchor sw)) q = _
    rw [actualEndTargetTwoTensor_coefficients]
    rfl
  have h := actualEndGenuineTargetCoordinates_inner S hS b b0 F F2 z0 side p ht hF
    (actualEndTargetTwoForm_selfDual_atPoint S hS z0 side anchor sw p ht)
  rw [hread,h0,h2] at h
  exact h

def actualEndTargetDualCoordinates (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (a0 : ActualEndCoefficient 0) (a2 : ActualEndCoefficient 2) : RealForm :=
  ∑ i : ActualEndTargetBasisIndex,
    (inner ℝ a0 (actualSignedEndInverseScalarCoordinates S side q (actualEndTargetAuxiliaryBasis i)) +
      inner ℝ a2 (actualSignedEndInverseTwoCoordinates S z0 side anchor q
        (actualEndTargetAuxiliaryBasis i))) • actualEndTargetAuxiliaryBasis i

theorem actualEndTargetDualCoordinates_physical (hS : S.GeometryConditions)
    (b : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (F (nativeProductEndPoint S.completion side p)) =
        F (nativeProductEndPoint S.completion side p)) :
    actualEndTargetDualCoordinates S z0 side anchor (nativeProductEndPoint S.completion side p)
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b
        (nativeProductEndPoint S.completion side p))
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (F q).toContinuousMultilinearMap) (nativeProductEndPoint S.completion side p)) =
      actualEndGenuineTargetCoordinates S b F z0 side p := by
  unfold actualEndTargetDualCoordinates
  simp_rw [← actualSignedEndInverseCoordinates_physical_pairing S hS b F z0 side anchor p ht hF]
  simpa only [real_inner_comm] using
    actualEndTargetAuxiliaryBasis.sum_repr' (actualEndGenuineTargetCoordinates S b F z0 side p)

theorem actualEndTargetDualCoordinates_joint_measurable
    (hnu : (nu : ℝ) ≠ 0) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) :
    Measurable (fun z : ActualEndBase S.completion side ×
      (ActualEndCoefficient 0 × ActualEndCoefficient 2) =>
      actualEndTargetDualCoordinates S z0 side anchor z.1.val z.2.1 z.2.2) := by
  have h0 (w : RealForm) : Measurable (fun q : ActualEndBase S.completion side =>
      actualSignedEndInverseScalarCoordinates S side q.val w) := by
    dsimp only [actualSignedEndInverseScalarCoordinates]
    have hj : Measurable (fun z : ActualEndBase S.completion side × RealForm =>
        actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis side z.1.val z.2) :=
      actualEndBorelScalarTargetCoordinates_joint_measurable S.completion S.bundle S.adjoint
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis side
    exact Measurable.of_uncurry_right
      (f := fun (q : ActualEndBase S.completion side) (v : RealForm) =>
        actualEndBorelScalarTargetCoordinates S.completion S.bundle S.adjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis side q.val v)
      (y := actualScalarSignCoordinates (if side then 1 else -1) w) hj
  have h2 (w : RealForm) : Measurable (fun q : ActualEndBase S.completion side =>
      actualSignedEndInverseTwoCoordinates S z0 side anchor q.val w) := by
    dsimp only [actualSignedEndInverseTwoCoordinates]
    have hj : Measurable (fun z : ActualEndBase S.completion side × RealForm =>
        actualEndBorelTwoFormTargetCoordinates S.completion nu z0 S.bundle S.adjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
            side anchor z.1.val z.2) :=
      actualEndBorelTwoFormTargetCoordinates_joint_measurable S.completion nu z0 S.bundle S.adjoint
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
          hnu side anchor
    exact Measurable.of_uncurry_right
      (f := fun (q : ActualEndBase S.completion side) (v : RealForm) =>
        actualEndBorelTwoFormTargetCoordinates S.completion nu z0 S.bundle S.adjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
            side anchor q.val v)
      (y := actualScalarSignCoordinates (if side then 1 else -1) w) hj
  unfold actualEndTargetDualCoordinates
  apply Finset.measurable_sum
  intro i _
  have hm0 : Measurable (fun z : ActualEndBase S.completion side ×
      (ActualEndCoefficient 0 × ActualEndCoefficient 2) =>
      inner ℝ z.2.1 (actualSignedEndInverseScalarCoordinates S side z.1.val
        (actualEndTargetAuxiliaryBasis i))) :=
    Continuous.measurable2 (continuous_inner (𝕜 := ℝ))
      (measurable_fst.comp measurable_snd)
      ((h0 (actualEndTargetAuxiliaryBasis i)).comp measurable_fst)
  have hm2 : Measurable (fun z : ActualEndBase S.completion side ×
      (ActualEndCoefficient 0 × ActualEndCoefficient 2) =>
      inner ℝ z.2.2 (actualSignedEndInverseTwoCoordinates S z0 side anchor z.1.val
        (actualEndTargetAuxiliaryBasis i))) :=
    Continuous.measurable2 (continuous_inner (𝕜 := ℝ))
      (measurable_snd.comp measurable_snd)
      ((h2 (actualEndTargetAuxiliaryBasis i)).comp measurable_fst)
  exact (hm0.add hm2).smul measurable_const

#print axioms actualSignedEndInverseCoordinates_norm_sq
#print axioms actualSignedEndInverseCoordinates_physical_pairing
#print axioms actualEndTargetDualCoordinates_physical
#print axioms actualEndTargetDualCoordinates_joint_measurable
end KnotHolonomy.ContractRevision20261030.ActualEndTargetDualCoordinates
end
