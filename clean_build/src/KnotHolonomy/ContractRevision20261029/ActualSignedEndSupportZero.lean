import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch

set_option synthInstance.maxHeartbeats 1000000

/-! Pointwise vanishing of the SAME signed suspension and full source
outside the support of their original cutoff. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualSignedEndSupportZero
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndInverse NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open ActualEndSignedL2Readback ActualEndSuspensionTensor ActualEndTargetTensor
open ActualSupportedEndSuspension ActualSupportedEndSource ActualProductEndTargetInverse

theorem actualScalarSignCoordinates_zero (c : ℝ) : actualScalarSignCoordinates c 0 = 0 := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun _ => rfl) i
  change c • (0 : HilbertSU2) = 0
  exact smul_zero _

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualOneFormReconstruct_zero
    (circle0 : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (ht : 1 < p.2.val) :
    actualOneFormReconstruct S.completion nu circle0 side p hp S.bundle S.metricData hS.metric ht 0 = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hz : (fun i : Fin 4 => (nativeProductEndHilbertFrame S.bundle side p hp).symm
      ((0 : RealForm) i)) = 0 := by
    funext i
    change (nativeProductEndHilbertFrame S.bundle side p hp).symm 0 = 0
    exact map_zero _
  unfold actualOneFormReconstruct
  rw [hz,map_zero]
  rfl

theorem actualProductEndSelfDualFromElectric_zero
    (circle0 : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (ht : 1 < p.2.val) :
    actualProductEndSelfDualFromElectric S.completion nu circle0 side p hp S.bundle S.metricData hS.metric ht 0 = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hz : actualProductEndSelfDualPairValues S.completion nu circle0 side p hp S.bundle 0 = 0 := by
    funext k
    fin_cases k <;> simp [actualProductEndSelfDualPairValues,map_zero]
  unfold actualProductEndSelfDualFromElectric
  rw [hz]
  apply ContinuousAlternatingMap.ext
  intro v
  simp [actualBasisTwoForm,ContinuousAlternatingMap.smulRight_apply]

include hS in
theorem actualSignedBoundarySuspension_zero_atPoint
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (hp : p.2.val ∉ tsupport chi) :
    actualSignedBoundarySuspension S c circle0 side anchor u chi
      (nativeProductEndPoint S.completion side p) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  unfold actualSignedBoundarySuspension
  rw [actualEndTailZeroExtension_atPoint S side _ p ht,
    actualEndReconstructedTensor_atPoint S hS circle0 side anchor _ p ht]
  rw [image_eq_zero_of_notMem_tsupport hp,zero_smul,actualScalarSignCoordinates_zero,
    actualOneFormReconstruct_zero S hS circle0 side (p.1.val,p.2) _ ht]
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem actualSignedEndSourceCoordinates_zero
    (c : ℝ) (side : Bool)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (p : NativeEndProduct K side) (hp : p.2.val ∉ tsupport chi) :
    actualSignedEndSourceCoordinates c side u w chi chiTime p = 0 := by
  have htime : chiTime p.2.val = 0 := by rw [← (hchi p.2.val).deriv,deriv_of_notMem_tsupport hp]
  simp only [actualSignedEndSourceCoordinates,actualConeProductSource,htime,
    image_eq_zero_of_notMem_tsupport hp,mul_zero,zero_smul,zero_add,actualScalarSignCoordinates_zero]

include hS in
theorem actualSignedEndSources_zero_atPoint
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (hp : p.2.val ∉ tsupport chi) :
    actualSignedEndScalarSource S c side anchor u w chi chiTime (nativeProductEndPoint S.completion side p) = 0 ∧
    actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime (nativeProductEndPoint S.completion side p) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hz := actualSignedEndSourceCoordinates_zero c side u w chi chiTime hchi p hp
  have ha := actualSignedEndSource_atPoint S c circle0 side anchor u w chi chiTime p ht
  constructor
  · rw [ha.1,actualEndTargetScalarTensor_atPoint,hz]
    apply ContinuousMultilinearMap.ext
    intro v
    change (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)).symm 0 = 0
    exact map_zero _
  · rw [ha.2,actualEndTargetTwoTensor_atPoint S hS circle0 side anchor _ p ht,hz,
      actualProductEndSelfDualFromElectric_zero S hS circle0 side (p.1.val,p.2) _ ht]
    rfl

include hS in
theorem actualSignedEndData_zero_outside_band
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (C : Set (Completion.Ambient disk))
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    actualSignedBoundarySuspension S c circle0 side anchor u chi q = 0 ∧
      actualSignedEndScalarSource S c side anchor u w chi chiTime q = 0 ∧
      actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime q = 0 := by
  by_cases htail : q ∈ actualPhysicalTailSet S side
  · obtain ⟨p,ht,rfl⟩ := htail
    have hp : p.2.val ∉ tsupport chi := fun hh => hq (hC p hh)
    exact ⟨actualSignedBoundarySuspension_zero_atPoint S hS c circle0 side anchor u chi p ht hp,
      actualSignedEndSources_zero_atPoint S hS c circle0 side anchor u w chi chiTime hchi p ht hp⟩
  · simp only [actualSignedBoundarySuspension,actualSignedEndScalarSource,actualSignedEndTwoSource,
      actualEndTailZeroExtension,if_neg htail,and_self]

#print axioms actualSignedBoundarySuspension_zero_atPoint
#print axioms actualSignedEndSources_zero_atPoint
#print axioms actualSignedEndData_zero_outside_band

end KnotHolonomy.ContractRevision20261029.ActualSignedEndSupportZero
end
