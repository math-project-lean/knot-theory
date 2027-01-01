import KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTestConstruction
import KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicPairing

/-! The scalar test is the literal original rank-zero tensor. Its SAME
native covariant first tensor agrees with the original adjoint connection
in the actual end frame. This lets the existing all-rank normal transport
act on the scalar part without an auxiliary derivative hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualScalarTestCovariantReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open NativeProductEndInverse PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

def actualSectionZeroTensor (f : Section E) : CovariantTensor E 0 :=
  fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (f q)

theorem actualSectionZeroTensor_apply (f : Section E) (q : ASDGeometry.Complement G)
    (v : Fin 0 → TangentSpace (𝓡 4) q) : actualSectionZeroTensor E f q v = f q := rfl

theorem actualSectionZeroTensor_smooth (f : Section E) (hf : SmoothSection E J f) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel (actualSectionZeroTensor E f) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX q
  simpa only [actualSectionZeroTensor_apply] using hf q

theorem actualSectionZeroTensor_of_tensor (T : CovariantTensor E 0) :
    actualSectionZeroTensor E (fun q => T q Fin.elim0) = T := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  rw [actualSectionZeroTensor_apply]
  congr 1
  funext i
  exact Fin.elim0 i

section Actual
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualScalarTest_covariant_endFrame
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (actualSectionZeroTensor S.bundle f) (actualSectionZeroTensor_smooth S.bundle S.adjoint f hf)
      q (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z0 side anchor i q) =
        S.nativeAdjoint.val f q (actualParallelEndFrame S.completion nu z0 side anchor i q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨p,ht,rfl⟩ := hq
  let q := nativeProductEndPoint S.completion side p
  let X := actualParallelEndFrame S.completion nu z0 side anchor i
  have hX := actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric i q ⟨(p.1.val,p.2),rfl⟩
  have hh := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
    S.nativeAdjoint.val (actualSectionZeroTensor S.bundle f)
    (actualSectionZeroTensor_smooth S.bundle S.adjoint f hf) (fun _ : Fin 1 => X) q
    (fun _ => hX.mdifferentiableAt (by simp))
  simpa only [covariantStep,actualSectionZeroTensor_apply,Fin.sum_univ_zero,sub_zero] using hh
end Actual

#print axioms actualSectionZeroTensor_smooth
#print axioms actualSectionZeroTensor_of_tensor
#print axioms actualScalarTest_covariant_endFrame
end KnotHolonomy.ContractRevision20261029.ActualScalarTestCovariantReadout
end
