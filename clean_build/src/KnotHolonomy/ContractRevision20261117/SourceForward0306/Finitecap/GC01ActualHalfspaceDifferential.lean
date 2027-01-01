import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFullModelJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel

theorem actualModelInclusion_tangent {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (a : H) :
    mfderiv I (modelWithCornersSelf ℝ E) I a = ContinuousLinearMap.id ℝ E :=
  mfderiv_extChartAt_self (I := I) (x := a)

/-- SAME original native product-halfspace coordinate map, not a replacement
positive map. Its derivative is the original fixed ordered linear equivalence. -/
theorem actualNativeHalfspace_tangent (a : NativeCapHalfspace) :
    mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      nativeCapHalfspaceHomeomorph a =
      nativeCapModelCoordinates.toContinuousLinearMap := by
  let I := modelWithCornersEuclideanHalfSpace 4
  have hi : ContMDiff I (modelWithCornersSelf ℝ E4) ∞ I := I.contMDiff
  have hj : ContMDiff NativeCapProductModel (modelWithCornersSelf ℝ (E2 × E2)) ∞ NativeCapProductModel := NativeCapProductModel.contMDiff
  have hl := ((hi (nativeCapHalfspaceHomeomorph a)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp a
      ((nativeCapHalfspaceDiffeomorph.contMDiff a).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr := (nativeCapModelCoordinates.hasFDerivAt).hasMFDerivAt.comp a
    ((hj a).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (fun z : NativeCapHalfspace => I (nativeCapHalfspaceHomeomorph z)) =ᶠ[𝓝 a]
      (fun z : NativeCapHalfspace => nativeCapModelCoordinates (NativeCapProductModel z)) :=
    Filter.Eventually.of_forall nativeCapHalfspace_model
  apply ContinuousLinearMap.ext
  intro v
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq he).mfderiv
  have hil := congrArg
    (fun L => L ((mfderiv NativeCapProductModel I nativeCapHalfspaceHomeomorph a) v))
    (actualModelInclusion_tangent I (nativeCapHalfspaceHomeomorph a))
  have hir := congrArg (fun L => nativeCapModelCoordinates (L v))
    (actualModelInclusion_tangent NativeCapProductModel a)
  exact hil.symm.trans ((hleft.symm.trans hright).trans hir)

#print axioms actualModelInclusion_tangent
#print axioms actualNativeHalfspace_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
