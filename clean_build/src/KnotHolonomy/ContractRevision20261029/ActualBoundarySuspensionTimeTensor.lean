import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeD

/-! Tensor-level readback of the SAME normal weak time witness. The
common a.e. set precedes every actual tangent argument; a caller can use
the whole one-tensor equality without reselecting D or a null set. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTimeTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeModelTensorCoefficients NativeCanonicalNormalTensor NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalWeakGreenData
open ActualBoundarySuspensionNormalTimeD

theorem normalTwoTensor_timeCurry_eq
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (X : Model 4) (beta : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (h : ∀ b : Fin 4, D ![X,EuclideanSpace.basisFun (Fin 4) ℝ b] =
      beta (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) : D.curryLeft X = beta := by
  apply actualModelTensor_ext_basis
  intro index
  have he : (fun j : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
      fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index 0) := by
    funext j
    fin_cases j
    rfl
  rw [he,ContinuousMultilinearMap.curryLeft_apply]
  have hcons : Fin.cons X (fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 4) ℝ (index 0)) =
      ![X,EuclideanSpace.basisFun (Fin 4) ℝ (index 0)] := by
    funext j
    fin_cases j <;> rfl
  rw [hcons]
  exact h (index 0)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem actualBoundarySuspension_normal_timeD_tensor
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
      (D z).curryLeft (actualNormalEndFrameExtension S hS s circle0 side anchor z 0) =
      nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chiTime) z := by
  filter_upwards [actualBoundarySuspension_normal_timeD S hS s circle0 side anchor
    U hU hUc hUtail u chi chiTime hchi hchiTime hc hs D hD hdata] with z hz
  intro hzU
  exact normalTwoTensor_timeCurry_eq (D z) _ _ (hz hzU)

/-- ONE a.e. set supports every actual tangent argument, including
variable end-frame values chosen afterwards by the original caller. -/
theorem actualBoundarySuspension_normal_timeD_all_vectors
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ v : Model 4,
      D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,v] =
      nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chiTime) z (fun _ => v) := by
  filter_upwards [actualBoundarySuspension_normal_timeD_tensor S hS s circle0 side anchor
    U hU hUc hUtail u chi chiTime hchi hchiTime hc hs D hD hdata] with z hz
  intro hzU v
  have he := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel =>
    T (fun _ => v)) (hz hzU)
  have hcons : Fin.cons (actualNormalEndFrameExtension S hS s circle0 side anchor z 0)
      (fun _ : Fin 1 => v) = ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,v] := by
    funext j
    fin_cases j <;> rfl
  simpa only [ContinuousMultilinearMap.curryLeft_apply,hcons] using he

#print axioms normalTwoTensor_timeCurry_eq
#print axioms actualBoundarySuspension_normal_timeD_tensor
#print axioms actualBoundarySuspension_normal_timeD_all_vectors
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTimeTensor
end
