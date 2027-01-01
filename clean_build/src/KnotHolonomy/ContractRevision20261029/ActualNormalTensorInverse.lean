import KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateLocalInverse
import KnotHolonomy.ContractRevision20261021.NormalCoverFixedChartBounds

/-! Inverse of the SAME original full tensor normal readout, with all
covariant slots and the genuine adjoint frame. These identities apply to
arbitrary rough tensor values. They supply the literal coefficient inverse
needed to construct physical tests; no weak derivative is presupposed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTensorInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCoverCoordinateDifferential NativeOrbifoldFiberChartContinuity
open NativeFixedChartTensorAssembly NativeContinuousTensorNormalLift NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.NormalCoverFixedChartBounds
open ActualNormalCoordinateLocalInverse

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualNormalFiberChart_invertible (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    coverPoint nu (S.atlas.charts s).chart z ∈
      (trivializationAt AdjointModel (Fiber S.bundle) q).baseSet →
    (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z).IsInvertible := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz
  let R := actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z
  have hi : Injective R := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← actualFiberChartMap_norm S.bundle S.adjoint (S.atlas.charts s) q z hz (v-w)]
    change ‖R (v-w)‖ = 0
    rw [map_sub,hvw,sub_self,norm_zero]
  have hs : Surjective R := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective R (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

include hS in
theorem actualNormalChartDifferential_invertible (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      coverPoint nu (S.atlas.charts s).chart z ∈ (extChartAt (𝓡 4) q).source) :
    (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val).IsInvertible := by
  have hb := actualCoverCoordinates_fderiv_bijective S hS s q z hz
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.injective)
    (LinearMap.range_eq_top.mpr hb.surjective),ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

def actualNormalTensorInverse (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) {p : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  actualNormalTensorModelComposition
    (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z).inverse M
    (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val).inverse

include hS in
theorem actualNormalTensorInverse_right_inverse (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) {p : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    coverPoint nu (S.atlas.charts s).chart z ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    actualNormalTensorModelComposition (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z)
      (actualNormalTensorInverse S s q z M)
      (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) = M := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz
  have hR := actualNormalFiberChart_invertible S s q z hz.2
  have hL := actualNormalChartDifferential_invertible S hS s q z hz.1
  apply ContinuousMultilinearMap.ext
  intro v
  change (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z)
    ((actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z).inverse
      (M (fun j => (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val).inverse
        ((fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val) (v j))))) = M v
  simp only [hL.inverse_apply_self,hR.self_apply_inverse]

include hS in
theorem actualNormalTensorInverse_left_inverse (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) {p : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    coverPoint nu (S.atlas.charts s).chart z ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    actualNormalTensorInverse S s q z
      (actualNormalTensorModelComposition (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z)
        M (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val)) = M := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz
  have hR := actualNormalFiberChart_invertible S s q z hz.2
  have hL := actualNormalChartDifferential_invertible S hS s q z hz.1
  apply ContinuousMultilinearMap.ext
  intro v
  change (actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z).inverse
    ((actualOrbifoldFiberChartMap S.bundle S.adjoint (S.atlas.charts s) q z)
      (M (fun j => (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val)
        ((fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts s) q) z.val).inverse (v j))))) = M v
  simp only [hL.self_apply_inverse,hR.inverse_apply_self]

include hS in
/-- Inverting the SAME rough tensor lift recovers its exact original
fixed-chart model, not just its norm or an unrelated representative. -/
theorem actualNormalTensorInverse_same_tensor (s : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) {p : ℕ} (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    coverPoint nu (S.atlas.charts s).chart z ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q →
    actualNormalTensorInverse S s q z (nativeNormalTensorPullback S s T z.val) =
      nativeFixedChartModelTensor AdjointModel (V := Fiber S.bundle) q T
        (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz
  rw [← actualTensorLift_fixedChart S.bundle S.adjoint (S.atlas.charts s) T
    (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) q z hz]
  exact actualNormalTensorInverse_left_inverse S hS s q z _ hz

#print axioms actualNormalFiberChart_invertible
#print axioms actualNormalTensorInverse_right_inverse
#print axioms actualNormalTensorInverse_same_tensor
end KnotHolonomy.ContractRevision20261029.ActualNormalTensorInverse
end
