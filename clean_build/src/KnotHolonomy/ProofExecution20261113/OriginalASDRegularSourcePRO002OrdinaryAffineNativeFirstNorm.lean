import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeTwelveFirstNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AffineCoordinateFirstNorm

noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeTwelveFirstNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002AffineCoordinateFirstNorm
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineNativeFirstNorm
universe u

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The same original native first norm is controlled by the literal twelve
values and four derivatives in the actual affine physical coordinate. Both
the tangent normalization and spatial coordinate change use the same L. -/
theorem same_original_native_first_norm_is_bounded_by_its_affine_physical_first_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := ASDGeometry.complementCharts S.completion
    letI := ASDGeometry.complementManifold S.completion
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (a : ASDGeometry.Complement S.completion) (L : Model 4 ≃L[ℝ] Model 4)
      (Kc : Set (Model 4)), IsCompact Kc →
      Kc ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
    let c := extChartAt (𝓡 4) a
    let coord := fun x : Model 4 => c a + L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    ∃ C : ℝ, 0 < C ∧ ∀ (T : actualOriginalNativeSmoothTensors S 1)
      (x : Model 4), coord x ∈ Kc →
      let f := fun z => affineBodyHomRead L
        (anchoredHomRead ASDAdjoint.AdjointModel a T.val (coord z))
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val 0 (qMap x)‖ +
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val 1 (qMap x)‖ ≤
        C * (‖f x‖ + ∑ j : Fin 4,
          ‖fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := ASDGeometry.complementCharts S.completion
  letI := ASDGeometry.complementManifold S.completion
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a L Kc hK hKU c coord qMap
  obtain ⟨C0,hC0,hBound⟩ :=
    same_original_native_first_norm_is_bounded_by_its_actual_ordinary_twelve_read
      S a L Kc hK hKU
  let D : ℝ := 1 + 4 * ‖L.symm.toContinuousLinearMap‖
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C0 * D,mul_pos hC0 hD,?_⟩
  intro T x hx
  let h := fun z => affineBodyHomRead L (anchoredHomRead ASDAdjoint.AdjointModel a T.val z)
  let f := fun z => h (coord z)
  let b := -L.symm (c a)
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have hHom : ContDiffOn ℝ ∞ (anchoredHomRead ASDAdjoint.AdjointModel a T.val) U :=
    original_smooth_rank_one_tensor_has_its_smooth_anchored_hom_read
      ASDAdjoint.AdjointModel a T.val T.property
  have hh : ContDiffOn ℝ ∞ h U :=
    (affineBodyHomRead L).contDiff.comp_contDiffOn hHom
  have hhd : DifferentiableAt ℝ h (coord x) :=
    (hh.differentiableOn (by simp) (coord x) (hKU hx)).differentiableAt
      (hU.mem_nhds (hKU hx))
  have hcd : DifferentiableAt ℝ coord x := L.differentiableAt.const_add (c a)
  have hfd : DifferentiableAt ℝ f x := hhd.comp x hcd
  have hInv : b + L.symm.toContinuousLinearMap (coord x) = x := by
    change b + L.symm (coord x) = x
    dsimp only [b,coord]
    rw [map_add,L.symm_apply_apply]
    abel
  have hRecover : (fun z => f (b + L.symm.toContinuousLinearMap z)) = h := by
    change (fun z => f (b + L.symm z)) = h
    funext z
    dsimp only [f,coord,b]
    rw [map_add,map_neg,L.apply_symm_apply,L.apply_symm_apply]
    simp only [add_neg_cancel_left]
  have hAffine := same_fixed_affine_coordinate_change_bounds_the_first_jet
    L.symm.toContinuousLinearMap b (coord x) f (by simpa only [hInv] using hfd)
  rw [hRecover,hInv] at hAffine
  have hNative := hBound T (coord x) hx
  change _ ≤ C0 * (‖h (coord x)‖ + ∑ j : Fin 4,
    ‖fderiv ℝ h (coord x) (EuclideanSpace.basisFun (Fin 4) ℝ j)‖) at hNative
  exact (hNative.trans (mul_le_mul_of_nonneg_left hAffine hC0.le)).trans_eq
    (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineNativeFirstNorm
