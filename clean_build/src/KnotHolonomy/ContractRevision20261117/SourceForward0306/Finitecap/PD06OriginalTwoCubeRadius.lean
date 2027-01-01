import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalPlaneTwoCube
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap
def scaleTwo (r : ℝ) (hr : 0 < r) : E2 ≃L[ℝ] E2 :=
  (LinearEquiv.smulOfNeZero ℝ E2 r hr.ne').toContinuousLinearEquiv
theorem scaleTwo_avoids (r : ℝ) (hr : 0 < r) : MapsTo (scaleTwo r hr) ({(0:E2)}ᶜ) ({(0:E2)}ᶜ) :=
  fun _ hv h => hv ((scaleTwo r hr).injective (h.trans (map_zero (scaleTwo r hr)).symm))
theorem scaleTwo_local_id (r : ℝ) (hr : 0 < r) :
    integralRelativeHomologyMap 2 (scaleTwo r hr : C(E2,E2)) (scaleTwo_avoids r hr) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign (scaleTwo r hr)
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  have lin : (scaleTwo r hr).toLinearMap = r • (LinearMap.id : E2 →ₗ[ℝ] E2) := by ext v;rfl
  have det : LinearMap.det (scaleTwo r hr).toLinearMap = r^2 := by rw [lin,LinearMap.det_smul,LinearMap.det_id,hdim,mul_one]
  rw [hdim,det,sign_pos (pow_pos hr 2)] at h
  simpa using h
theorem scaleTwo_push_cube (r : ℝ) (hr : 0<r) :
    ((integralSingularChainMap (scaleTwo r hr : C(E2,E2))).f 2).hom (cubeChain 2 (originalPlaneCubeSimplex 0 1)) =
      cubeChain 2 (originalPlaneCubeSimplex 0 r) := by
  rw [originalCubeChain_two_map]
  apply congrArg (cubeChain 2)
  funext π
  apply ContinuousMap.ext;intro t
  change r • ((0:E2) + (1:ℝ) • cubeSimplexValue 2 π t) = 0 + r • cubeSimplexValue 2 π t
  simp
theorem positive_two_cube_radius_independent (r : ℝ) (hr : 0 < r) : originalPlaneTwoQ 0 r hr =
    originalPlaneTwoQ 0 1 (by norm_num) := by
  let A : Set E2 := {(0:E2)}ᶜ
  let c := cubeChain 2 (originalPlaneCubeSimplex 0 1)
  let h := originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)
  have tr := originalRelativeTwoClass_map (scaleTwo r hr : C(E2,E2)) (scaleTwo_avoids r hr) c h
  rw [scaleTwo_local_id] at tr
  have eqClass {c e : Chain 2 E2} (hc : SupportedIn 1 A (((integralSingularChains E2).d 2 1).hom c))
      (he : SupportedIn 1 A (((integralSingularChains E2).d 2 1).hom e)) (q : c=e) :
      originalRelativeTwoClass A c hc = originalRelativeTwoClass A e he := by subst e;rfl
  have e := eqClass ((scaleTwo_push_cube r hr).symm ▸ originalPlaneCubeChain_boundary_supported 0 r hr) (originalPlaneCubeChain_boundary_supported 0 r hr) (scaleTwo_push_cube r hr)
  exact congrArg (integerToRationalRelativeH A 2).hom (tr.trans e).symm
#print axioms scaleTwo_local_id
#print axioms positive_two_cube_radius_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
