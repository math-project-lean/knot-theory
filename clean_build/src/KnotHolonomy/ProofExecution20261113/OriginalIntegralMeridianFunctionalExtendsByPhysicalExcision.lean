import KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualContractibleRelativeBoundary Task0304ActualSmallRelativeComparison
open Task0304ActualGlobalMeridianMonodromy
open private actual_boundary_naturality from
  KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13600000
set_option maxRecDepth 12500

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegralMeridianFunctionalExtendsByPhysicalExcision

theorem any_integral_overlap_functional_extends_to_the_complement_on_all_cycles_bounding_in_the_other_open_set :
  ∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X] (U A : Set X),
    IsOpen U → IsOpen A → U ∪ A = Set.univ →
    ∀ L : H1Z ↥(actualIntersectionInU X U A) →ₗ[ℤ] ℤ,
      ∃ M : H1Z ↥A →ₗ[ℤ] ℤ,
        ∀ z : H1Z ↥(actualIntersectionInU X U A),
          (H1ZFunctor.map (actualSubsetInclusion ↥U (actualIntersectionInU X U A))).hom z = 0 →
          M ((H1ZFunctor.map (actualIntersectionToA X U A)).hom z) = L z := by
  intro X _ _ U A hU hA hcover L
  let I := actualIntersectionInU X U A
  let δ := (actualRelativeBoundaryZ ↥U I).hom
  let exc := SSetPair.homologyMap (actualSubsetPairMap X U A) integerCoefficient.{0} 2
  haveI : IsIso exc := actualSubsetPairMap_h2ZMap_isIso X U A hU hA hcover
  let boundary := LinearEquiv.ofBijective (actualRelativeBoundaryZ X A).hom
    (actual_relative_boundary_bijective_of_contractible X A)
  let e : actualRelativeH2Z ↥U I ≃ₗ[ℤ] H1Z ↥A :=
    (asIso exc).toLinearEquiv.trans boundary
  refine ⟨L.comp (δ.comp e.symm.toLinearMap), ?_⟩
  intro z hz
  have hmem : z ∈ LinearMap.range δ := by
    unfold δ
    rw [(actual_relative_boundary_exact_original_h1_inclusion ↥U I).2]
    exact hz
  obtain ⟨w, hw⟩ := hmem
  have hn := congrArg (fun g => g.hom w)
    (actual_boundary_naturality (actualSubsetPairMap X U A))
  change (H1ZFunctor.map (actualIntersectionToA X U A)).hom (δ w) = e w at hn
  change L (δ (e.symm ((H1ZFunctor.map (actualIntersectionToA X U A)).hom z))) = L z
  rw [← hw, hn, e.symm_apply_apply]

end KnotHolonomy.ProofExecution20261113.OriginalIntegralMeridianFunctionalExtendsByPhysicalExcision
