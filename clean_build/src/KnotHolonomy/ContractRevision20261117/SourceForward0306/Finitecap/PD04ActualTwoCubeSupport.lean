import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04NormalizedAllPointSupportClass
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 DG01.RationalCap PD06
theorem original_two_cube_support (K : Set E2) (hc : (0:E2) ∈ K) (hK : IsCompact K) :
    ∃ z : integralRelativeHomology 2 Kᶜ, ∀ p : K,
      shiftZ 2 p.val 0 (restrictZ 2 (singleton_subset_iff.mpr p.property) z) =
        originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
          (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)) ∧
      ∀ r : ℝ, ∀ hr : 0 < r, shiftQ 2 p.val 0 (restrictQ 2 (singleton_subset_iff.mpr p.property)
        ((integerToRationalRelativeH Kᶜ 2).hom z)) = originalPlaneTwoQ 0 r hr := by
  let μ := originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1))
    (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num))
  obtain ⟨z,hz⟩ := supported_integer_and_rational_readback 2 hc hK μ
  exact ⟨z,fun p => ⟨(hz p).1,fun r hr => (hz p).2.trans (positive_two_cube_radius_independent r hr).symm⟩⟩
#print axioms original_two_cube_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
